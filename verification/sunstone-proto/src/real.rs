// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The propagator shell against Sundance's real types: the verified `Glue`, `ClauseBuf`,
//! `SkolemBatch` and `CNFCache`, anchored to the input signature `input_sig()` (T-Y4).
//!
//! The shell checks every request at run time before it pushes it:
//! * its signature anchor against the glue's (`SigAnchor::same`), which proves the signature
//!   equalities of the pushes;
//! * that a buffer has no hypotheses, that every clause of it is proved, and that it carries
//!   literal descriptions (exec flags of `ClauseBuf`);
//! * each literal's description against the shell's literal mirror (`LitMirror`), which proves
//!   that the request's literal map and the glue's agree at the clause's variables.
//!
//! A failed check poisons the shell: it drops that request and every later one, and the driver
//! never answers `sat`. Dropping clauses is sound for `unsat`.

use crate::proto::Mirror;
use crate::real_theory::RealTheory;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;
#[allow(unused_imports)]
use ipasir_spec::satisfiability::{Assignment as SAssignment, Clause as SClause};
#[allow(unused_imports)]
use ipasir_spec::satisfiability::*;
#[cfg(verus_only)]
#[allow(unused_imports)]
use crate::proto::{lemma_added_step, lemma_bridge, lemma_returned_append, response_clauses};
use sundance_smt::solver_state::SolverState;
use sundance_smt::verified::clause_buf::ClauseBuf;
#[allow(unused_imports)]
use sundance_smt::verified::clause_queue::*;
use sundance_smt::verified::cnf_cache::CNFCache;
#[cfg(verus_only)]
#[allow(unused_imports)]
use sundance_smt::verified::cnf_cache::{described, lemma_var_is_agree, var_is};
use sundance_smt::verified::glue::Glue;
#[cfg(verus_only)]
#[allow(unused_imports)]
use sundance_smt::verified::glue::agree_on;
use sundance_smt::verified::skolem::SkolemBatch;
#[allow(unused_imports)]
use sundance_smt::verified::solver_state_spec::*;
#[cfg(verus_only)]
#[allow(unused_imports)]
use sundance_smt::verified::view::view_all;
#[allow(unused_imports)]
use sundance_smt::verified::yaspar_spec::*;
#[allow(unused_imports)]
use sundance_spec::clauses::*;
#[allow(unused_imports)]
use sundance_spec::clauses::Clause;
#[cfg(verus_only)]
#[allow(unused_imports)]
use sundance_spec::clauses::var_of;
#[cfg(verus_only)]
#[allow(unused_imports)]
use sundance_spec::skolem::lits_wf;
#[allow(unused_imports)]
use sundance_spec::syntax::Sig;
#[allow(unused_imports)]
use sundance_spec::top::SolveResult as Answer;
#[cfg(verus_only)]
#[allow(unused_imports)]
use sundance_spec::top::unsat_sound;
#[allow(unused_imports)]
use sunstone::incremental::*;
use sunstone::{
    CallbackResponse, CheckFoundModelOutcome, DecideResponse, ExternalClause, ExternalPropagator,
    SolveResult, Solver,
};
use vstd::prelude::*;
use yaspar_ir::ast::Term;

verus! {

// =================================================================================================
// Requests
// =================================================================================================

/// What the unverified theory asks the shell to do.
pub enum Req {
    /// Push every clause of a buffer of proved clauses (an e-graph conflict, an instance).
    Buffer(ClauseBuf),
    /// Push a Skolemization batch.
    Skolem(SkolemBatch),
    /// Observe a variable.
    Observe(i32),
}

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRealTheory(RealTheory);

#[verifier::external_body]
fn theory_assignment(th: &mut RealTheory, glue: &Glue, mirror: &Mirror, lits: &[i32]) -> Vec<Req> {
    th.on_assignment(glue, mirror, lits)
}

#[verifier::external_body]
fn theory_new_level(th: &mut RealTheory, glue: &Glue, mirror: &Mirror) -> Vec<Req> {
    th.on_new_level(glue, mirror)
}

#[verifier::external_body]
fn theory_backtrack(th: &mut RealTheory, glue: &Glue, mirror: &Mirror, level: usize) -> Vec<Req> {
    th.on_backtrack(glue, mirror, level)
}

#[verifier::external_body]
fn theory_check_model(th: &mut RealTheory, glue: &Glue, mirror: &Mirror, model: &[i32]) -> (bool, Vec<Req>) {
    th.on_check_model(glue, mirror, model)
}

#[verifier::external_body]
fn theory_decide(th: &mut RealTheory, glue: &Glue, mirror: &Mirror) -> (i32, Vec<Req>) {
    th.on_decide(glue, mirror)
}

// =================================================================================================
// The literal mirror
// =================================================================================================

/// `m` records, for each variable of `lits`, the uid of the term it stands for.
pub open spec fn mirror_ok(m: Seq<Option<u64>>, lits: LitMap) -> bool {
    &&& forall|v: nat| #[trigger] lits.contains_key(v) <==> (v < m.len() && m[v as int] is Some)
    &&& forall|v: int| #![trigger m[v]]
        0 <= v < m.len() && m[v] is Some ==> var_is(lits, v as nat, m[v]->Some_0)
}

/// A well-formed literal map stays one over a larger signature.
pub proof fn lemma_lits_wf_extends(sig: Sig, sig2: Sig, lits: LitMap)
    requires
        lits_wf(sig, lits),
        sundance_spec::syntax::sig_extends(sig, sig2),
    ensures
        lits_wf(sig2, lits),
{
    assert forall|v: nat| #[trigger] lits.contains_key(v) implies sundance_spec::typing::wf_formula(
        sig2,
        lits[v],
    ) by {
        sundance_spec::typing::lemma_sort_of_extends(sig, sig2, Map::empty(), lits[v]);
    }
}

/// Agreement survives growing the second map.
pub proof fn lemma_agree_extend(l1: LitMap, l2: LitMap, l3: LitMap, c: Clause)
    requires
        agree_on(l1, l2, c),
        lits_extend(l2, l3),
    ensures
        agree_on(l1, l3, c),
{
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies l1.contains_key(var_of(c[i]))
        && l3.contains_key(var_of(c[i])) && l3[var_of(c[i])] == l1[var_of(c[i])] by {
        assert(l2.contains_key(var_of(c[i])));
    }
}

/// The exec mirror of the glue's literal map: variable -> the uid of its term.
pub struct LitMirror {
    m: Vec<Option<u64>>,
}

impl LitMirror {
    pub closed spec fn view(&self) -> Seq<Option<u64>> {
        self.m@
    }

    /// The mirror of `cache`'s literal map, from its allocation uids. O(variables).
    pub fn from_cache(cache: &CNFCache) -> (r: Self)
        requires
            cache.inv(),
        ensures
            mirror_ok(r.view(), cache.lits()),
    {
        proof {
            cache.lemma_lits_dom();
        }
        let n = cache.next_var();
        let mut m: Vec<Option<u64>> = Vec::new();
        m.push(None);
        let mut v: usize = 1;
        while v < n as usize
            invariant
                cache.inv(),
                n as int == cache.next_var_spec(),
                forall|w: nat| #[trigger] cache.lits().contains_key(w) <==> 1 <= w < cache.next_var_spec(),
                1 <= v <= n as int,
                m@.len() == v,
                m@[0] is None,
                forall|w: int| #![trigger m@[w]] 1 <= w < v ==> m@[w] is Some && var_is(
                    cache.lits(),
                    w as nat,
                    m@[w]->Some_0,
                ),
            decreases n as int - v,
        {
            let u = cache.alloc_uid(v);
            m.push(Some(u));
            v = v + 1;
        }
        let r = LitMirror { m };
        proof {
            assert forall|w: nat| #[trigger] cache.lits().contains_key(w) <==> (w < r.m@.len()
                && r.m@[w as int] is Some) by {
                if w < r.m@.len() && r.m@[w as int] is Some {
                    assert(w != 0);
                }
            }
        }
        r
    }

    /// Check that `c`, described by `us` against `blits`, agrees with the glue's map `lits` at
    /// its variables, extending the mirror with the variables `lits` does not have yet. On
    /// success, returns the extended map. O(|c|) plus the growth of the mirror.
    pub fn check(
        &mut self,
        lits: Ghost<LitMap>,
        blits: Ghost<LitMap>,
        sig: Ghost<Sig>,
        c: &Vec<i32>,
        us: &Vec<u64>,
    ) -> (r: (bool, Ghost<LitMap>))
        requires
            mirror_ok(old(self).view(), lits@),
            described(blits@, c@, us@),
            lits_wf(sig@, lits@),
            lits_wf(sig@, blits@),
        ensures
            r.0 ==> {
                &&& lits_extend(lits@, r.1@)
                &&& agree_on(blits@, r.1@, clause_of(c@))
                &&& lits_wf(sig@, r.1@)
                &&& mirror_ok(final(self).view(), r.1@)
                &&& lits_ok(c@)
            },
    {
        let ghost mut l2 = lits@;
        let mut i: usize = 0;
        while i < c.len()
            invariant
                i <= c@.len(),
                described(blits@, c@, us@),
                lits_wf(sig@, blits@),
                lits_extend(lits@, l2),
                lits_wf(sig@, l2),
                mirror_ok(self.m@, l2),
                forall|k: int| #![trigger c@[k]] 0 <= k < i ==> lit_ok(c@[k] as int)
                    && blits@.contains_key(var_of(c@[k] as int)) && l2.contains_key(
                    var_of(c@[k] as int),
                ) && l2[var_of(c@[k] as int)] == blits@[var_of(c@[k] as int)],
            decreases c@.len() - i,
        {
            let x = c[i];
            if x == 0 || x == i32::MIN {
                return (false, Ghost(l2));
            }
            let v: usize = if x > 0 { x as usize } else { (-x) as usize };
            let u = us[i];
            let ghost vn = v as nat;
            proof {
                assert(var_of(x as int) == vn);
                assert(var_is(blits@, vn, us@[i as int]));
            }
            let ghost lb = l2;
            if v < self.m.len() {
                match self.m[v] {
                    Some(w) => {
                        if w != u {
                            return (false, Ghost(l2));
                        }
                        proof {
                            assert(self.m@[v as int] is Some);
                            assert(var_is(l2, vn, w));
                            lemma_var_is_agree(blits@, l2, vn, u);
                        }
                    },
                    None => {
                        proof {
                            assert(!l2.contains_key(vn));
                            l2 = l2.insert(vn, blits@[vn]);
                        }
                        let ghost m0 = self.m@;
                        self.m.set(v, Some(u));
                        proof {
                            assert forall|w: int| #![trigger self.m@[w]]
                                0 <= w < self.m@.len() && self.m@[w] is Some implies var_is(
                                l2,
                                w as nat,
                                self.m@[w]->Some_0,
                            ) by {
                                if w != v as int {
                                    assert(m0[w] == self.m@[w]);
                                    assert(var_is(lb, w as nat, m0[w]->Some_0));
                                    let t = choose|t: Term| #[trigger] uid_of(t) == m0[w]->Some_0
                                        && lb[w as nat] == crate::real::view_in(t);
                                    assert(uid_of(t) == m0[w]->Some_0 && l2[w as nat] == crate::real::view_in(t));
                                } else {
                                    let t = choose|t: Term| #[trigger] uid_of(t) == u
                                        && blits@[vn] == crate::real::view_in(t);
                                    assert(uid_of(t) == u && l2[vn] == crate::real::view_in(t));
                                }
                            }
                            assert forall|w: nat| #[trigger] l2.contains_key(w) <==> (w
                                < self.m@.len() && self.m@[w as int] is Some) by {
                                if w != vn {
                                    assert(lb.contains_key(w) <==> (w < m0.len() && m0[w as int] is Some));
                                }
                            }
                        }
                    },
                }
            } else {
                let ghost m0 = self.m@;
                while self.m.len() < v
                    invariant
                        m0.len() <= self.m@.len() <= v,
                        forall|w: int| #![trigger self.m@[w]] 0 <= w < m0.len() ==> self.m@[w] == m0[w],
                        forall|w: int| #![trigger self.m@[w]] m0.len() <= w < self.m@.len() ==> self.m@[w] is None,
                    decreases v - self.m@.len(),
                {
                    self.m.push(None);
                }
                self.m.push(Some(u));
                proof {
                    assert(!l2.contains_key(vn));
                    l2 = l2.insert(vn, blits@[vn]);
                    assert forall|w: int| #![trigger self.m@[w]]
                        0 <= w < self.m@.len() && self.m@[w] is Some implies var_is(
                        l2,
                        w as nat,
                        self.m@[w]->Some_0,
                    ) by {
                        if w < m0.len() {
                            assert(m0[w] == self.m@[w]);
                            assert(var_is(lb, w as nat, m0[w]->Some_0));
                            let t = choose|t: Term| #[trigger] uid_of(t) == m0[w]->Some_0
                                && lb[w as nat] == crate::real::view_in(t);
                            assert(uid_of(t) == m0[w]->Some_0 && l2[w as nat] == crate::real::view_in(t));
                        } else {
                            assert(w == v as int);
                            let t = choose|t: Term| #[trigger] uid_of(t) == u
                                && blits@[vn] == crate::real::view_in(t);
                            assert(uid_of(t) == u && l2[vn] == crate::real::view_in(t));
                        }
                    }
                    assert forall|w: nat| #[trigger] l2.contains_key(w) <==> (w < self.m@.len()
                        && self.m@[w as int] is Some) by {
                        if w != vn && w < m0.len() {
                            assert(lb.contains_key(w) <==> (w < m0.len() && m0[w as int] is Some));
                        } else if w != vn {
                            assert(!lb.contains_key(w));
                        }
                    }
                }
            }
            proof {
                assert(lits_extend(lb, l2));
                assert(lits_extend(lits@, l2)) by {
                    assert forall|w: nat| #![trigger lits@.contains_key(w)] lits@.contains_key(w) implies l2.contains_key(w)
                        && l2[w] == lits@[w] by {
                        assert(lb.contains_key(w));
                    }
                }
                assert(lits_wf(sig@, l2)) by {
                    assert forall|w: nat| #[trigger] l2.contains_key(w) implies sundance_spec::typing::wf_formula(sig@, l2[w]) by {
                        if w != vn {
                            assert(lb.contains_key(w));
                        }
                    }
                }
                assert forall|k: int| #![trigger c@[k]] 0 <= k < i + 1 implies lit_ok(c@[k] as int)
                    && blits@.contains_key(var_of(c@[k] as int)) && l2.contains_key(
                    var_of(c@[k] as int),
                ) && l2[var_of(c@[k] as int)] == blits@[var_of(c@[k] as int)] by {
                    if k < i {
                        assert(lb.contains_key(var_of(c@[k] as int)));
                    }
                }
            }
            i = i + 1;
        }
        proof {
            let cl = clause_of(c@);
            assert forall|k: int| #![trigger cl[k]] 0 <= k < cl.len() implies blits@.contains_key(var_of(cl[k]))
                && l2.contains_key(var_of(cl[k])) && l2[var_of(cl[k])] == blits@[var_of(cl[k])] by {
                assert(cl[k] == c@[k] as int);
                assert(c@[k] == c@[k]);
            }
        }
        (true, Ghost(l2))
    }
}

/// The canonical view of a term (the one `var_is` uses).
pub open spec fn view_in(t: Term) -> sundance_spec::syntax::Term {
    sundance_smt::verified::view::view(input_sig(), t)
}

// =================================================================================================
// Applying requests
// =================================================================================================

/// What a push keeps of the glue.
pub open spec fn glue_frame(g: Glue, g0: Glue) -> bool {
    &&& g.inv()
    &&& g.sig0() == g0.sig0()
    &&& g.inputs() == g0.inputs()
    &&& g.base() == g0.base()
}

/// Push every clause of `b`, after checking it. Returns `false`, and pushes nothing more, at the
/// first failed check.
fn push_buffer(glue: &mut Glue, lm: &mut LitMirror, b: &ClauseBuf) -> (ok: bool)
    requires
        old(glue).inv(),
        mirror_ok(old(lm).view(), old(glue).lits()),
        old(glue).queue().emitted() == Seq::<int>::empty(),
    ensures
        glue_frame(*final(glue), *old(glue)),
        final(glue).queue().emitted() == Seq::<int>::empty(),
        final(glue).queue().delivered() == old(glue).queue().delivered(),
        ok ==> mirror_ok(final(lm).view(), final(glue).lits()),
{
    b.lemma_wf();
    if !b.anchor().same(glue.anchor()) || !b.no_hyps() || !b.all_proved() || !b.describing() {
        return false;
    }
    let n = b.len();
    let mut j: usize = 0;
    while j < n
        invariant
            j <= n,
            n == b.view().len(),
            b.wf(),
            b.sig() == glue.sig(),
            b.hyps() == Seq::<sundance_spec::syntax::Term>::empty(),
            b.proved_from(0),
            b.is_describing(),
            glue_frame(*glue, *old(glue)),
            glue.sig() == old(glue).sig(),
            glue.queue().emitted() == Seq::<int>::empty(),
            glue.queue().delivered() == old(glue).queue().delivered(),
            mirror_ok(lm.view(), glue.lits()),
        decreases n - j,
    {
        proof {
            assert(b.proved()[j as int]);
            b.lemma_lits_wf();
            glue.lemma_lits_wf();
        }
        let (ok, l2) = lm.check(Ghost(glue.lits()), Ghost(b.lits()), Ghost(glue.sig()), b.get(j), b.uids(j));
        if !ok {
            return false;
        }
        glue.push_buf_lits(l2, b, j);
        j = j + 1;
    }
    true
}

/// Push a Skolemization batch, after checking it.
fn push_skolem(glue: &mut Glue, lm: &mut LitMirror, batch: &SkolemBatch) -> (ok: bool)
    requires
        old(glue).inv(),
        mirror_ok(old(lm).view(), old(glue).lits()),
        old(glue).queue().emitted() == Seq::<int>::empty(),
    ensures
        glue_frame(*final(glue), *old(glue)),
        final(glue).queue().emitted() == Seq::<int>::empty(),
        final(glue).queue().delivered() == old(glue).queue().delivered(),
        ok ==> mirror_ok(final(lm).view(), final(glue).lits()),
{
    batch.lemma_wf();
    if !batch.anchor_before().same(glue.anchor()) || !batch.rest_describing() {
        return false;
    }
    let ghost sig2 = batch.sig2();
    let ghost l0 = glue.lits();
    proof {
        batch.lemma_step_facts();
        batch.lemma_lits_wf();
        glue.lemma_lits_wf();
        assert(sundance_spec::syntax::sig_extends(glue.sig(), sig2));
        lemma_lits_wf_extends(glue.sig(), sig2, l0);
    }
    let top = batch.top();
    let (ok, l1) = lm.check(Ghost(l0), Ghost(batch.lits()), Ghost(sig2), &top, batch.top_uids());
    if !ok {
        return false;
    }
    let ghost mut l2 = l1@;
    let n = batch.rest_len();
    let mut j: usize = 0;
    while j < n
        invariant
            j <= n,
            n == batch.rest_clauses().len(),
            *glue == *old(glue),
            glue.inv(),
            glue.queue().emitted() == Seq::<int>::empty(),
            batch.wf(),
            sig2 == batch.sig2(),
            forall|k: int| #![trigger batch.rest_clauses()[k]]
                0 <= k < n ==> described(batch.rest_lits(), batch.rest_clauses()[k], batch.rest_uids_spec()[k]),
            lits_wf(sig2, batch.rest_lits()),
            lits_extend(l0, l2),
            lits_wf(sig2, l2),
            mirror_ok(lm.view(), l2),
            agree_on(batch.lits(), l2, clause_of(batch.top_clause())),
            lits_ok(batch.top_clause()),
            forall|k: int| #![trigger batch.rest_clauses()[k]]
                0 <= k < j ==> agree_on(batch.rest_lits(), l2, clause_of(batch.rest_clauses()[k]))
                    && lits_ok(batch.rest_clauses()[k]),
        decreases n - j,
    {
        let ghost lb = l2;
        let c = batch.rest_clause(j);
        let (ok, l3) = lm.check(Ghost(l2), Ghost(batch.rest_lits()), Ghost(sig2), &c, batch.rest_uids(j));
        if !ok {
            return false;
        }
        proof {
            l2 = l3@;
            lemma_agree_extend(batch.lits(), lb, l2, clause_of(batch.top_clause()));
            assert forall|k: int| #![trigger batch.rest_clauses()[k]]
                0 <= k < j + 1 implies agree_on(batch.rest_lits(), l2, clause_of(batch.rest_clauses()[k]))
                    && lits_ok(batch.rest_clauses()[k]) by {
                if k < j {
                    lemma_agree_extend(batch.rest_lits(), lb, l2, clause_of(batch.rest_clauses()[k]));
                }
            }
            assert(lits_extend(l0, l2)) by {
                assert forall|w: nat| #![trigger l0.contains_key(w)] l0.contains_key(w) implies l2.contains_key(w)
                    && l2[w] == l0[w] by {
                    assert(lb.contains_key(w));
                }
            }
        }
        j = j + 1;
    }
    glue.push_skolem_batch_lits(Ghost(l2), batch);
    true
}

/// Apply the requests (pushes and observations), then deliver every queued clause whole.
/// A poisoned shell (`!live_lits`) pushes nothing.
#[verifier::exec_allows_no_decreases_clause]
fn respond(
    glue: &mut Glue,
    mirror: &mut Mirror,
    lm: &mut LitMirror,
    live_lits: bool,
    reqs: Vec<Req>,
    n: Ghost<Seq<Notification>>,
    obs: Ghost<ISet<int>>,
) -> (res: (CallbackResponse, bool))
    requires
        old(glue).inv(),
        old(mirror).inv(n@, obs@),
        old(glue).queue().emitted() == Seq::<int>::empty(),
        live_lits ==> mirror_ok(old(lm).view(), old(glue).lits()),
    ensures
        glue_frame(*final(glue), *old(glue)),
        final(glue).queue().emitted() == Seq::<int>::empty(),
        final(glue).queue().delivered() == old(glue).queue().delivered() + returned_clauses(
            res.0.new_clauses_to_add(),
        ),
        forall|k: int| 0 <= k < res.0.new_clauses_to_add().len() ==> !(#[trigger] res.0.new_clauses_to_add()[k]).1,
        res.0.well_formed(),
        final(mirror).inv(n@, obs@.union(res.0.new_vars_to_observe())),
        res.1 ==> mirror_ok(final(lm).view(), final(glue).lits()),
        res.1 ==> live_lits,
{
    let ghost d0 = glue.queue().delivered();
    let ghost g0 = *glue;
    let mut ok = live_lits;
    let mut vars: Vec<i32> = Vec::new();
    proof {
        assert(obs@.union(ISet::new(|v: int| exists|i: int| 0 <= i < vars@.len() && #[trigger] vars@[i] as int == v)) =~= obs@);
    }
    let mut k: usize = 0;
    while k < reqs.len()
        invariant
            k <= reqs.len(),
            glue_frame(*glue, g0),
            glue.queue().emitted() == Seq::<int>::empty(),
            glue.queue().delivered() == d0,
            ok ==> mirror_ok(lm.view(), glue.lits()),
            ok ==> live_lits,
            mirror.inv(n@, obs@.union(ISet::new(|v: int| exists|i: int| 0 <= i < vars@.len() && #[trigger] vars@[i] as int == v))),
            forall|i: int| 0 <= i < vars@.len() ==> is_var(#[trigger] vars@[i]),
        decreases reqs.len() - k,
    {
        let ghost vs0 = vars@;
        let ghost seen0 = ISet::new(|v: int| exists|i: int| 0 <= i < vs0.len() && #[trigger] vs0[i] as int == v);
        match &reqs[k] {
            Req::Buffer(b) => {
                if ok {
                    ok = push_buffer(glue, lm, b);
                }
            },
            Req::Skolem(batch) => {
                if ok {
                    ok = push_skolem(glue, lm, batch);
                }
            },
            Req::Observe(v) => {
                let v = *v;
                if v > 0 {
                    let ghost before = obs@.union(seen0);
                    if mirror.observe(v, n, Ghost(before)) {
                        vars.push(v);
                        proof {
                            let seen1 = ISet::new(|w: int| exists|i: int| 0 <= i < vars@.len() && #[trigger] vars@[i] as int == w);
                            assert(vars@[vs0.len() as int] == v);
                            assert forall|w: int| #[trigger] seen1.contains(w) <==> seen0.insert(v as int).contains(w) by {
                                if seen0.contains(w) {
                                    let i = choose|i: int| 0 <= i < vs0.len() && #[trigger] vs0[i] as int == w;
                                    assert(vars@[i] == vs0[i]);
                                }
                                if seen1.contains(w) && w != v as int {
                                    let i = choose|i: int| 0 <= i < vars@.len() && #[trigger] vars@[i] as int == w;
                                    assert(i < vs0.len());
                                    assert(vs0[i] == vars@[i]);
                                }
                            }
                            assert(obs@.union(seen1) =~= before.insert(v as int));
                        }
                    } else {
                        proof {
                            assert(before.insert(v as int) =~= before);
                        }
                    }
                }
            },
        }
        k = k + 1;
    }
    // Deliver every queued clause whole, in the order the queue gives them.
    let mut clauses: Vec<ExternalClause> = Vec::new();
    let mut more = !glue.is_empty();
    while more
        invariant
            glue_frame(*glue, g0),
            glue.queue().emitted() == Seq::<int>::empty(),
            glue.queue().delivered() == d0 + response_clauses(clauses@),
            ok ==> mirror_ok(lm.view(), glue.lits()),
            forall|i: int| 0 <= i < clauses@.len() ==> (#[trigger] clauses@[i]).well_formed() && !clauses@[i].forgettable,
    {
        let ghost d1 = glue.queue().delivered();
        let mut lits: Vec<i32> = Vec::new();
        let mut done = false;
        while !done
            invariant
                glue_frame(*glue, g0),
                ok ==> mirror_ok(lm.view(), glue.lits()),
                !done ==> glue.queue().delivered() == d1 && glue.queue().emitted() == lits@.map_values(|l: i32| l as int),
                done ==> glue.queue().delivered() == d1.push(lits@.map_values(|l: i32| l as int)) && glue.queue().emitted() == Seq::<int>::empty(),
                forall|i: int| 0 <= i < lits@.len() ==> is_lit(#[trigger] lits@[i]),
        {
            let l = glue.next_lit();
            if l == 0 {
                done = true;
            } else {
                let ghost l0 = lits@;
                lits.push(l);
                proof {
                    assert(lits@.map_values(|x: i32| x as int) =~= l0.map_values(|x: i32| x as int).push(l as int));
                }
            }
        }
        let ghost c0 = clauses@;
        let ec = ExternalClause { lits, forgettable: false };
        proof {
            assert(view_clause(ec.lits@) =~= ec.lits@.map_values(|l: i32| l as int));
        }
        clauses.push(ec);
        proof {
            assert(response_clauses(clauses@) =~= response_clauses(c0).push(view_clause(ec.lits@)));
            assert(clauses@[c0.len() as int] == ec);
            assert forall|i: int| 0 <= i < clauses@.len() implies (#[trigger] clauses@[i]).well_formed() && !clauses@[i].forgettable by {
                if i < c0.len() {
                    assert(clauses@[i] == c0[i]);
                }
            }
        }
        more = !glue.is_empty();
    }
    let resp = CallbackResponse { new_external_clauses: clauses, new_observed_vars: vars };
    proof {
        let nc = resp.new_clauses_to_add();
        assert(returned_clauses(nc) =~= response_clauses(resp.new_external_clauses@));
        assert forall|k2: int| 0 <= k2 < nc.len() implies !(#[trigger] nc[k2]).1 by {
            assert(nc[k2] == resp.new_external_clauses@[k2].view());
        }
        assert(resp.new_vars_to_observe() =~= ISet::new(|v: int| exists|i: int| 0 <= i < resp.new_observed_vars@.len() && #[trigger] resp.new_observed_vars@[i] as int == v));
    }
    (resp, ok)
}

// =================================================================================================
// The shell
// =================================================================================================

pub struct Live {
    pub glue: Glue,
    pub theory: RealTheory,
    pub mirror: Mirror,
    pub lits: LitMirror,
    /// A run-time check failed and requests were dropped: never answer `sat`, push nothing more.
    pub poisoned: bool,
}

/// The live state is consistent with the shell's ghost state.
pub open spec fn live_ok(l: Live, n: Seq<Notification>, obs: ISet<int>, added: Seq<(SClause, bool)>) -> bool {
    &&& l.glue.inv()
    &&& l.glue.queue().emitted() == Seq::<int>::empty()
    &&& returned_clauses(added) == l.glue.base() + l.glue.queue().delivered()
    &&& l.mirror.inv(n, obs)
    &&& !l.poisoned ==> mirror_ok(l.lits.view(), l.glue.lits())
}

pub struct Shell {
    live: Option<Box<Live>>,
    notifs: Ghost<Seq<Notification>>,
    observed: Ghost<ISet<int>>,
    added: Ghost<Seq<(SClause, bool)>>,
    accepted: Ghost<Option<Seq<i32>>>,
}

/// What the shell reports as added before any callback: the base.
pub open spec fn initial_added(base: Seq<Clause>) -> Seq<(SClause, bool)> {
    base.map_values(|c: Clause| (c, false))
}

impl Shell {
    #[verifier::type_invariant]
    closed spec fn shell_inv(&self) -> bool {
        match self.live {
            None => true,
            Some(l) => live_ok(*l, self.notifs@, self.observed@, self.added@),
        }
    }

    /// The shell over `glue`, with nothing notified, observed or delivered yet.
    pub fn new(glue: Glue, theory: RealTheory, lits: LitMirror) -> (s: Shell)
        requires
            glue.inv(),
            glue.queue().delivered() == Seq::<Clause>::empty(),
            glue.queue().emitted() == Seq::<int>::empty(),
            mirror_ok(lits.view(), glue.lits()),
        ensures
            s.notifications_received() == Seq::<Notification>::empty(),
            s.observed_variables() == ISet::<int>::empty(),
            s.external_clauses_added() == initial_added(glue.base()),
    {
        let ghost base = glue.base();
        proof {
            assert(returned_clauses(initial_added(base)) =~= base);
            assert(base + Seq::<Clause>::empty() =~= base);
        }
        Shell {
            live: Some(Box::new(Live { glue, theory, mirror: Mirror::new(), lits, poisoned: false })),
            notifs: Ghost(Seq::empty()),
            observed: Ghost(ISet::empty()),
            added: Ghost(initial_added(base)),
            accepted: Ghost(None),
        }
    }

    /// Move the shell out, leaving a placeholder with the same ghost state and no live state.
    fn take(&mut self) -> (s: Shell)
        ensures
            s == *old(self),
    {
        let mut s = Shell {
            live: None,
            notifs: self.notifs,
            observed: self.observed,
            added: self.added,
            accepted: self.accepted,
        };
        core::mem::swap(self, &mut s);
        s
    }
}

impl ExternalPropagator for Shell {
    closed spec fn notifications_received(&self) -> Seq<Notification> {
        self.notifs@
    }

    closed spec fn observed_variables(&self) -> ISet<int> {
        self.observed@
    }

    closed spec fn external_clauses_added(&self) -> Seq<(SClause, bool)> {
        self.added@
    }

    closed spec fn accepted_model(&self) -> Option<Seq<i32>> {
        self.accepted@
    }

    fn add_observed_var(&mut self, var: i32) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        let ghost obs2 = s.observed@.insert(var as int);
        let live = match s.live {
            Some(mut l) => {
                l.mirror.observe(var, s.notifs, s.observed);
                Some(l)
            },
            None => None,
        };
        *self = Shell { live, notifs: s.notifs, observed: Ghost(obs2), added: s.added, accepted: s.accepted };
    }

    fn notify_assignment(&mut self, lits: &[i32]) -> (r: CallbackResponse) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        let ghost n2 = s.notifs@.push(Notification::Assigned { lits: lits@ });
        match s.live {
            Some(mut l) => {
                l.mirror.assign(lits, s.notifs, s.observed);
                let reqs = theory_assignment(&mut l.theory, &l.glue, &l.mirror, lits);
                let ghost g0 = l.glue;
                let (r, ok) = respond(&mut l.glue, &mut l.mirror, &mut l.lits, !l.poisoned, reqs, Ghost(n2), s.observed);
                if !ok {
                    l.poisoned = true;
                }
                proof {
                    lemma_added_step(s.added@, r.new_clauses_to_add(), g0.base(), g0.queue().delivered());
                    assert(seq![] + g0.base() =~= g0.base());
                }
                *self = Shell {
                    live: Some(l),
                    notifs: Ghost(n2),
                    observed: Ghost(s.observed@.union(r.new_vars_to_observe())),
                    added: Ghost(s.added@ + r.new_clauses_to_add()),
                    accepted: Ghost(None),
                };
                r
            },
            None => {
                let r = CallbackResponse::empty();
                proof {
                    r.lemma_empty_response();
                    assert(s.observed@.union(r.new_vars_to_observe()) =~= s.observed@);
                    assert(s.added@ + r.new_clauses_to_add() =~= s.added@);
                }
                *self = Shell { live: None, notifs: Ghost(n2), observed: s.observed, added: s.added, accepted: Ghost(None) };
                r
            },
        }
    }

    fn notify_new_decision_level(&mut self) -> (r: CallbackResponse) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        let ghost n2 = s.notifs@.push(Notification::NewLevel);
        let mut live = s.live;
        let mut alive = false;
        match &mut live {
            Some(l) => {
                alive = l.mirror.new_level(s.notifs, s.observed);
            },
            None => {},
        }
        if alive {
            match live {
                Some(mut l) => {
                    let reqs = theory_new_level(&mut l.theory, &l.glue, &l.mirror);
                    let ghost g0 = l.glue;
                    let (r, ok) = respond(&mut l.glue, &mut l.mirror, &mut l.lits, !l.poisoned, reqs, Ghost(n2), s.observed);
                    if !ok {
                        l.poisoned = true;
                    }
                    proof {
                        lemma_added_step(s.added@, r.new_clauses_to_add(), g0.base(), g0.queue().delivered());
                    }
                    *self = Shell {
                        live: Some(l),
                        notifs: Ghost(n2),
                        observed: Ghost(s.observed@.union(r.new_vars_to_observe())),
                        added: Ghost(s.added@ + r.new_clauses_to_add()),
                        accepted: Ghost(None),
                    };
                    return r;
                },
                None => {},
            }
        }
        let r = CallbackResponse::empty();
        proof {
            r.lemma_empty_response();
            assert(s.observed@.union(r.new_vars_to_observe()) =~= s.observed@);
            assert(s.added@ + r.new_clauses_to_add() =~= s.added@);
        }
        *self = Shell { live: None, notifs: Ghost(n2), observed: s.observed, added: s.added, accepted: Ghost(None) };
        r
    }

    fn notify_backtrack(&mut self, new_level: usize) -> (r: CallbackResponse) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        let ghost n2 = s.notifs@.push(Notification::Backtrack { level: new_level as int });
        match s.live {
            Some(mut l) => {
                l.mirror.backtrack(new_level, s.notifs, s.observed);
                let reqs = theory_backtrack(&mut l.theory, &l.glue, &l.mirror, new_level);
                let ghost g0 = l.glue;
                let (r, ok) = respond(&mut l.glue, &mut l.mirror, &mut l.lits, !l.poisoned, reqs, Ghost(n2), s.observed);
                if !ok {
                    l.poisoned = true;
                }
                proof {
                    lemma_added_step(s.added@, r.new_clauses_to_add(), g0.base(), g0.queue().delivered());
                }
                *self = Shell {
                    live: Some(l),
                    notifs: Ghost(n2),
                    observed: Ghost(s.observed@.union(r.new_vars_to_observe())),
                    added: Ghost(s.added@ + r.new_clauses_to_add()),
                    accepted: Ghost(None),
                };
                r
            },
            None => {
                let r = CallbackResponse::empty();
                proof {
                    r.lemma_empty_response();
                    assert(s.observed@.union(r.new_vars_to_observe()) =~= s.observed@);
                    assert(s.added@ + r.new_clauses_to_add() =~= s.added@);
                }
                *self = Shell { live: None, notifs: Ghost(n2), observed: s.observed, added: s.added, accepted: Ghost(None) };
                r
            },
        }
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> (r: CheckFoundModelOutcome) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        match s.live {
            Some(mut l) => {
                let (accept, reqs) = theory_check_model(&mut l.theory, &l.glue, &l.mirror, model);
                let ghost g0 = l.glue;
                let (resp, ok) = respond(&mut l.glue, &mut l.mirror, &mut l.lits, !l.poisoned, reqs, s.notifs, s.observed);
                if !ok {
                    l.poisoned = true;
                }
                if resp.new_external_clauses.len() > 0 || resp.new_observed_vars.len() > 0 {
                    proof {
                        lemma_added_step(s.added@, resp.new_clauses_to_add(), g0.base(), g0.queue().delivered());
                    }
                    let ghost obs2 = s.observed@.union(resp.new_vars_to_observe());
                    let ghost added2 = s.added@ + resp.new_clauses_to_add();
                    *self = Shell { live: Some(l), notifs: s.notifs, observed: Ghost(obs2), added: Ghost(added2), accepted: Ghost(None) };
                    CheckFoundModelOutcome::Reject(resp)
                } else {
                    // Nothing to give back: accept. If the theory wanted to reject, the model is
                    // not trusted, so `sat` is not answered.
                    if !accept {
                        l.poisoned = true;
                    }
                    proof {
                        resp.lemma_empty_response();
                        assert(s.observed@.union(resp.new_vars_to_observe()) =~= s.observed@);
                        assert(returned_clauses(resp.new_clauses_to_add()) =~= Seq::<Clause>::empty());
                        assert(g0.queue().delivered() + Seq::<Clause>::empty() =~= g0.queue().delivered());
                    }
                    *self = Shell { live: Some(l), notifs: s.notifs, observed: s.observed, added: s.added, accepted: Ghost(Some(model@)) };
                    CheckFoundModelOutcome::Accept
                }
            },
            None => {
                *self = Shell { live: None, notifs: s.notifs, observed: s.observed, added: s.added, accepted: Ghost(Some(model@)) };
                proof {
                    assert(s.observed@.union(ISet::<int>::empty()) =~= s.observed@);
                    assert(s.added@ + Seq::<(SClause, bool)>::empty() =~= s.added@);
                }
                CheckFoundModelOutcome::Accept
            },
        }
    }

    fn cb_decide(&mut self) -> (r: DecideResponse) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        match s.live {
            Some(mut l) => {
                let (lit, reqs) = theory_decide(&mut l.theory, &l.glue, &l.mirror);
                let allowed = l.mirror.may_decide(lit, s.notifs, s.observed);
                let ghost g0 = l.glue;
                let (resp, ok) = respond(&mut l.glue, &mut l.mirror, &mut l.lits, !l.poisoned, reqs, s.notifs, s.observed);
                if !ok {
                    l.poisoned = true;
                }
                proof {
                    lemma_added_step(s.added@, resp.new_clauses_to_add(), g0.base(), g0.queue().delivered());
                }
                *self = Shell {
                    live: Some(l),
                    notifs: s.notifs,
                    observed: Ghost(s.observed@.union(resp.new_vars_to_observe())),
                    added: Ghost(s.added@ + resp.new_clauses_to_add()),
                    accepted: s.accepted,
                };
                DecideResponse { lit: if allowed { Some(lit) } else { None }, r: resp }
            },
            None => {
                let r = CallbackResponse::empty();
                proof {
                    r.lemma_empty_response();
                    assert(s.observed@.union(r.new_vars_to_observe()) =~= s.observed@);
                    assert(s.added@ + r.new_clauses_to_add() =~= s.added@);
                }
                *self = Shell { live: None, notifs: s.notifs, observed: s.observed, added: s.added, accepted: s.accepted };
                DecideResponse { lit: None, r }
            },
        }
    }
}

// =================================================================================================
// The driver
// =================================================================================================

pub enum Verdict {
    Sat,
    Unsat,
    Unknown,
}

#[verifier::external_body]
fn make_theory(ss: SolverState, skolemize: Option<Term>, euf: bool, tamper: bool) -> RealTheory {
    RealTheory::new(ss, skolemize, euf, tamper)
}

/// The same terms, by uid (T-Y4).
fn same_terms(a: &Vec<Term>, b: &Vec<Term>) -> (r: bool)
    ensures
        r ==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if term_uid(&a[i]) != term_uid(&b[i]) {
            return false;
        }
        proof {
            axiom_uid_injective(a@[i as int], b@[i as int]);
        }
        i = i + 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// Run Sunstone on `glue`'s input clauses with the shell, the theory owning `ss`. `Unsat` comes
/// with the top-level theorem for the glue's input (`sig0 = input_sig()`, T-Y4).
///
/// The precondition `glue.tracks(ss_cache(ss))` is what `main` establishes today for the CaDiCaL
/// driver (S3): the glue was built over this solver state's cache before `solve()`.
pub fn solve_real(
    glue: Glue,
    ss: SolverState,
    skolemize: Option<Term>,
    euf: bool,
    tamper: bool,
) -> (r: Verdict)
    requires
        glue.inv(),
        glue.tracks(&ss_cache(ss)),
        glue.sig() == glue.sig0(),
        glue.base() == Seq::<Clause>::empty(),
        glue.queue().idle(),
        glue.queue().delivered() == Seq::<Clause>::empty(),
        glue.queue().emitted() == Seq::<int>::empty(),
    ensures
        r is Unsat ==> unsat_sound(glue.sig0(), glue.inputs(), Answer::Unsat),
{
    let ghost g_in = glue;
    let mut glue = glue;
    let empty: Vec<Vec<i32>> = Vec::new();
    let mut solver: Solver<Shell> = Solver::new(empty.as_slice());
    proof {
        assert(view(empty@) =~= Seq::<SClause>::empty());
    }
    // The input CNF, then its side constraints.
    add_all_buffered(&mut glue, &mut solver, &ss, false);
    add_all_buffered(&mut glue, &mut solver, &ss, true);
    glue.sync(ss_cache_ref(&ss));
    let lm = LitMirror::from_cache(ss_cache_ref(&ss));
    let nvars = ss_cache_ref(&ss).next_var();
    let inputs = clone_terms(glue.assertions());
    let ghost b0 = glue.base();
    let th = make_theory(ss, skolemize, euf, tamper);
    let shell = Shell::new(glue, th, lm);
    let ghost added0 = initial_added(b0);
    solver.connect_external_propagator(shell);
    let mut v: i32 = 1;
    while v < nvars
        invariant
            1 <= v,
            solver.solver_invariant(),
            solver.control().external_propagator_connected,
            solver.synced(),
            solver.assumptions().len() == 0,
            solver.clauses() == b0,
            (solver.propagator() matches Some(q) && q.external_clauses_added() == added0),
        decreases nvars - v,
    {
        solver.add_observed_var(v);
        v = v + 1;
    }
    proof {
        solver.lemma_connected();
    }
    let ghost s_pre = solver;
    let res = solver.solve();
    proof {
        solver.lemma_connected();
    }
    let ghost unsat = res is Unsat;
    proof {
        if unsat {
            assert forall|a: SAssignment| !formula_satisfied(a, solver.clauses()) by {
                if formula_satisfied(a, solver.clauses()) {
                    let l = choose|l: i32| #[trigger] solver.is_failed(l) && !lit_satisfied(a, l as int);
                    assert(s_pre.assumptions().contains(l));
                }
            }
        }
    }
    let ghost cl = solver.clauses();
    let ghost pf = solver.propagator()->Some_0;
    let q_opt = solver.disconnect_external_propagator();
    let q = match q_opt {
        Some(q) => q,
        None => {
            return Verdict::Unknown;
        },
    };
    proof {
        use_type_invariant(&q);
    }
    let Shell { live, notifs, observed, added, accepted } = q;
    let bx = match live {
        Some(bx) => bx,
        None => {
            return Verdict::Unknown;
        },
    };
    let l = *bx;
    let poisoned = l.poisoned;
    let g = l.glue;
    // P2: the glue that came back is about the same input.
    if !same_terms(g.assertions(), &inputs) {
        return Verdict::Unknown;
    }
    proof {
        // P1: `g.inv()`, from the shell's type invariant. P2: `sig0` is `input_sig()` in both
        // glues (their invariants), and the inputs are the views of the same assertions.
        g.lemma_sig0();
        g_in.lemma_sig0();
        assert(g.inputs() == g_in.inputs());
        // Sunstone's guarantees about the propagator: what it had added before `solve` is a
        // prefix of what it has added now, and the solver's clauses are the old clauses plus
        // what was returned since.
        let a1 = pf.external_clauses_added();
        assert(a1 == added@);
        assert(added_grew(s_pre.propagator(), Some(pf)));
        assert(added0.is_prefix_of(a1));
        let r0 = returned_clauses(added0);
        let r1 = returned_clauses(a1);
        assert(r0 =~= b0);
        assert(r1 == g.base() + g.queue().delivered());
        lemma_returned_append(added0, a1.skip(added0.len() as int));
        assert(a1 =~= added0 + a1.skip(added0.len() as int));
        assert(returned_since(s_pre.propagator(), Some(pf)) =~= r1.skip(r0.len() as int));
        assert(r1 =~= r0 + r1.skip(r0.len() as int));
        assert(cl =~= r1);
        if unsat {
            lemma_bridge(cl);
            g.lemma_unsat_delivered();
        }
    }
    match res {
        SolveResult::Unsat => Verdict::Unsat,
        SolveResult::Sat => {
            if poisoned {
                Verdict::Unknown
            } else {
                Verdict::Sat
            }
        },
        SolveResult::Unknown => Verdict::Unknown,
    }
}

/// Give every buffered clause of one buffer to the solver (before `solve()`).
fn add_all_buffered(glue: &mut Glue, solver: &mut Solver<Shell>, ss: &SolverState, side: bool)
    requires
        old(glue).inv(),
        old(glue).tracks(&ss_cache(*ss)),
        old(glue).sig() == old(glue).sig0(),
        old(solver).solver_invariant(),
        !old(solver).control().external_propagator_connected,
        old(solver).assumptions().len() == 0,
        old(solver).clauses() == old(glue).base(),
    ensures
        final(glue).inv(),
        final(glue).tracks(&ss_cache(*ss)),
        final(glue).sig() == final(glue).sig0(),
        final(glue).same_top(*old(glue)),
        final(glue).queue() == old(glue).queue(),
        final(solver).solver_invariant(),
        !final(solver).control().external_propagator_connected,
        final(solver).assumptions().len() == 0,
        final(solver).clauses() == final(glue).base(),
{
    let n = glue.buffered_len(side);
    let mut j: usize = 0;
    while j < n
        invariant
            j <= n,
            n == (if side { glue.side_buf().view().len() } else { glue.input_buf().view().len() }),
            glue.inv(),
            glue.tracks(&ss_cache(*ss)),
            glue.sig() == glue.sig0(),
            glue.same_top(*old(glue)),
            glue.queue() == old(glue).queue(),
            solver.solver_invariant(),
            !solver.control().external_propagator_connected,
            solver.assumptions().len() == 0,
            solver.clauses() == glue.base(),
        decreases n - j,
    {
        glue.add_buffered_sunstone(solver, ss_cache_ref(ss), side, j);
        j = j + 1;
    }
}

/// A copy of the assertions (T-Y4: a cloned handle is the same handle).
fn clone_terms(ts: &Vec<Term>) -> (r: Vec<Term>)
    ensures
        r@ == ts@,
{
    let mut r: Vec<Term> = Vec::new();
    let mut i: usize = 0;
    while i < ts.len()
        invariant
            i <= ts@.len(),
            r@ =~= ts@.subrange(0, i as int),
        decreases ts@.len() - i,
    {
        r.push(term_clone(&ts[i]));
        i = i + 1;
    }
    r
}

} // verus!
