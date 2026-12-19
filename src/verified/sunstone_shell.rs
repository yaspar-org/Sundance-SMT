// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified propagator shell of the Sunstone backend.
//!
//! During `solve()`, Sunstone owns its external propagator and calls it only through the
//! `ExternalPropagator` trait, which has no invariant. [`Shell`] carries the facts the `unsat`
//! exit needs through `solve()` as a Verus type invariant: the glue's invariant, and that the
//! clauses Sunstone received from the shell are exactly the glue's base followed by the clauses
//! it delivered (`returned_clauses(external_clauses_added()) == base ++ delivered`). Every trait
//! method swaps the whole shell out for a placeholder ([`Shell::take`]), works on the owned
//! parts, and writes a new shell back, so no field of a type-invariant value is ever lent to a
//! call that may unwind.
//!
//! The callback code (`CustomExternalPropagator`) is unverified. It gets the glue and the
//! assignment mirror by shared reference only, and returns what it wants pushed ([`Req`]) and
//! the variables it wants observed. The shell checks every request at run time before it pushes
//! it:
//! * its signature anchor against the glue's (`SigAnchor::same`), which proves the signature
//!   equalities of the pushes;
//! * that a buffer has no hypotheses, that every clause of it is proved, and that it carries
//!   literal descriptions (exec flags of `ClauseBuf`);
//! * each literal's description against the shell's literal mirror ([`LitMirror`]), which proves
//!   that the request's literal map and the glue's agree at the clause's variables.
//!
//! A failed check poisons the shell: it drops that request and every later one, and the driver
//! never answers `sat`. Dropping clauses is sound for `unsat`.
//!
//! The arithmetic conflicts of the backends outside the verified configuration
//! ([`Req::Unverified`]) are delivered to Sunstone without going through the glue, in the order
//! the queue would have given them, if the driver allows them. Delivering one taints the shell:
//! the clauses Sunstone holds are then no longer known to be entailed, and the driver's `unsat`
//! is not the verified one.

use crate::cadical_propagator::CustomExternalPropagator;
use crate::verified::clause_buf::ClauseBuf;
#[allow(unused_imports)]
use crate::verified::clause_queue::*;
use crate::verified::cnf_cache::CNFCache;
#[cfg(verus_only)]
use crate::verified::cnf_cache::{described, lemma_var_is_agree, var_is};
use crate::verified::glue::Glue;
#[cfg(verus_only)]
use crate::verified::glue::agree_on;
use crate::verified::skolem::SkolemBatch;
#[allow(unused_imports)]
use crate::verified::solver_state_spec::*;
#[allow(unused_imports)]
use crate::verified::yaspar_spec::*;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;
#[allow(unused_imports)]
use ipasir_spec::satisfiability::Clause as SClause;
#[allow(unused_imports)]
use ipasir_spec::satisfiability::*;
#[allow(unused_imports)]
use sundance_spec::clauses::Clause;
#[cfg(verus_only)]
use sundance_spec::clauses::var_of;
#[allow(unused_imports)]
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::skolem::lits_wf;
#[allow(unused_imports)]
use sundance_spec::syntax::Sig;
#[allow(unused_imports)]
use sunstone::incremental::*;
use sunstone::{
    CallbackResponse, CheckFoundModelOutcome, DecideResponse, ExternalClause, ExternalPropagator,
};
use vstd::prelude::*;
#[cfg(verus_only)]
use yaspar_ir::ast::Term;

verus! {

// =================================================================================================
// Requests and the callback hooks
// =================================================================================================

/// What the callback code asks the shell to push.
pub enum Req {
    /// Every clause of a buffer of proved clauses without hypotheses (an e-graph or arithmetic
    /// conflict, a trichotomy, a datatype lemma, a quantifier instance).
    Buffer(ClauseBuf),
    /// A Skolemization batch.
    Skolem(SkolemBatch),
    /// An arithmetic conflict of a backend outside the verified configuration.
    Unverified(Vec<i32>),
}

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCustomExternalPropagator<'a>(CustomExternalPropagator<'a>);

// The hooks into the callback code. They claim nothing: the shell trusts no property of their
// results beyond the type invariants of the requests. Each returns the requests of the callback
// and the variables to observe.

#[verifier::external_body]
fn theory_assignment<'a>(
    th: &mut CustomExternalPropagator<'a>,
    glue: &Glue,
    values: &Vec<i32>,
    lits: &[i32],
) -> (Vec<Req>, Vec<i32>) {
    th.sunstone_assignment(glue, values, lits)
}

#[verifier::external_body]
fn theory_new_level<'a>(th: &mut CustomExternalPropagator<'a>, glue: &Glue) -> (Vec<Req>, Vec<i32>) {
    th.sunstone_new_level(glue)
}

#[verifier::external_body]
fn theory_backtrack<'a>(
    th: &mut CustomExternalPropagator<'a>,
    glue: &Glue,
    level: usize,
) -> (Vec<Req>, Vec<i32>) {
    th.sunstone_backtrack(glue, level)
}

/// Whether the callback code accepts `model`, with its requests and variables to observe.
#[verifier::external_body]
fn theory_check_model<'a>(
    th: &mut CustomExternalPropagator<'a>,
    glue: &Glue,
    values: &Vec<i32>,
    model: &[i32],
) -> (bool, Vec<Req>, Vec<i32>) {
    th.sunstone_check_model(glue, values, model)
}

/// The decision the callback code proposes (`0` for none), with its variables to observe.
#[verifier::external_body]
fn theory_decide<'a>(th: &mut CustomExternalPropagator<'a>, values: &Vec<i32>) -> (i32, Vec<i32>) {
    th.sunstone_decide(values)
}

/// Report the decision the shell passes on (debug output).
#[verifier::external_body]
fn theory_decided<'a>(th: &CustomExternalPropagator<'a>, lit: Option<i32>) {
    th.sunstone_decided(lit)
}

/// Tell the callback code what the shell delivers: it registers each literal with the proof
/// tracer and counts the clauses.
#[verifier::external_body]
fn theory_delivered<'a>(th: &mut CustomExternalPropagator<'a>, r: &CallbackResponse) {
    th.sunstone_delivered(&r.new_external_clauses)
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

/// The canonical view of a term (the one `var_is` uses).
pub open spec fn view_in(t: Term) -> sundance_spec::syntax::Term {
    crate::verified::view::view(input_sig(), t)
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
                                        && lb[w as nat] == view_in(t);
                                    assert(uid_of(t) == m0[w]->Some_0 && l2[w as nat] == view_in(t));
                                } else {
                                    let t = choose|t: Term| #[trigger] uid_of(t) == u
                                        && blits@[vn] == view_in(t);
                                    assert(uid_of(t) == u && l2[vn] == view_in(t));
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
                                && lb[w as nat] == view_in(t);
                            assert(uid_of(t) == m0[w]->Some_0 && l2[w as nat] == view_in(t));
                        } else {
                            assert(w == v as int);
                            let t = choose|t: Term| #[trigger] uid_of(t) == u
                                && blits@[vn] == view_in(t);
                            assert(uid_of(t) == u && l2[vn] == view_in(t));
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

// =================================================================================================
// The assignment mirror: what decides whether a proposed decision is allowed
// =================================================================================================

/// `values[v]`: `(level + 1) * sign` of the literal of `v` on the trail, `0` if unassigned. The
/// encoding the callback code reads (`CustomExternalPropagator`'s `assignments`).
pub struct Mirror {
    level: usize,
    values: Vec<i32>,
    observed: Vec<bool>,
}

pub open spec fn signed_level(k: int, l: i32) -> int {
    if l > 0 {
        k + 1
    } else {
        -(k + 1)
    }
}

pub open spec fn svar(l: i32) -> int {
    ipasir_spec::satisfiability::var_of(l as int)
}

/// The variable of literal `l`.
fn var_index(l: i32) -> (v: usize)
    requires
        l != i32::MIN,
    ensures
        v as int == svar(l),
{
    if l >= 0 {
        l as usize
    } else {
        (-l) as usize
    }
}

pub proof fn lemma_levels_nonempty(n: Seq<Notification>)
    ensures
        view_levels(n).len() >= 1,
    decreases n.len(),
{
    if n.len() > 0 {
        lemma_levels_nonempty(n.drop_last());
    }
}

impl Mirror {
    pub closed spec fn inv(&self, n: Seq<Notification>, obs: ISet<int>) -> bool {
        let lv = view_levels(n);
        &&& self.values@.len() == self.observed@.len()
        &&& self.values@.len() >= 1
        &&& forall|v: int| #[trigger] obs.contains(v) <==> (0 < v < self.observed@.len() && self.observed@[v])
        &&& self.level as int == lv.len() - 1
        &&& self.level < i32::MAX as usize
        &&& forall|k: int, i: int|
            #![trigger lv[k][i]]
            0 <= k < lv.len() && 0 <= i < lv[k].len() ==> is_lit(lv[k][i]) && 0 < svar(lv[k][i])
                < self.values@.len() && self.values@[svar(lv[k][i])] as int == signed_level(
                k,
                lv[k][i],
            )
    }

    pub fn new() -> (m: Mirror)
        ensures
            m.inv(Seq::empty(), ISet::empty()),
    {
        let mut values = Vec::new();
        values.push(0);
        let mut observed = Vec::new();
        observed.push(false);
        let m = Mirror { level: 0, values, observed };
        proof {
            let lv = view_levels(Seq::<Notification>::empty());
            assert(lv == seq![Seq::<i32>::empty()]);
        }
        m
    }

    /// The assignment, for the callback code: `values()[v]` is `(level + 1) * sign` of `v`'s
    /// literal on the trail, `0` if `v` is unassigned. Variables past the end are unassigned.
    pub fn values(&self) -> &Vec<i32> {
        &self.values
    }

    /// Mark `var` observed. Returns whether it was not observed before.
    pub fn observe(&mut self, var: i32, n: Ghost<Seq<Notification>>, obs: Ghost<ISet<int>>) -> (newly: bool)
        requires
            old(self).inv(n@, obs@),
            var > 0,
        ensures
            final(self).inv(n@, obs@.insert(var as int)),
            newly == !obs@.contains(var as int),
    {
        let v = var as usize;
        let ghost v0 = self.values@;
        let ghost o0 = self.observed@;
        while self.values.len() <= v
            invariant
                self.values@.len() == self.observed@.len(),
                self.values@.len() >= v0.len(),
                v0.len() == o0.len(),
                forall|k: int| 0 <= k < v0.len() ==> self.values@[k] == v0[k] && self.observed@[k] == o0[k],
                forall|k: int| v0.len() <= k < self.values@.len() ==> !self.observed@[k],
                self.level == old(self).level,
            decreases v + 1 - self.values@.len(),
        {
            self.values.push(0);
            self.observed.push(false);
        }
        let newly = !self.observed[v];
        self.observed.set(v, true);
        proof {
            let lv = view_levels(n@);
            assert(old(self).inv(n@, obs@));
            assert forall|k: int, i: int|
                #![trigger lv[k][i]]
                0 <= k < lv.len() && 0 <= i < lv[k].len() implies is_lit(lv[k][i]) && 0 < svar(lv[k][i])
                < self.values@.len() && self.values@[svar(lv[k][i])] as int == signed_level(k, lv[k][i]) by {
                assert(self.values@[svar(lv[k][i])] == v0[svar(lv[k][i])]);
            }
            assert forall|w: int| #[trigger] obs@.insert(var as int).contains(w) <==> (0 < w
                < self.observed@.len() && self.observed@[w]) by {
                if 0 <= w < v0.len() && w != v {
                    assert(self.observed@[w] == o0[w]);
                }
            }
            if obs@.contains(var as int) {
                assert(var < o0.len() && o0[var as int]);
            }
        }
        newly
    }

    /// `Assigned { lits }`.
    pub fn assign(&mut self, lits: &[i32], n: Ghost<Seq<Notification>>, obs: Ghost<ISet<int>>)
        requires
            old(self).inv(n@, obs@),
            lits_unassigned(n@, lits@),
            forall|i: int| 0 <= i < lits@.len() ==> obs@.contains(svar(#[trigger] lits@[i])),
        ensures
            final(self).inv(n@.push(Notification::Assigned { lits: lits@ }), obs@),
    {
        let ghost lv = view_levels(n@);
        let ghost n2 = n@.push(Notification::Assigned { lits: lits@ });
        let ghost last = lv.len() - 1;
        proof {
            lemma_levels_nonempty(n@);
            assert(n2.drop_last() =~= n@);
            assert(view_levels(n2) == lv.update(last, lv[last] + lits@));
        }
        let bound = (self.level + 1) as i32;
        let mut j: usize = 0;
        while j < lits.len()
            invariant
                j <= lits@.len(),
                self.inv_frame(old(self)),
                self.level == old(self).level,
                bound as int == self.level + 1,
                last == self.level as int,
                lv == view_levels(n@),
                old(self).inv(n@, obs@),
                lits_unassigned(n@, lits@),
                forall|i: int| 0 <= i < lits@.len() ==> obs@.contains(svar(#[trigger] lits@[i])),
                forall|k: int, i: int|
                    #![trigger lv[k][i]]
                    0 <= k < lv.len() && 0 <= i < lv[k].len() ==> self.values@[svar(lv[k][i])] as int
                        == signed_level(k, lv[k][i]),
                forall|j2: int|
                    #![trigger lits@[j2]]
                    0 <= j2 < j ==> self.values@[svar(lits@[j2])] as int == signed_level(last, lits@[j2]),
            decreases lits@.len() - j,
        {
            let l = lits[j];
            proof {
                assert(obs@.contains(svar(lits@[j as int])));
                assert(is_lit(lits@[j as int]));
            }
            let v = var_index(l);
            let val = if l > 0 { bound } else { -bound };
            self.values.set(v, val);
            proof {
                assert forall|k: int, i: int|
                    #![trigger lv[k][i]]
                    0 <= k < lv.len() && 0 <= i < lv[k].len() implies self.values@[svar(lv[k][i])] as int
                    == signed_level(k, lv[k][i]) by {
                    if svar(lv[k][i]) == v as int {
                        assert(lv[k].contains(lv[k][i]));
                        assert(lit_notified(n@, lv[k][i]));
                        assert(var_notified(n@, svar(lits@[j as int])));
                    }
                }
                assert forall|j2: int| #![trigger lits@[j2]] 0 <= j2 < j + 1 implies self.values@[svar(
                    lits@[j2],
                )] as int == signed_level(last, lits@[j2]) by {
                    if j2 < j {
                        assert(svar(lits@[j2]) != svar(lits@[j as int]));
                    }
                }
            }
            j = j + 1;
        }
        proof {
            let lv2 = view_levels(n2);
            assert forall|k: int, i: int|
                #![trigger lv2[k][i]]
                0 <= k < lv2.len() && 0 <= i < lv2[k].len() implies is_lit(lv2[k][i]) && 0 < svar(lv2[k][i])
                < self.values@.len() && self.values@[svar(lv2[k][i])] as int == signed_level(k, lv2[k][i]) by {
                if k < last {
                    assert(lv2[k] == lv[k]);
                } else if i < lv[last].len() {
                    assert(lv2[k][i] == lv[last][i]);
                } else {
                    let j2 = i - lv[last].len();
                    assert(lv2[k][i] == lits@[j2]);
                    assert(obs@.contains(svar(lits@[j2])));
                    assert(is_lit(lits@[j2]));
                }
            }
        }
    }

    /// The fixed part of the mirror across `assign`: lengths and the observed flags.
    pub closed spec fn inv_frame(&self, old: &Mirror) -> bool {
        &&& self.values@.len() == old.values@.len()
        &&& self.observed@ == old.observed@
    }

    /// `NewLevel`. Fails (and the shell gives up) only if the level would overflow `i32`.
    pub fn new_level(&mut self, n: Ghost<Seq<Notification>>, obs: Ghost<ISet<int>>) -> (ok: bool)
        requires
            old(self).inv(n@, obs@),
        ensures
            ok ==> final(self).inv(n@.push(Notification::NewLevel), obs@),
    {
        if self.level + 1 >= i32::MAX as usize {
            return false;
        }
        self.level = self.level + 1;
        proof {
            let n2 = n@.push(Notification::NewLevel);
            assert(n2.drop_last() =~= n@);
            let lv = view_levels(n@);
            let lv2 = view_levels(n2);
            assert(lv2 == lv.push(Seq::<i32>::empty()));
            assert forall|k: int, i: int|
                #![trigger lv2[k][i]]
                0 <= k < lv2.len() && 0 <= i < lv2[k].len() implies is_lit(lv2[k][i]) && 0 < svar(lv2[k][i])
                < self.values@.len() && self.values@[svar(lv2[k][i])] as int == signed_level(k, lv2[k][i]) by {
                assert(k < lv.len());
                assert(lv2[k] == lv[k]);
            }
        }
        true
    }

    /// `Backtrack { level }`: unassign every variable above `level`, by a full scan.
    pub fn backtrack(&mut self, level: usize, n: Ghost<Seq<Notification>>, obs: Ghost<ISet<int>>)
        requires
            old(self).inv(n@, obs@),
            level < view_levels(n@).len() - 1,
        ensures
            final(self).inv(n@.push(Notification::Backtrack { level: level as int }), obs@),
    {
        let ghost lv = view_levels(n@);
        let ghost n2 = n@.push(Notification::Backtrack { level: level as int });
        proof {
            assert(n2.drop_last() =~= n@);
            assert(view_levels(n2) == lv.take(level + 1));
        }
        let bound = (level + 1) as i32;
        let mut x: usize = 1;
        while x < self.values.len()
            invariant
                1 <= x <= self.values@.len(),
                self.inv_frame(old(self)),
                self.level == old(self).level,
                bound as int == level + 1,
                level < lv.len() - 1,
                lv == view_levels(n@),
                old(self).inv(n@, obs@),
                forall|k: int, i: int|
                    #![trigger lv[k][i]]
                    0 <= k <= level && 0 <= i < lv[k].len() ==> self.values@[svar(lv[k][i])] as int
                        == signed_level(k, lv[k][i]),
            decreases self.values@.len() - x,
        {
            let w = self.values[x];
            if w > bound || w < -bound {
                self.values.set(x, 0);
            }
            proof {
                assert forall|k: int, i: int|
                    #![trigger lv[k][i]]
                    0 <= k <= level && 0 <= i < lv[k].len() implies self.values@[svar(lv[k][i])] as int
                    == signed_level(k, lv[k][i]) by {}
            }
            x = x + 1;
        }
        self.level = level;
        proof {
            let lv2 = view_levels(n2);
            assert forall|k: int, i: int|
                #![trigger lv2[k][i]]
                0 <= k < lv2.len() && 0 <= i < lv2[k].len() implies is_lit(lv2[k][i]) && 0 < svar(lv2[k][i])
                < self.values@.len() && self.values@[svar(lv2[k][i])] as int == signed_level(k, lv2[k][i]) by {
                assert(lv2[k] == lv[k]);
            }
        }
    }

    /// Whether the callback code may decide `l`: an observed, unassigned literal.
    pub fn may_decide(&self, l: i32, n: Ghost<Seq<Notification>>, obs: Ghost<ISet<int>>) -> (b: bool)
        requires
            self.inv(n@, obs@),
        ensures
            b ==> is_lit(l) && obs@.contains(svar(l)) && !var_notified(n@, svar(l)),
    {
        if l == 0 || l == i32::MIN {
            return false;
        }
        let v = var_index(l);
        if v >= self.values.len() || !self.observed[v] || self.values[v] != 0 {
            return false;
        }
        proof {
            let lv = view_levels(n@);
            if var_notified(n@, svar(l)) {
                let l2 = choose|l2: i32| #[trigger] lit_notified(n@, l2) && svar(l2) == svar(l);
                let k = choose|k: int| 0 <= k < lv.len() && #[trigger] lv[k].contains(l2);
                let i = choose|i: int| 0 <= i < lv[k].len() && lv[k][i] == l2;
                assert(self.values@[svar(lv[k][i])] as int == signed_level(k, lv[k][i]));
            }
        }
        true
    }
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

/// The clauses of a response, as delivered.
pub open spec fn response_clauses(cs: Seq<ExternalClause>) -> Seq<Clause> {
    cs.map_values(|c: ExternalClause| view_clause(c.lits@))
}

/// Every clause of `cs` is well formed and not forgettable.
pub open spec fn clauses_ok(cs: Seq<ExternalClause>) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> (#[trigger] cs[i]).well_formed() && !cs[i].forgettable
}

/// `returned_clauses` distributes over `+`.
pub proof fn lemma_returned_append(a: Seq<(SClause, bool)>, b: Seq<(SClause, bool)>)
    ensures
        returned_clauses(a + b) == returned_clauses(a) + returned_clauses(b),
{
    assert(returned_clauses(a + b) =~= returned_clauses(a) + returned_clauses(b));
}

/// One callback's step of the `returned_clauses` equation of `live_ok`.
pub proof fn lemma_added_step(
    added: Seq<(SClause, bool)>,
    new: Seq<(SClause, bool)>,
    pre: Seq<Clause>,
    d0: Seq<Clause>,
)
    requires
        returned_clauses(added) == pre + d0,
    ensures
        returned_clauses(added + new) == pre + (d0 + returned_clauses(new)),
{
    lemma_returned_append(added, new);
    assert((pre + d0) + returned_clauses(new) =~= pre + (d0 + returned_clauses(new)));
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

/// Deliver every queued clause whole, in the order the queue gives them (the last queued
/// first).
#[verifier::exec_allows_no_decreases_clause]
fn drain(glue: &mut Glue) -> (r: Vec<ExternalClause>)
    requires
        old(glue).inv(),
        old(glue).queue().emitted() == Seq::<int>::empty(),
    ensures
        glue_frame(*final(glue), *old(glue)),
        final(glue).lits() == old(glue).lits(),
        final(glue).queue().emitted() == Seq::<int>::empty(),
        final(glue).queue().delivered() == old(glue).queue().delivered() + response_clauses(r@),
        clauses_ok(r@),
{
    let ghost g0 = *glue;
    let mut clauses: Vec<ExternalClause> = Vec::new();
    let mut more = !glue.is_empty();
    while more
        invariant
            glue_frame(*glue, g0),
            glue.lits() == g0.lits(),
            glue.queue().emitted() == Seq::<int>::empty(),
            glue.queue().delivered() == g0.queue().delivered() + response_clauses(clauses@),
            clauses_ok(clauses@),
    {
        let ghost d1 = glue.queue().delivered();
        let mut lits: Vec<i32> = Vec::new();
        let mut done = false;
        while !done
            invariant
                glue_frame(*glue, g0),
                glue.lits() == g0.lits(),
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
    clauses
}

/// A copy of `c`, if every literal of it is a literal (neither `0` nor `i32::MIN`).
fn copy_lits(c: &Vec<i32>) -> (r: Option<Vec<i32>>)
    ensures
        r matches Some(v) ==> forall|k: int| 0 <= k < v@.len() ==> is_lit(#[trigger] v@[k]),
{
    let mut out: Vec<i32> = Vec::new();
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c@.len(),
            forall|i: int| 0 <= i < out@.len() ==> is_lit(#[trigger] out@[i]),
        decreases c@.len() - k,
    {
        let x = c[k];
        if x == 0 || x == i32::MIN {
            return None;
        }
        out.push(x);
        k = k + 1;
    }
    Some(out)
}

/// The clauses of `chunks`, the last chunk first.
fn concat_rev(chunks: Vec<Vec<ExternalClause>>) -> (r: Vec<ExternalClause>)
    requires
        forall|i: int| 0 <= i < chunks@.len() ==> clauses_ok(#[trigger] chunks@[i]@),
    ensures
        clauses_ok(r@),
{
    let mut chunks = chunks;
    let mut out: Vec<ExternalClause> = Vec::new();
    while chunks.len() > 0
        invariant
            forall|i: int| 0 <= i < chunks@.len() ==> clauses_ok(#[trigger] chunks@[i]@),
            clauses_ok(out@),
        decreases chunks@.len(),
    {
        let ghost cs0 = chunks@;
        let ghost o0 = out@;
        match chunks.pop() {
            Some(ch) => {
                proof {
                    assert(ch == cs0[cs0.len() - 1]);
                    assert(clauses_ok(ch@));
                    assert forall|i: int| 0 <= i < chunks@.len() implies clauses_ok(#[trigger] chunks@[i]@) by {
                        assert(chunks@[i] == cs0[i]);
                    }
                }
                let mut ch = ch;
                let ghost c0 = ch@;
                out.append(&mut ch);
                proof {
                    assert forall|i: int| 0 <= i < out@.len() implies (#[trigger] out@[i]).well_formed()
                        && !out@[i].forgettable by {
                        if i < o0.len() {
                            assert(out@[i] == o0[i]);
                        } else {
                            assert(out@[i] == c0[i - o0.len()]);
                        }
                    }
                }
            },
            None => {},
        }
    }
    out
}

/// Observe the variables of `vars` that are not observed yet.
fn observe_all(
    mirror: &mut Mirror,
    vars: &Vec<i32>,
    n: Ghost<Seq<Notification>>,
    obs: Ghost<ISet<int>>,
) -> (r: Vec<i32>)
    requires
        old(mirror).inv(n@, obs@),
    ensures
        forall|i: int| 0 <= i < r@.len() ==> is_var(#[trigger] r@[i]),
        final(mirror).inv(n@, obs@.union(ISet::new(|v: int| exists|i: int| 0 <= i < r@.len() && #[trigger] r@[i] as int == v))),
{
    let mut out: Vec<i32> = Vec::new();
    proof {
        assert(obs@.union(ISet::new(|v: int| exists|i: int| 0 <= i < out@.len() && #[trigger] out@[i] as int == v)) =~= obs@);
    }
    let mut k: usize = 0;
    while k < vars.len()
        invariant
            k <= vars@.len(),
            mirror.inv(n@, obs@.union(ISet::new(|v: int| exists|i: int| 0 <= i < out@.len() && #[trigger] out@[i] as int == v))),
            forall|i: int| 0 <= i < out@.len() ==> is_var(#[trigger] out@[i]),
        decreases vars@.len() - k,
    {
        let ghost vs0 = out@;
        let ghost seen0 = ISet::new(|v: int| exists|i: int| 0 <= i < vs0.len() && #[trigger] vs0[i] as int == v);
        let v = vars[k];
        if v > 0 {
            let ghost before = obs@.union(seen0);
            if mirror.observe(v, n, Ghost(before)) {
                out.push(v);
                proof {
                    let seen1 = ISet::new(|w: int| exists|i: int| 0 <= i < out@.len() && #[trigger] out@[i] as int == w);
                    assert(out@[vs0.len() as int] == v);
                    assert forall|w: int| #[trigger] seen1.contains(w) <==> seen0.insert(v as int).contains(w) by {
                        if seen0.contains(w) {
                            let i = choose|i: int| 0 <= i < vs0.len() && #[trigger] vs0[i] as int == w;
                            assert(out@[i] == vs0[i]);
                        }
                        if seen1.contains(w) && w != v as int {
                            let i = choose|i: int| 0 <= i < out@.len() && #[trigger] out@[i] as int == w;
                            assert(i < vs0.len());
                            assert(vs0[i] == out@[i]);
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
        k = k + 1;
    }
    out
}

/// Apply the requests and the observations, then deliver every queued clause whole. A poisoned
/// shell (`!live_lits`) pushes nothing. Returns the response, whether the shell stays unpoisoned,
/// and whether an unverified clause was delivered (the shell is then tainted, and the delivered
/// clauses are not tracked).
#[allow(clippy::too_many_arguments)]
fn respond(
    glue: &mut Glue,
    mirror: &mut Mirror,
    lm: &mut LitMirror,
    live_lits: bool,
    allow_unverified: bool,
    reqs: Vec<Req>,
    vars: Vec<i32>,
    n: Ghost<Seq<Notification>>,
    obs: Ghost<ISet<int>>,
) -> (res: (CallbackResponse, bool, bool))
    requires
        old(glue).inv(),
        old(mirror).inv(n@, obs@),
        old(glue).queue().emitted() == Seq::<int>::empty(),
        live_lits ==> mirror_ok(old(lm).view(), old(glue).lits()),
    ensures
        glue_frame(*final(glue), *old(glue)),
        final(glue).queue().emitted() == Seq::<int>::empty(),
        !res.2 ==> final(glue).queue().delivered() == old(glue).queue().delivered() + returned_clauses(
            res.0.new_clauses_to_add(),
        ),
        res.0.well_formed(),
        final(mirror).inv(n@, obs@.union(res.0.new_vars_to_observe())),
        res.1 ==> mirror_ok(final(lm).view(), final(glue).lits()),
        res.1 ==> live_lits,
{
    let ghost d0 = glue.queue().delivered();
    let ghost g0 = *glue;
    let new_vars = observe_all(mirror, &vars, n, obs);
    let mut ok = live_lits;
    let mut tainted = false;
    let mut chunks: Vec<Vec<ExternalClause>> = Vec::new();
    let mut k: usize = 0;
    while k < reqs.len()
        invariant
            k <= reqs.len(),
            glue_frame(*glue, g0),
            glue.queue().emitted() == Seq::<int>::empty(),
            !tainted ==> glue.queue().delivered() == d0 && chunks@.len() == 0,
            forall|i: int| 0 <= i < chunks@.len() ==> clauses_ok(#[trigger] chunks@[i]@),
            ok ==> mirror_ok(lm.view(), glue.lits()),
            ok ==> live_lits,
        decreases reqs.len() - k,
    {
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
            Req::Unverified(c) => {
                let copy = if ok && allow_unverified { copy_lits(c) } else { None };
                match copy {
                    Some(lits) => {
                        // What the queue holds was pushed before this clause, so it is
                        // delivered after it.
                        let ghost cs0 = chunks@;
                        let before = drain(glue);
                        let ec = ExternalClause { lits, forgettable: false };
                        let mut one: Vec<ExternalClause> = Vec::new();
                        one.push(ec);
                        proof {
                            assert(clauses_ok(one@)) by {
                                assert(one@[0] == ec);
                            }
                        }
                        chunks.push(before);
                        chunks.push(one);
                        proof {
                            assert forall|i: int| 0 <= i < chunks@.len() implies clauses_ok(#[trigger] chunks@[i]@) by {
                                if i < cs0.len() {
                                    assert(chunks@[i] == cs0[i]);
                                }
                            }
                        }
                        tainted = true;
                    },
                    None => {
                        ok = false;
                    },
                }
            },
        }
        k = k + 1;
    }
    let last = drain(glue);
    let clauses = if !tainted {
        last
    } else {
        let ghost cs0 = chunks@;
        chunks.push(last);
        proof {
            assert forall|i: int| 0 <= i < chunks@.len() implies clauses_ok(#[trigger] chunks@[i]@) by {
                if i < cs0.len() {
                    assert(chunks@[i] == cs0[i]);
                }
            }
        }
        concat_rev(chunks)
    };
    let resp = CallbackResponse { new_external_clauses: clauses, new_observed_vars: new_vars };
    proof {
        let nc = resp.new_clauses_to_add();
        assert(returned_clauses(nc) =~= response_clauses(resp.new_external_clauses@));
        assert(resp.new_vars_to_observe() =~= ISet::new(|v: int| exists|i: int| 0 <= i < resp.new_observed_vars@.len() && #[trigger] resp.new_observed_vars@[i] as int == v));
    }
    (resp, ok, tainted)
}

// =================================================================================================
// The shell
// =================================================================================================

pub struct Live<'a> {
    pub glue: Glue,
    pub theory: CustomExternalPropagator<'a>,
    pub mirror: Mirror,
    pub lits: LitMirror,
    /// A run-time check failed and requests were dropped: never answer `sat`, push nothing more.
    pub poisoned: bool,
    /// An unverified clause was delivered: the clauses Sunstone holds are no longer tracked.
    pub tainted: bool,
    /// Whether unverified clauses are delivered (else they poison the shell).
    pub allow_unverified: bool,
}

/// The live state is consistent with the shell's ghost state.
pub open spec fn live_ok(l: Live, n: Seq<Notification>, obs: ISet<int>, added: Seq<(SClause, bool)>) -> bool {
    &&& l.glue.inv()
    &&& l.glue.queue().emitted() == Seq::<int>::empty()
    &&& !l.tainted ==> returned_clauses(added) == l.glue.base() + l.glue.queue().delivered()
    &&& l.mirror.inv(n, obs)
    &&& !l.poisoned ==> mirror_ok(l.lits.view(), l.glue.lits())
}

/// What the shell reports as added before any callback: the base.
pub open spec fn initial_added(base: Seq<Clause>) -> Seq<(SClause, bool)> {
    base.map_values(|c: Clause| (c, false))
}

pub struct Shell<'a> {
    live: Option<Box<Live<'a>>>,
    notifs: Ghost<Seq<Notification>>,
    observed: Ghost<ISet<int>>,
    added: Ghost<Seq<(SClause, bool)>>,
    accepted: Ghost<Option<Seq<i32>>>,
}

/// One callback's update of the `returned_clauses` equation, unless the shell is tainted.
proof fn lemma_step<'a>(l: &Live<'a>, tainted0: bool, added: Seq<(SClause, bool)>, new: Seq<(SClause, bool)>, g0: Glue)
    requires
        !tainted0 ==> returned_clauses(added) == g0.base() + g0.queue().delivered(),
        !l.tainted ==> !tainted0 && l.glue.base() == g0.base() && l.glue.queue().delivered()
            == g0.queue().delivered() + returned_clauses(new),
    ensures
        !l.tainted ==> returned_clauses(added + new) == l.glue.base() + l.glue.queue().delivered(),
{
    if !l.tainted {
        lemma_added_step(added, new, g0.base(), g0.queue().delivered());
    }
}

impl<'a> Shell<'a> {
    #[verifier::type_invariant]
    closed spec fn shell_inv(&self) -> bool {
        match self.live {
            None => true,
            Some(l) => live_ok(*l, self.notifs@, self.observed@, self.added@),
        }
    }

    /// The shell over `glue`, with nothing notified, observed or delivered yet.
    pub fn new(glue: Glue, theory: CustomExternalPropagator<'a>, lits: LitMirror, allow_unverified: bool) -> (s: Shell<'a>)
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
            live: Some(Box::new(Live {
                glue,
                theory,
                mirror: Mirror::new(),
                lits,
                poisoned: false,
                tainted: false,
                allow_unverified,
            })),
            notifs: Ghost(Seq::empty()),
            observed: Ghost(ISet::empty()),
            added: Ghost(initial_added(base)),
            accepted: Ghost(None),
        }
    }

    /// The live state, if any, with the shell's invariant. For the driver, after `solve()`.
    pub fn into_live(self) -> (r: Option<Live<'a>>)
        ensures
            r matches Some(l) ==> live_ok(l, self.notifications_received(), self.observed_variables(), self.external_clauses_added()),
    {
        proof {
            use_type_invariant(&self);
        }
        let Shell { live, .. } = self;
        match live {
            Some(bx) => Some(*bx),
            None => None,
        }
    }

    /// Move the shell out, leaving a placeholder with the same ghost state and no live state.
    fn take(&mut self) -> (s: Shell<'a>)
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

impl<'a> ExternalPropagator for Shell<'a> {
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
                let (reqs, vars) = theory_assignment(&mut l.theory, &l.glue, l.mirror.values(), lits);
                let ghost g0 = l.glue;
                let ghost t0 = l.tainted;
                let (r, ok, t) = respond(&mut l.glue, &mut l.mirror, &mut l.lits, !l.poisoned, l.allow_unverified, reqs, vars, Ghost(n2), s.observed);
                if !ok {
                    l.poisoned = true;
                }
                if t {
                    l.tainted = true;
                }
                theory_delivered(&mut l.theory, &r);
                proof {
                    lemma_step(&*l, t0, s.added@, r.new_clauses_to_add(), g0);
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
                    let (reqs, vars) = theory_new_level(&mut l.theory, &l.glue);
                    let ghost g0 = l.glue;
                    let ghost t0 = l.tainted;
                    let (r, ok, t) = respond(&mut l.glue, &mut l.mirror, &mut l.lits, !l.poisoned, l.allow_unverified, reqs, vars, Ghost(n2), s.observed);
                    if !ok {
                        l.poisoned = true;
                    }
                    if t {
                        l.tainted = true;
                    }
                    theory_delivered(&mut l.theory, &r);
                    proof {
                        lemma_step(&*l, t0, s.added@, r.new_clauses_to_add(), g0);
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
        // The level would overflow `i32`: the shell gives up, and the driver answers `unknown`.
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
                let (reqs, vars) = theory_backtrack(&mut l.theory, &l.glue, new_level);
                let ghost g0 = l.glue;
                let ghost t0 = l.tainted;
                let (r, ok, t) = respond(&mut l.glue, &mut l.mirror, &mut l.lits, !l.poisoned, l.allow_unverified, reqs, vars, Ghost(n2), s.observed);
                if !ok {
                    l.poisoned = true;
                }
                if t {
                    l.tainted = true;
                }
                theory_delivered(&mut l.theory, &r);
                proof {
                    lemma_step(&*l, t0, s.added@, r.new_clauses_to_add(), g0);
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
                let (accept, reqs, vars) = theory_check_model(&mut l.theory, &l.glue, l.mirror.values(), model);
                let ghost g0 = l.glue;
                let ghost t0 = l.tainted;
                let (resp, ok, t) = respond(&mut l.glue, &mut l.mirror, &mut l.lits, !l.poisoned, l.allow_unverified, reqs, vars, s.notifs, s.observed);
                if !ok {
                    l.poisoned = true;
                }
                if t {
                    l.tainted = true;
                }
                if resp.new_external_clauses.len() > 0 || resp.new_observed_vars.len() > 0 {
                    theory_delivered(&mut l.theory, &resp);
                    proof {
                        lemma_step(&*l, t0, s.added@, resp.new_clauses_to_add(), g0);
                    }
                    let ghost obs2 = s.observed@.union(resp.new_vars_to_observe());
                    let ghost added2 = s.added@ + resp.new_clauses_to_add();
                    *self = Shell { live: Some(l), notifs: s.notifs, observed: Ghost(obs2), added: Ghost(added2), accepted: Ghost(None) };
                    CheckFoundModelOutcome::Reject(resp)
                } else {
                    // Nothing to give back: accept. If the callback code wanted to reject, the
                    // model is not trusted, so `sat` is not answered.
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
                let (lit, vars) = theory_decide(&mut l.theory, l.mirror.values());
                let allowed = l.mirror.may_decide(lit, s.notifs, s.observed);
                let ghost g0 = l.glue;
                let ghost t0 = l.tainted;
                let (resp, ok, t) = respond(&mut l.glue, &mut l.mirror, &mut l.lits, !l.poisoned, l.allow_unverified, Vec::new(), vars, s.notifs, s.observed);
                if !ok {
                    l.poisoned = true;
                }
                if t {
                    l.tainted = true;
                }
                theory_delivered(&mut l.theory, &resp);
                let decision = if allowed { Some(lit) } else { None };
                theory_decided(&l.theory, decision);
                proof {
                    lemma_step(&*l, t0, s.added@, resp.new_clauses_to_add(), g0);
                }
                *self = Shell {
                    live: Some(l),
                    notifs: s.notifs,
                    observed: Ghost(s.observed@.union(resp.new_vars_to_observe())),
                    added: Ghost(s.added@ + resp.new_clauses_to_add()),
                    accepted: s.accepted,
                };
                DecideResponse { lit: decision, r: resp }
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

} // verus!
