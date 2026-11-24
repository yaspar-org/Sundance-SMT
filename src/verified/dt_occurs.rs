// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified occurs-check conflict (`datatypes::occurs_check`).
//!
//! The occurs check builds a graph over e-graph classes: an edge from a parent term `p` to a
//! child term `c` when `c` is a recursive child of `p` (`term_constructors`), and finds a
//! cycle `p_0 → c_0 ~ p_1 → c_1 ~ ... → c_{n-1} ~ p_0`, where `c_i ~ p_{i+1}` holds in the
//! e-graph. `occurs_clause` turns the cycle into the clause
//! `¬g_0 ∨ ... ∨ ¬g_{n-1} ∨ ¬eqs`, with `g_i` the literal of the tester of `p_i`'s
//! `term_constructors` entry (if it has one) and `eqs` the equation literals of the
//! explanations of `c_i = p_{i+1}` (`euf::explanation_lits`), sorted and without repeats.
//!
//! Each edge is read back from the terms and checked, not trusted (`edge_check`): the value of
//! the child is a field of the value of the parent (`edge_ok`), because either
//! * `p` is a constructor application `(C a_1 ... a_m)` and `c` is one of the `a_j`; or
//! * `c` is a selector application `(sel_j p)` of a field of constructor `C`, and `p` is built by
//!   `C`: its head is `C`, or the tester `((_ is C) p)`, whose literal is in the clause, holds.
//!
//! A field is lower than its value (`sundance_spec::occurs`), so if every tester and every
//! equation held, the heights would go down all around the cycle: the clause is valid.
//!
//! Call-site obligations: the explanations come from the e-graph's proof forest, whose term slots
//! match the terms (`slots_link`, S6) and whose pairs stand for terms of one sort (`pairs_ok`,
//! S6), and the parents' terms are closed terms of the fragment (S13).

use crate::egraphs::basic::repr::TermSlot;
use crate::solver_state::SolverState;
use crate::verified::clause_buf::ClauseBuf;
#[cfg(verus_only)]
use crate::verified::clause_queue::clause_of;
#[cfg(verus_only)]
use crate::verified::cnf_cache::CNFCache;
use crate::verified::dt_axioms::find_ctor;
#[cfg(verus_only)]
use crate::verified::dt_axioms::{
    built_by, ctor_head, dt_ctx, head_qid, is_sel_app, is_tester_of, lemma_ctor_value,
    lemma_decl_syms, lemma_ident_plain, lemma_tester,
};
use crate::verified::dt_lazy::{dt_of, is_symbol, tester_parts_of};
use crate::verified::euf::explanation_lits;
#[cfg(verus_only)]
use crate::verified::euf::{
    eqs_hold, eview, lemma_explanation_holds, lemma_slots_link_grow, lemma_valid_same_lits,
    pairs_ok, slots_link,
};
use crate::verified::explain::{Explanation, explain};
#[cfg(verus_only)]
use crate::verified::explain::{covers, implied};
use crate::verified::glue::Glue;
#[cfg(verus_only)]
use crate::verified::nnf::lemma_view_args;
use crate::verified::proof_forest::ProofForest;
#[cfg(verus_only)]
use crate::verified::side::ss_ok;
use crate::verified::solver_state_spec::*;
#[cfg(verus_only)]
use crate::verified::term_lits::{denotes_eq, eq_ok, eq_view, lemma_ss_grows_trans};
#[cfg(verus_only)]
use crate::verified::term_table::TermTable;
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::yaspar_spec::*;
#[cfg(verus_only)]
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::denote::*;
#[cfg(verus_only)]
use sundance_spec::occurs::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
#[cfg(verus_only)]
use sundance_spec::syntax::{DtFun, Sig, Sort as SSort, Sym, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::typing::*;
use vstd::prelude::*;
use yaspar_ir::ast::{DatatypeDec, Str, Term};

verus! {

broadcast use {axiom_depth, axiom_uid_injective};

// ---------------------------------------------------------------------------
// Links: the explanations that close the cycle
// ---------------------------------------------------------------------------

/// An explanation of `u = v` (`explain`), together with the term slots it was found in.
pub(crate) struct Link {
    eqs: Vec<(u32, u32)>,
    u: u32,
    v: u32,
    slots: Ghost<Seq<TermSlot>>,
}

impl Link {
    pub(crate) closed spec fn eqs(&self) -> Seq<(u32, u32)> {
        self.eqs@
    }

    pub(crate) closed spec fn u(&self) -> u32 {
        self.u
    }

    pub(crate) closed spec fn v(&self) -> u32 {
        self.v
    }

    pub(crate) closed spec fn slots(&self) -> Seq<TermSlot> {
        self.slots@
    }

    /// The pairs imply `u = v` over the slots. Every link is built by [`link_of`], and the
    /// fields are private, so this holds of every link (the encapsulation argument S2).
    pub(crate) open spec fn wf(&self) -> bool {
        implied(self.slots(), self.eqs(), self.u(), self.v())
    }

    /// The explained pair `(u, v)`.
    pub(crate) fn ends(&self) -> (r: (u32, u32))
        ensures
            r == (self.u(), self.v()),
    {
        (self.u, self.v)
    }

    /// The explanation: pairs of e-graph ids whose equations imply `u = v`.
    pub(crate) fn equalities(&self) -> (r: &Vec<(u32, u32)>)
        ensures
            r@ == self.eqs(),
    {
        &self.eqs
    }
}

/// The explanation of `u = v` in the proof forest `f`, if it explains it (`explain` answers
/// `Equal`); `None` otherwise (`Unrelated`, `Circular`, `Unexplained`).
pub(crate) fn link_of(f: &ProofForest, u: u32, v: u32) -> (r: Option<Link>)
    requires
        f.inv(),
    ensures
        r matches Some(l) ==> l.wf() && l.u() == u && l.v() == v && l.slots() == f.slots(),
{
    match explain(f, u, v) {
        Explanation::Equal(eqs) => Some(Link { eqs, u, v, slots: Ghost(f.slots()) }),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Edges
// ---------------------------------------------------------------------------

/// The claim of an edge of the constructor graph from e-graph id `p` to `ch`: both stand for
/// terms, and in every interpretation in which the guard holds (if there is one), the value of
/// `ch`'s term is lower than the value of `p`'s.
pub(crate) open spec fn edge_ok(vsig: Sig, tt: TermTable, p: u32, ch: u32, guard: Option<Term>) -> bool {
    &&& tt.eterm(p) is Some
    &&& tt.eterm(ch) is Some
    &&& forall|I: Interp|
        #![trigger wf_interp(vsig, I)]
        wf_interp(vsig, I) && (guard matches Some(g) ==> holds(vsig.dt, I, view(vsig, g))) ==> vheight(
            eval(vsig.dt, I, Map::empty(), eview(tt, vsig, ch)),
        ) < vheight(eval(vsig.dt, I, Map::empty(), eview(tt, vsig, p)))
}

/// The e-graph id `e` stands for a closed term of the fragment, if it stands for a term (S13).
pub(crate) open spec fn eid_closed(ss: SolverState, e: u32) -> bool {
    ss_terms(ss).eterm(e) matches Some(t) ==> closed_term(ss_cache(ss).vsig(), t)
}

/// An argument of a constructor application is lower than the application.
proof fn lemma_arg_lower(sig: Sig, x: Term, d: Sym, dec: DatatypeDec, k: int, args: Seq<Term>, j: int)
    requires
        dt_ctx(sig, x, d, dec),
        0 <= k < dec.constructors@.len(),
        repr_of(x) matches ATerm::App(f, a, _) && a@ == args && f.0.indices@.len() == 0
            && f.0.symbol == dec.constructors@[k].ctor,
        0 <= j < args.len(),
    ensures
        forall|I: Interp|
            #![trigger eval(sig.dt, I, Map::empty(), view(sig, x))]
            vheight(eval(sig.dt, I, Map::empty(), view(sig, args[j]))) < vheight(
                eval(sig.dt, I, Map::empty(), view(sig, x)),
            ),
{
    lemma_decl_syms(sig, d, dec, k);
    let c = dec.constructors@[k];
    let name = Sym::Id(str_chars(c.ctor), seq![]);
    let e = Map::<Sym, Value>::empty();
    let f = head_qid(repr_of(x));
    lemma_ident_plain(f.0);
    assert(qid_arith(f) is None);
    lemma_view_args(sig, x, args);
    let vargs = view_all(sig, args);
    let vx = view(sig, x);
    assert(vx == STerm::App(name, vargs));
    assert(vargs[j] == view(sig, args[j]));
    assert forall|I: Interp| #![trigger eval(sig.dt, I, e, vx)] vheight(eval(sig.dt, I, e, view(sig, args[j])))
        < vheight(eval(sig.dt, I, e, vx)) by {
        lemma_eval_seq_index(sig.dt, I, e, vargs, vargs.len() as int);
        let vals = eval_seq(sig.dt, I, e, vargs, vargs.len() as int);
        assert(eval(sig.dt, I, e, vx) == Value::Ctor(d, k as nat, vals));
        assert(vals[j] == eval(sig.dt, I, e, view(sig, args[j])));
        lemma_field_lower(Value::Ctor(d, k as nat, vals), j);
    }
}

/// A selector application `(sel_j x)` of field `j` of constructor `C_k` is lower than `x`, when
/// `x` is built by `C_k`.
proof fn lemma_sel_lower(sig: Sig, x: Term, d: Sym, dec: DatatypeDec, k: int, j: int, s: Term)
    requires
        dt_ctx(sig, x, d, dec),
        0 <= k < dec.constructors@.len(),
        0 <= j < dec.constructors@[k].args@.len(),
        is_sel_app(s, x, dec.constructors@[k].args@[j].0),
    ensures
        forall|I: Interp|
            #![trigger wf_interp(sig, I)]
            wf_interp(sig, I) && built_by(eval(sig.dt, I, Map::empty(), view(sig, x)), d, k) ==> vheight(
                eval(sig.dt, I, Map::empty(), view(sig, s)),
            ) < vheight(eval(sig.dt, I, Map::empty(), view(sig, x))),
{
    lemma_decl_syms(sig, d, dec, k);
    let c = dec.constructors@[k];
    let sel = Sym::Id(str_chars(c.args@[j].0), seq![]);
    let e = Map::<Sym, Value>::empty();
    let vx = view(sig, x);
    let g = head_qid(repr_of(s));
    lemma_ident_plain(g.0);
    assert(qid_arith(g) is None);
    assert(children(repr_of(s)) == seq![x]);
    lemma_view_args(sig, s, seq![x]);
    let vs = seq![vx];
    assert(view_all(sig, seq![x]) =~= vs);
    assert(view(sig, s) == STerm::App(sel, vs));
    assert(sig.dt.funs[sel] == (DtFun::Sel { dt: d, ctor: k as nat, field: j as nat }));
    assert forall|I: Interp| #![trigger wf_interp(sig, I)] wf_interp(sig, I) && built_by(
        eval(sig.dt, I, e, vx),
        d,
        k,
    ) implies vheight(eval(sig.dt, I, e, view(sig, s))) < vheight(eval(sig.dt, I, e, vx)) by {
        let v = eval(sig.dt, I, e, vx);
        assert(env_sorted(sig.dt, I, e, Map::empty()));
        lemma_eval_has_sort(sig, I, e, Map::empty(), vx, SSort::Datatype(d));
        let fs = v->Ctor_2;
        assert(fs.len() == c.args@.len());
        lemma_eval_seq_index(sig.dt, I, e, vs, 1);
        assert(eval_seq(sig.dt, I, e, vs, 1) =~= seq![v]);
        assert(eval(sig.dt, I, e, view(sig, s)) == fs[j]);
        lemma_field_lower(v, j);
    }
}

/// `(x, s)` if `t` is a selector-like application `(s x)` (unindexed, one argument).
fn sel_parts_of(t: &Term) -> (r: Option<(Term, Str)>)
    ensures
        r matches Some(p) ==> is_sel_app(*t, p.0, p.1),
{
    match term_repr(t) {
        ATerm::App(f, args, _) => {
            if args.len() == 1 && f.0.indices.len() == 0 {
                proof {
                    assert(args@ =~= seq![args@[0]]);
                }
                Some((term_clone(&args[0]), str_clone(&f.0.symbol)))
            } else {
                None
            }
        },
        _ => None,
    }
}

/// The index of the selector named `s` among the fields of constructor `k` of `dec`, if any.
fn find_sel(dec: &DatatypeDec, k: usize, s: &Str) -> (r: Option<usize>)
    requires
        k < dec.constructors@.len(),
    ensures
        r matches Some(j) ==> j < dec.constructors@[k as int].args@.len()
            && dec.constructors@[k as int].args@[j as int].0 == *s,
{
    let args = &dec.constructors[k].args;
    let mut j: usize = 0;
    while j < args.len()
        invariant
            j <= args@.len(),
            args@ == dec.constructors@[k as int].args@,
        decreases args@.len() - j,
    {
        if str_eq(s, &args[j].0) {
            return Some(j);
        }
        j = j + 1;
    }
    None
}

/// The index of an argument with uid `u`, if any.
fn find_arg(args: &Vec<Term>, u: u64) -> (r: Option<usize>)
    ensures
        r matches Some(j) ==> j < args@.len() && uid_of(args@[j as int]) == u,
{
    let mut j: usize = 0;
    while j < args.len()
        invariant
            j <= args@.len(),
        decreases args@.len() - j,
    {
        if term_uid(&args[j]) == u {
            return Some(j);
        }
        j = j + 1;
    }
    None
}

/// The index of the constructor at the head of `t` (an unindexed application or constant), if
/// it is a constructor of `dec`.
fn head_ctor(t: &Term, dec: &DatatypeDec) -> (r: Option<usize>)
    ensures
        r matches Some(k) ==> k < dec.constructors@.len() && ctor_head(*t, dec.constructors@[k as int].ctor),
{
    match term_repr(t) {
        ATerm::App(f, _, _) => if f.0.indices.len() == 0 {
            find_ctor(dec, &f.0.symbol)
        } else {
            None
        },
        ATerm::Global(f, _) => if f.0.indices.len() == 0 {
            find_ctor(dec, &f.0.symbol)
        } else {
            None
        },
        _ => None,
    }
}

/// What [`edge_check`] promises for an edge with guard literal `g`: a literal `l` stands for
/// the tester and the edge holds when it does; no literal means the edge holds unguarded.
pub(crate) open spec fn guard_ok(c: CNFCache, tt: TermTable, p: u32, ch: u32, tester: Term, g: Option<i32>) -> bool {
    match g {
        Some(l) => l != i32::MIN && c.denotes(l as int, tester) && edge_ok(c.vsig(), tt, p, ch, Some(tester)),
        None => edge_ok(c.vsig(), tt, p, ch, None),
    }
}

/// An unguarded edge also holds under a guard.
proof fn lemma_guard_weaken(vsig: Sig, tt: TermTable, p: u32, ch: u32, g: Term)
    requires
        edge_ok(vsig, tt, p, ch, None),
    ensures
        edge_ok(vsig, tt, p, ch, Some(g)),
{
    assert forall|I: Interp| #![trigger wf_interp(vsig, I)] wf_interp(vsig, I) && holds(
        vsig.dt,
        I,
        view(vsig, g),
    ) implies vheight(eval(vsig.dt, I, Map::empty(), eview(tt, vsig, ch))) < vheight(
        eval(vsig.dt, I, Map::empty(), eview(tt, vsig, p)),
    ) by {
        assert(wf_interp(vsig, I));
    }
}

/// **The check of an edge** from e-graph id `p` to `ch`, whose parent entry has the tester
/// `tester`: the guard literal (the tester's literal, if it has one) if the child is a field of
/// the parent (see the module documentation), `None` if it cannot be shown to be one.
fn edge_check(ss: &mut SolverState, p: u32, ch: u32, tester: &Term) -> (r: Option<Option<i32>>)
    requires
        ss_ok(*old(ss)),
        ss_terms(*old(ss)).inv(),
        wf_sig(ss_cache(*old(ss)).vsig()),
        eid_closed(*old(ss), p),
    ensures
        ss_cache(*final(ss)) == ss_cache(*old(ss)),
        ss_terms(*final(ss)) == ss_terms(*old(ss)),
        ctx_sig(ss_ctx(*final(ss))) == ctx_sig(ss_ctx(*old(ss))),
        interned(ss_ctx(*old(ss))).subset_of(interned(ss_ctx(*final(ss)))),
        r matches Some(g) ==> guard_ok(ss_cache(*old(ss)), ss_terms(*old(ss)), p, ch, *tester, g),
{
    let ghost s0 = *ss;
    let ghost vsig = ss_cache(s0).vsig();
    let ghost tt = ss_terms(s0);
    let ghost e = Map::<Sym, Value>::empty();
    // The terms of the two ids.
    let pu = match ss_terms_ref(ss).solver_uid(p) {
        Some(u) => u,
        None => return None,
    };
    let pt = match ss_terms_ref(ss).get_ref(pu) {
        Some(t) => term_clone(t),
        None => return None,
    };
    let cu = match ss_terms_ref(ss).solver_uid(ch) {
        Some(u) => u,
        None => return None,
    };
    let ct = match ss_terms_ref(ss).get_ref(cu) {
        Some(t) => term_clone(t),
        None => return None,
    };
    proof {
        tt.lemma_eterm(pu);
        tt.lemma_eterm(cu);
        assert(tt.eterm(p) == Some(pt));
        assert(tt.eterm(ch) == Some(ct));
        assert(eview(tt, vsig, p) == view(vsig, pt));
        assert(eview(tt, vsig, ch) == view(vsig, ct));
    }
    let guard = ss_cache_ref(ss).lookup(tester);
    proof {
        if let Some(l) = guard {
            ss_cache(s0).lemma_mapped_lit_ok(l as int);
        }
    }
    let is = is_symbol(ss);
    let (_sort, dec) = match dt_of(ss, &pt) {
        Some(x) => x,
        None => return None,
    };
    let ghost d = sort_view(vsig, _sort)->Datatype_0;
    // `p` is `(C_k a_1 ... a_m)` and `ch` is some `a_j`.
    if let ATerm::App(f, args, _) = term_repr(&pt) {
        if f.0.indices.len() == 0 {
            if let Some(_k) = find_ctor(&dec, &f.0.symbol) {
                if let Some(_j) = find_arg(args, term_uid(&ct)) {
                    proof {
                        assert(ct == args@[_j as int]);
                        lemma_arg_lower(vsig, pt, d, dec, _k as int, args@, _j as int);
                        assert forall|I: Interp| #![trigger wf_interp(vsig, I)] wf_interp(vsig, I) implies vheight(
                            eval(vsig.dt, I, e, eview(tt, vsig, ch)),
                        ) < vheight(eval(vsig.dt, I, e, eview(tt, vsig, p))) by {
                            assert(eval(vsig.dt, I, e, view(vsig, pt)) == eval(vsig.dt, I, e, view(vsig, pt)));
                        }
                        assert(edge_ok(vsig, tt, p, ch, None));
                        lemma_guard_weaken(vsig, tt, p, ch, *tester);
                    }
                    return Some(guard);
                }
            }
        }
    }
    // `ch` is `(sel_j p)` for a field `j` of a constructor `C_k` that builds `p`.
    let (x, s) = match sel_parts_of(&ct) {
        Some(q) => q,
        None => return None,
    };
    if term_uid(&x) != term_uid(&pt) {
        return None;
    }
    proof {
        assert(x == pt);
    }
    // `C_k` is `p`'s head: no guard is needed.
    if let Some(k) = head_ctor(&pt, &dec) {
        if let Some(_j) = find_sel(&dec, k, &s) {
            proof {
                lemma_ctor_value(vsig, pt, d, dec, k as int);
                lemma_sel_lower(vsig, pt, d, dec, k as int, _j as int, ct);
                assert forall|I: Interp| #![trigger wf_interp(vsig, I)] wf_interp(vsig, I) implies vheight(
                    eval(vsig.dt, I, e, eview(tt, vsig, ch)),
                ) < vheight(eval(vsig.dt, I, e, eview(tt, vsig, p))) by {
                    assert(built_by(eval(vsig.dt, I, e, view(vsig, pt)), d, k as int));
                }
                assert(edge_ok(vsig, tt, p, ch, None));
                lemma_guard_weaken(vsig, tt, p, ch, *tester);
            }
            return Some(guard);
        }
    }
    // `C_k` is the constructor of the tester `((_ is C_k) p)`, whose literal guards the edge.
    let l = match guard {
        Some(l) => l,
        None => return None,
    };
    if l == i32::MIN {
        return None;
    }
    let (tx, c) = match tester_parts_of(tester, &is) {
        Some(q) => q,
        None => return None,
    };
    if term_uid(&tx) != term_uid(&pt) {
        return None;
    }
    let k = match find_ctor(&dec, &c) {
        Some(k) => k,
        None => return None,
    };
    let _j = match find_sel(&dec, k, &s) {
        Some(j) => j,
        None => return None,
    };
    proof {
        assert(tx == pt);
        lemma_tester(vsig, pt, d, dec, k as int, *tester);
        lemma_sel_lower(vsig, pt, d, dec, k as int, _j as int, ct);
        assert forall|I: Interp| #![trigger wf_interp(vsig, I)] wf_interp(vsig, I) && holds(
            vsig.dt,
            I,
            view(vsig, *tester),
        ) implies vheight(eval(vsig.dt, I, e, eview(tt, vsig, ch))) < vheight(
            eval(vsig.dt, I, e, eview(tt, vsig, p)),
        ) by {
            assert(built_by(eval(vsig.dt, I, e, view(vsig, pt)), d, k as int));
        }
        assert(edge_ok(vsig, tt, p, ch, Some(*tester)));
    }
    Some(Some(l))
}

// ---------------------------------------------------------------------------
// The clause
// ---------------------------------------------------------------------------

/// `c` sorted and without repeated literals (`sort_unstable` then `dedup`), by insertion. Only
/// the set of literals matters for validity, so only that is specified.
fn sort_dedup(c: Vec<i32>) -> (r: Vec<i32>)
    ensures
        forall|i: int| #![trigger r@[i]] 0 <= i < r@.len() ==> c@.contains(r@[i]),
        forall|i: int| #![trigger c@[i]] 0 <= i < c@.len() ==> r@.contains(c@[i]),
{
    let mut r: Vec<i32> = Vec::new();
    let mut i: usize = 0;
    while i < c.len()
        invariant
            i <= c@.len(),
            forall|m: int| #![trigger r@[m]] 0 <= m < r@.len() ==> c@.contains(r@[m]),
            forall|m: int| #![trigger c@[m]] 0 <= m < i ==> r@.contains(c@[m]),
        decreases c@.len() - i,
    {
        let x = c[i];
        let mut k: usize = 0;
        while k < r.len() && r[k] < x
            invariant
                k <= r@.len(),
            decreases r@.len() - k,
        {
            k = k + 1;
        }
        if k < r.len() && r[k] == x {
            proof {
                assert(r@[k as int] == c@[i as int]);
            }
        } else {
            let ghost r0 = r@;
            r.insert(k, x);
            proof {
                r0.insert_ensures(k as int, x);
                assert(r@[k as int] == c@[i as int]);
                assert forall|m: int| #![trigger r@[m]] 0 <= m < r@.len() implies c@.contains(r@[m]) by {
                    if m < k {
                        assert(r@[m] == r0[m]);
                    } else if m > k {
                        assert(r@[(m - 1) + 1] == r0[m - 1]);
                    }
                }
                assert forall|m: int| #![trigger c@[m]] 0 <= m < i implies r@.contains(c@[m]) by {
                    let q = choose|q: int| 0 <= q < r0.len() && r0[q] == c@[m];
                    if q < k {
                        assert(r@[q] == r0[q]);
                    } else {
                        assert(r@[q + 1] == r0[q]);
                    }
                }
            }
        }
        proof {
            assert forall|m: int| #![trigger c@[m]] 0 <= m < i + 1 implies r@.contains(c@[m]) by {
                if m == i {
                    assert(r@[k as int] == c@[m]);
                }
            }
        }
        i = i + 1;
    }
    r
}

/// **The cycle clause is valid.** `full` holds the negated guard literals of the edges and the
/// negated equation literals `ls` of the explanations `all`, and nothing else; edge `i` goes
/// from `ps[i]` to `cs[i]`, and its link explains `cs[i] = ps[i + 1]` (cyclically) by pairs of
/// `all`.
proof fn lemma_cycle_valid(
    c: CNFCache,
    tt: TermTable,
    ps: Seq<u32>,
    cs: Seq<u32>,
    testers: Seq<Term>,
    gs: Seq<Option<i32>>,
    links: Seq<Link>,
    all: Seq<(u32, u32)>,
    ls: Seq<i32>,
    full: Seq<i32>,
)
    requires
        c.inv(),
        ps.len() > 0,
        cs.len() == ps.len(),
        testers.len() == ps.len(),
        gs.len() == ps.len(),
        links.len() == ps.len(),
        forall|i: int|
            #![trigger gs[i]]
            0 <= i < ps.len() ==> guard_ok(c, tt, ps[i], cs[i], testers[i], gs[i]),
        forall|i: int|
            #![trigger links[i]]
            0 <= i < ps.len() ==> {
                &&& links[i].wf()
                &&& links[i].u() == cs[i]
                &&& links[i].v() == ps[(i + 1) % (ps.len() as int)]
                &&& slots_link(links[i].slots(), tt, c.vsig())
                &&& covers(all, links[i].eqs())
            },
        ls.len() == all.len(),
        forall|k: int|
            #![trigger ls[k]]
            0 <= k < ls.len() ==> ls[k] != i32::MIN && denotes_eq(c, tt, -(ls[k] as int), all[k].0, all[k].1),
        forall|i: int|
            #![trigger gs[i]]
            0 <= i < ps.len() ==> (gs[i] matches Some(l) ==> full.contains((-l) as i32)),
        forall|k: int| #![trigger ls[k]] 0 <= k < ls.len() ==> full.contains(ls[k]),
        forall|m: int|
            #![trigger full[m]]
            0 <= m < full.len() ==> full[m] != 0 && c.lits().contains_key(var_of(full[m] as int)),
    ensures
        valid_clause(c.sig(), c.lits(), clause_of(full)),
{
    let sig = c.sig();
    let vsig = c.vsig();
    let lits = c.lits();
    let n = ps.len() as int;
    let e = Map::<Sym, Value>::empty();
    let cl = clause_of(full);
    c.lemma_vsig_extends();
    assert forall|m: int| #![trigger cl[m]] 0 <= m < cl.len() implies cl[m] != 0 && lits.contains_key(
        var_of(cl[m]),
    ) by {
        assert(cl[m] == full[m] as int);
    }
    assert forall|I: Interp| #[trigger] wf_interp(sig, I) implies clause_sat(induced(sig.dt, I, lits), cl) by {
        let a = induced(sig.dt, I, lits);
        if !clause_sat(a, cl) {
            // Every literal of the clause is false.
            assert forall|m: int| 0 <= m < full.len() implies !lit_true(a, #[trigger] full[m] as int) by {
                assert(cl[m] == full[m] as int);
            }
            lemma_wf_interp_mono(vsig, sig, I);
            // The equations of the explanations hold.
            assert forall|k: int| #![trigger all[k]] 0 <= k < all.len() implies holds(
                sig.dt,
                I,
                eq_view(vsig, tt.eterm(all[k].0).unwrap(), tt.eterm(all[k].1).unwrap()),
            ) by {
                assert(denotes_eq(c, tt, -(ls[k] as int), all[k].0, all[k].1));
                let m = choose|m: int| 0 <= m < full.len() && full[m] == ls[k];
                assert(!lit_true(a, full[m] as int));
                assert(lit_true(a, -(ls[k] as int)));
            }
            // So each edge's child has the value of the next parent, and is lower than its own
            // parent.
            let pv = Seq::new(n as nat, |i: int| eval(sig.dt, I, e, eview(tt, vsig, ps[i])));
            let cv = Seq::new(n as nat, |i: int| eval(sig.dt, I, e, eview(tt, vsig, cs[i])));
            assert forall|i: int| 0 <= i < n implies vheight(#[trigger] cv[i]) < vheight(pv[i]) && cv[i]
                == pv[(i + 1) % n] by {
                let lk = links[i];
                assert(links[i].wf());
                assert forall|q: int| #![trigger lk.eqs()[q]] 0 <= q < lk.eqs().len() implies holds(
                    sig.dt,
                    I,
                    eq_view(vsig, tt.eterm(lk.eqs()[q].0).unwrap(), tt.eterm(lk.eqs()[q].1).unwrap()),
                ) by {
                    assert(covers(all, lk.eqs()));
                    let k = choose|k: int| 0 <= k < all.len() && all[k] == lk.eqs()[q];
                    assert(all[k] == lk.eqs()[q]);
                }
                assert(eqs_hold(sig.dt, I, tt, vsig, lk.eqs()));
                lemma_explanation_holds(lk.slots(), tt, vsig, lk.eqs(), cs[i], ps[(i + 1) % n], sig.dt, I);
                assert(gs[i] == gs[i]);
                assert(guard_ok(c, tt, ps[i], cs[i], testers[i], gs[i]));
                match gs[i] {
                    Some(l) => {
                        assert(full.contains((-l) as i32));
                        let m = choose|m: int| 0 <= m < full.len() && full[m] == (-l) as i32;
                        assert(!lit_true(a, full[m] as int));
                        assert(lit_true(a, l as int));
                        assert(c.denotes(l as int, testers[i]));
                        assert(holds(sig.dt, I, view(vsig, testers[i])));
                        assert(edge_ok(vsig, tt, ps[i], cs[i], Some(testers[i])));
                        assert(wf_interp(vsig, I));
                    },
                    None => {
                        assert(edge_ok(vsig, tt, ps[i], cs[i], None));
                        assert(wf_interp(vsig, I));
                    },
                }
            }
            assert forall|i: int| 0 <= i < n - 1 implies #[trigger] cv[i] == pv[i + 1] by {
                assert((i + 1) % n == i + 1) by (nonlinear_arith)
                    requires
                        0 <= i + 1 < n,
                ;
                assert(cv[i] == pv[(i + 1) % n]);
            }
            assert(((n - 1) + 1) % n == 0) by (nonlinear_arith)
                requires n > 0;
            assert(cv[n - 1] == pv[((n - 1) + 1) % n]);
            lemma_no_descent_cycle(pv, cv);
        }
    }
}

/// **The occurs-check conflict** of the cycle of edges `parents[i] → children[i]` (e-graph ids;
/// `testers[i]` is the tester of `parents[i]`'s `term_constructors` entry), closed by the links
/// `links[i]`, which explain `children[i] = parents[i + 1]` (cyclically): the clause of the
/// module documentation, proved valid, as a buffer of one clause for `Glue::push_proved`.
/// `None` if an edge or a link is not what it should be (which the caller treats as a bug).
///
/// `glue` is the solver's glue, which tracks `ss`'s cache (S3); it provides `wf_sig`.
/// Call-site obligations: each link's slots match the terms and its pairs stand for terms of
/// one sort (S6), and each parent's term is a closed term of the fragment (S13).
pub(crate) fn occurs_clause(
    glue: &Glue,
    ss: &mut SolverState,
    parents: &Vec<u32>,
    children: &Vec<u32>,
    testers: &Vec<Term>,
    links: &Vec<Link>,
) -> (r: Option<ClauseBuf>)
    requires
        glue.inv(),
        glue.tracks(&ss_cache(*old(ss))),
        ss_ok(*old(ss)),
        ss_terms(*old(ss)).inv(),
        children@.len() == parents@.len(),
        testers@.len() == parents@.len(),
        links@.len() == parents@.len(),
        forall|i: int| #![trigger parents@[i]] 0 <= i < parents@.len() ==> eid_closed(*old(ss), parents@[i]),
        forall|i: int|
            #![trigger links@[i]]
            0 <= i < links@.len() ==> {
                &&& links@[i].wf()
                &&& slots_link(links@[i].slots(), ss_terms(*old(ss)), ss_cache(*old(ss)).vsig())
                &&& pairs_ok(*old(ss), links@[i].eqs())
            },
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_terms(*old(ss)).grows_to(&ss_terms(*final(ss))),
        r matches Some(b) ==> {
            &&& b.wf()
            &&& b.tracks(&ss_cache(*final(ss)))
            &&& b.hyps() == Seq::<STerm>::empty()
            &&& b.view().len() == 1
            &&& b.proved()[0]
        },
{
    let _ = glue;
    let ghost s0 = *ss;
    let ghost vsig = ss_cache(s0).vsig();
    let ghost t0 = ss_terms(s0);
    proof {
        glue.lemma_wf_sig();
        ss_cache(s0).lemma_grows_refl();
        t0.lemma_grows_refl();
    }
    let n = parents.len();
    if n == 0 {
        return None;
    }
    // Check the edges and the ends of the links; collect the negated guards.
    let mut lits: Vec<i32> = Vec::new();
    let ghost mut gs: Seq<Option<i32>> = Seq::empty();
    let mut i: usize = 0;
    while i < n
        invariant
            n == parents@.len(),
            children@.len() == n,
            testers@.len() == n,
            links@.len() == n,
            i <= n,
            ss_cache(*ss) == ss_cache(s0),
            ss_terms(*ss) == t0,
            ctx_sig(ss_ctx(*ss)) == ctx_sig(ss_ctx(s0)),
            interned(ss_ctx(s0)).subset_of(interned(ss_ctx(*ss))),
            ss_ok(s0),
            s0 == *old(ss),
            t0 == ss_terms(s0),
            t0.inv(),
            ss_cache(s0).grows_to(&ss_cache(s0)),
            t0.grows_to(&t0),
            wf_sig(vsig),
            vsig == ss_cache(s0).vsig(),
            forall|q: int| #![trigger parents@[q]] 0 <= q < n ==> eid_closed(s0, parents@[q]),
            gs.len() == i,
            forall|q: int|
                #![trigger gs[q]]
                0 <= q < i ==> guard_ok(ss_cache(s0), t0, parents@[q], children@[q], testers@[q], gs[q]),
            forall|q: int|
                #![trigger links@[q]]
                0 <= q < i ==> links@[q].u() == children@[q] && links@[q].v() == parents@[(q + 1) % (n as int)],
            forall|q: int| #![trigger gs[q]] 0 <= q < i ==> (gs[q] matches Some(l) ==> lits@.contains((-l) as i32)),
            forall|m: int|
                #![trigger lits@[m]]
                0 <= m < lits@.len() ==> lits@[m] != 0 && ss_cache(s0).lits().contains_key(
                    var_of(lits@[m] as int),
                ),
        decreases n - i,
    {
        let next = if i + 1 < n {
            i + 1
        } else {
            0
        };
        proof {
            assert(next as int == (i as int + 1) % (n as int)) by (nonlinear_arith)
                requires
                    next as int == (if i + 1 < n { i + 1 } else { 0 }) as int,
                    i < n,
            ;
        }
        let (u, v) = links[i].ends();
        if u != children[i] || v != parents[next] {
            return None;
        }
        proof {
            assert(eid_closed(s0, parents@[i as int]));
        }
        let g = match edge_check(ss, parents[i], children[i], &testers[i]) {
            Some(g) => g,
            None => return None,
        };
        let ghost lits0 = lits@;
        match g {
            Some(l) => {
                proof {
                    assert(ss_cache(s0).denotes(l as int, testers@[i as int]));
                    assert(var_of(-(l as int)) == var_of(l as int));
                }
                lits.push(-l);
                proof {
                    assert(lits@[lits@.len() - 1] == (-l) as i32);
                    assert forall|m: int| #![trigger lits@[m]] 0 <= m < lits@.len() implies lits@[m] != 0
                        && ss_cache(s0).lits().contains_key(var_of(lits@[m] as int)) by {
                        if m < lits0.len() {
                            assert(lits@[m] == lits0[m]);
                        }
                    }
                }
            },
            None => {},
        }
        proof {
            let gs0 = gs;
            gs = gs.push(g);
            assert forall|q: int| #![trigger gs[q]] 0 <= q < i + 1 implies (gs[q] matches Some(l)
                ==> lits@.contains((-l) as i32)) by {
                if q < i {
                    assert(gs[q] == gs0[q]);
                    if let Some(l) = gs[q] {
                        let m = choose|m: int| 0 <= m < lits0.len() && lits0[m] == (-l) as i32;
                        assert(lits@[m] == lits0[m]);
                    }
                } else if let Some(l) = gs[q] {
                    assert(lits@[lits@.len() - 1] == (-l) as i32);
                }
            }
            assert forall|q: int| #![trigger gs[q]] 0 <= q < i + 1 implies guard_ok(
                ss_cache(s0),
                t0,
                parents@[q],
                children@[q],
                testers@[q],
                gs[q],
            ) by {
                if q < i {
                    assert(gs[q] == gs0[q]);
                }
            }
        }
        i = i + 1;
    }
    let ghost s1 = *ss;
    // All the explanations, in order.
    let mut all: Vec<(u32, u32)> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == links@.len(),
            i <= n,
            forall|q: int| #![trigger links@[q]] 0 <= q < i ==> covers(all@, links@[q].eqs()),
            forall|k: int|
                #![trigger all@[k]]
                0 <= k < all@.len() ==> ss_terms(s1).eterm(all@[k].0) is Some && ss_terms(s1).eterm(
                    all@[k].1,
                ) is Some && eq_ok(s1, all@[k].0, all@[k].1),
            forall|q: int| #![trigger links@[q]] 0 <= q < n ==> pairs_ok(s0, links@[q].eqs()),
            ss_cache(s1) == ss_cache(s0),
            ss_terms(s1) == t0,
            t0 == ss_terms(s0),
        decreases n - i,
    {
        let eqs = links[i].equalities();
        let ghost a0 = all@;
        let mut k: usize = 0;
        while k < eqs.len()
            invariant
                k <= eqs@.len(),
                i < links@.len(),
                eqs@ == links@[i as int].eqs(),
                all@ == a0 + eqs@.take(k as int),
            decreases eqs@.len() - k,
        {
            all.push(eqs[k]);
            k = k + 1;
            proof {
                assert(all@ =~= a0 + eqs@.take(k as int));
            }
        }
        proof {
            assert(eqs@.take(eqs@.len() as int) =~= eqs@);
            assert(all@ == a0 + eqs@);
            assert(pairs_ok(s0, links@[i as int].eqs()));
            assert forall|q: int| #![trigger links@[q]] 0 <= q < i + 1 implies covers(all@, links@[q].eqs()) by {
                let es = links@[q].eqs();
                if q < i {
                    assert(covers(a0, es));
                    assert forall|m: int| #![trigger es[m]] 0 <= m < es.len() implies all@.contains(es[m]) by {
                        let w = choose|w: int| 0 <= w < a0.len() && a0[w] == es[m];
                        assert(all@[w] == a0[w]);
                    }
                } else {
                    assert forall|m: int| #![trigger es[m]] 0 <= m < es.len() implies all@.contains(es[m]) by {
                        assert(all@[a0.len() + m] == es[m]);
                    }
                }
            }
            assert forall|w: int| #![trigger all@[w]] 0 <= w < all@.len() implies ss_terms(s1).eterm(
                all@[w].0,
            ) is Some && ss_terms(s1).eterm(all@[w].1) is Some && eq_ok(s1, all@[w].0, all@[w].1) by {
                if w < a0.len() {
                    assert(all@[w] == a0[w]);
                } else {
                    let m = w - a0.len();
                    assert(all@[w] == eqs@[m]);
                    let es = links@[i as int].eqs();
                    assert(es[m] == eqs@[m]);
                    assert(pairs_ok(s0, es));
                    assert(ss_terms(s0).eterm(es[m].0) is Some && ss_terms(s0).eterm(es[m].1) is Some
                        && eq_ok(s0, es[m].0, es[m].1));
                }
            }
        }
        i = i + 1;
    }
    // The negated equation literals.
    let ls = explanation_lits(ss, all.as_slice());
    let ghost s2 = *ss;
    let ghost c2 = ss_cache(s2);
    let ghost t2 = ss_terms(s2);
    let ghost lits1 = lits@;
    let mut k: usize = 0;
    while k < ls.len()
        invariant
            k <= ls@.len(),
            lits@ == lits1 + ls@.take(k as int),
        decreases ls@.len() - k,
    {
        lits.push(ls[k]);
        k = k + 1;
        proof {
            assert(lits@ =~= lits1 + ls@.take(k as int));
        }
    }
    proof {
        assert(ls@.take(ls@.len() as int) =~= ls@);
        let full = lits@;
        assert(full == lits1 + ls@);
        let c0 = ss_cache(s0);
        assert(c0.grows_to(&c2));
        assert(sundance_spec::syntax::sig_extends(c0.sig(), c2.sig()));
        // Transport the edges' claims and the links to the final cache and term table.
        assert forall|q: int| #![trigger gs[q]] 0 <= q < n implies guard_ok(
            c2,
            t2,
            parents@[q],
            children@[q],
            testers@[q],
            gs[q],
        ) by {
            assert(guard_ok(c0, t0, parents@[q], children@[q], testers@[q], gs[q]));
            t0.lemma_eterm_stable(&t2, parents@[q]);
            t0.lemma_eterm_stable(&t2, children@[q]);
            if let Some(l) = gs[q] {
                lemma_denotes_extend(
                    c0.sig(),
                    c2.sig(),
                    c0.lits(),
                    c2.lits(),
                    l as int,
                    view(vsig, testers@[q]),
                );
            }
        }
        assert forall|q: int| #![trigger links@[q]] 0 <= q < n implies {
            &&& links@[q].wf()
            &&& links@[q].u() == children@[q]
            &&& links@[q].v() == parents@[(q + 1) % (n as int)]
            &&& slots_link(links@[q].slots(), t2, c2.vsig())
            &&& covers(all@, links@[q].eqs())
        } by {
            lemma_slots_link_grow(links@[q].slots(), t0, t2, vsig);
        }
        assert forall|q: int| #![trigger gs[q]] 0 <= q < n implies (gs[q] matches Some(l) ==> full.contains((-l) as i32)) by {
            if let Some(l) = gs[q] {
                let m = choose|m: int| 0 <= m < lits1.len() && lits1[m] == (-l) as i32;
                assert(full[m] == lits1[m]);
            }
        }
        assert forall|w: int| #![trigger ls@[w]] 0 <= w < ls@.len() implies full.contains(ls@[w]) by {
            assert(full[lits1.len() + w] == ls@[w]);
        }
        assert forall|m: int| #![trigger full[m]] 0 <= m < full.len() implies full[m] != 0
            && c2.lits().contains_key(var_of(full[m] as int)) by {
            if m < lits1.len() {
                assert(full[m] == lits1[m]);
            } else {
                let w = m - lits1.len();
                assert(full[m] == ls@[w]);
                assert(denotes_eq(c2, t2, -(ls@[w] as int), all@[w].0, all@[w].1));
                assert(var_of(-(ls@[w] as int)) == var_of(ls@[w] as int));
            }
        }
        lemma_cycle_valid(c2, t2, parents@, children@, testers@, gs, links@, all@, ls@, full);
    }
    let clause = sort_dedup(lits);
    proof {
        lemma_valid_same_lits(c2.sig(), c2.lits(), lits@, clause@);
    }
    let cache = ss_cache_ref(ss);
    let mut buf = ClauseBuf::new(cache);
    buf.push_valid(cache, clause);
    Some(buf)
}

} // verus!
