// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified negation normal form.
//!
//! [`nnf`] is Sundance's NNF (formerly `cnf.rs::nnf_impl`), moved into `verus!`. Its
//! postcondition is `nnf_rel(vsig, t, r, pol)` (`view.rs`): if `t` is a closed, well-sorted
//! formula in the fragment, then so is `r`, and in every well-formed interpretation `r` has the
//! truth value of `t` (`pol`) or of `(not t)` (`!pol`). The NNF cache (`CNFCache::nnf_lookup` /
//! `nnf_store`) holds only entries satisfying the same relation.
//!
//! The translation is unchanged, including the order in which terms are allocated (which fixes
//! the term uids), with two exceptions for degenerate inputs the typechecker does not produce:
//! `(distinct)` and `(xor)` with no arguments are kept as atoms (they used to panic), and a
//! Boolean `(distinct x)` with one argument becomes `true` (it used to become `false`, which is
//! wrong: one value is pairwise distinct).
//!
//! The function recurses on terms it allocates (for example the `and`/`or` expansion of a
//! Boolean `=`), so it has no `decreases` measure; termination is out of scope.

#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::{cnf_cache::CNFCache, yaspar_spec::*};
#[cfg(verus_only)]
use sundance_spec::semantics::*;
#[cfg(verus_only)]
use sundance_spec::syntax::{ArithOp, Sig, Sort as SSort, Term as STerm, sig_extends};
#[cfg(verus_only)]
use sundance_spec::tseitin::{lemma_holds_andor, lemma_wf_andor, mk_andor};
#[cfg(verus_only)]
use sundance_spec::typing::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use yaspar_ir::ast::QualifiedIdentifier;
use yaspar_ir::ast::{Context, Term};

verus! {

broadcast use axiom_depth;

// ---------------------------------------------------------------------------
// The view of allocated terms
// ---------------------------------------------------------------------------

/// `frag_seq` over the arguments of `t` is "every argument is in the fragment".
pub proof fn lemma_frag_seq_index(t: Term, ts: Seq<Term>, n: int)
    requires
        ts.len() <= children(repr_of(t)).len(),
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] ts[i] == children(repr_of(t))[i],
        0 <= n <= ts.len(),
    ensures
        frag_seq(ts, n, depth(t)) == (forall|i: int| 0 <= i < n ==> #[trigger] in_fragment(ts[i])),
    decreases n,
{
    if n > 0 {
        lemma_frag_seq_index(t, ts, n - 1);
        assert(ts[n - 1] == children(repr_of(t))[n - 1]);
        assert(depth(ts[n - 1]) < depth(t));
        assert(frag_seq(ts, n, depth(t)) == (frag_seq(ts, n - 1, depth(t)) && frag_child(
            ts[n - 1],
            depth(t),
        )));
        assert(frag_child(ts[n - 1], depth(t)) == in_fragment(ts[n - 1]));
        if frag_seq(ts, n, depth(t)) {
            assert forall|i: int| 0 <= i < n implies #[trigger] in_fragment(ts[i]) by {
                if i < n - 1 {
                    assert(frag_seq(ts, n - 1, depth(t)));
                }
            }
        }
        if forall|i: int| 0 <= i < n ==> #[trigger] in_fragment(ts[i]) {
            assert forall|i: int| 0 <= i < n - 1 implies #[trigger] in_fragment(ts[i]) by {
                assert(in_fragment(ts[i]));
            }
            assert(in_fragment(ts[n - 1]));
        }
    }
}

/// The view and fragment membership of an n-ary term, through the arguments `ts` (a prefix of
/// its children).
pub proof fn lemma_view_args(sig: Sig, t: Term, ts: Seq<Term>)
    requires
        ts.len() <= children(repr_of(t)).len(),
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] ts[i] == children(repr_of(t))[i],
    ensures
        view_seq(sig, ts, ts.len() as int, depth(t)) == view_all(sig, ts),
        frag_seq(ts, ts.len() as int, depth(t)) == (forall|i: int|
            0 <= i < ts.len() ==> #[trigger] in_fragment(ts[i])),
{
    lemma_view_seq_index(sig, t, ts, ts.len() as int);
    lemma_frag_seq_index(t, ts, ts.len() as int);
    assert(view_seq(sig, ts, ts.len() as int, depth(t)) =~= view_all(sig, ts));
}

pub proof fn lemma_view_not(sig: Sig, r: Term, a: Term)
    requires
        repr_of(r) == ATerm::Not(a),
    ensures
        view(sig, r) == STerm::Not(Box::new(view(sig, a))),
        in_fragment(r) == in_fragment(a),
{
    assert(children(repr_of(r)) == seq![a]);
    lemma_view_child(sig, r, 0);
    assert(depth(a) < depth(r));
}

pub proof fn lemma_view_eq2(sig: Sig, r: Term, a: Term, b: Term)
    requires
        repr_of(r) == ATerm::Eq(a, b),
    ensures
        view(sig, r) == STerm::Eq(Box::new(view(sig, a)), Box::new(view(sig, b))),
        in_fragment(r) == (in_fragment(a) && in_fragment(b)),
{
    lemma_view_eq(sig, r, a, b);
    assert(children(repr_of(r)) == seq![a, b]);
    assert(depth(children(repr_of(r))[0]) < depth(r));
    assert(depth(children(repr_of(r))[1]) < depth(r));
}

pub proof fn lemma_view_annot(sig: Sig, r: Term, a: Term)
    requires
        repr_of(r) matches ATerm::Annotated(x, _) && x == a,
    ensures
        view(sig, r) == view(sig, a),
        in_fragment(r) == in_fragment(a),
{
    assert(children(repr_of(r)) == seq![a]);
    lemma_view_child(sig, r, 0);
    assert(depth(a) < depth(r));
}

pub proof fn lemma_view_ite(sig: Sig, r: Term, c: Term, a: Term, b: Term)
    requires
        repr_of(r) == ATerm::Ite(c, a, b),
    ensures
        view(sig, r) == STerm::Ite(
            Box::new(view(sig, c)),
            Box::new(view(sig, a)),
            Box::new(view(sig, b)),
        ),
        in_fragment(r) == (in_fragment(c) && in_fragment(a) && in_fragment(b)),
{
    assert(children(repr_of(r)) == seq![c, a, b]);
    lemma_view_child(sig, r, 0);
    lemma_view_child(sig, r, 1);
    lemma_view_child(sig, r, 2);
    assert(depth(children(repr_of(r))[0]) < depth(r));
    assert(depth(children(repr_of(r))[1]) < depth(r));
    assert(depth(children(repr_of(r))[2]) < depth(r));
}

/// `(and ts)` (`is_and`) or `(or ts)`.
pub open spec fn is_andor(r: Term, ts: Seq<Term>, is_and: bool) -> bool {
    if is_and {
        repr_of(r) matches ATerm::And(v) && v@ == ts
    } else {
        repr_of(r) matches ATerm::Or(v) && v@ == ts
    }
}

pub proof fn lemma_view_andor(sig: Sig, r: Term, ts: Seq<Term>, is_and: bool)
    requires
        is_andor(r, ts, is_and),
    ensures
        view(sig, r) == mk_andor(view_all(sig, ts), is_and),
        in_fragment(r) == (forall|i: int| 0 <= i < ts.len() ==> #[trigger] in_fragment(ts[i])),
{
    assert(children(repr_of(r)) == ts);
    lemma_view_args(sig, r, ts);
}

pub proof fn lemma_view_implies(sig: Sig, r: Term, hs: Seq<Term>, c: Term)
    requires
        repr_of(r) matches ATerm::Implies(v, x) && v@ == hs && x == c,
    ensures
        view(sig, r) == STerm::Implies(view_all(sig, hs), Box::new(view(sig, c))),
        in_fragment(r) == ((forall|i: int| 0 <= i < hs.len() ==> #[trigger] in_fragment(hs[i]))
            && in_fragment(c)),
{
    assert(children(repr_of(r)) == hs.push(c));
    lemma_view_args(sig, r, hs);
    lemma_view_child(sig, r, hs.len() as int);
    assert(children(repr_of(r))[hs.len() as int] == c);
    assert(depth(c) < depth(r));
}

pub proof fn lemma_view_bool_const(sig: Sig, r: Term, b: bool)
    requires
        repr_of(r) matches ATerm::Constant(c, _) && const_view(c) == ConstView::Bool(b),
    ensures
        view(sig, r) == STerm::BoolLit(b),
        in_fragment(r),
        fwf(sig, r),
{
}

// ---------------------------------------------------------------------------
// Semantics of Boolean connectives
// ---------------------------------------------------------------------------

/// `holds` of a negation.
pub proof fn lemma_holds_not(dt: sundance_spec::syntax::DtSig, I: Interp, a: STerm)
    ensures
        holds(dt, I, STerm::Not(Box::new(a))) == !holds(dt, I, a),
{
}

// ---------------------------------------------------------------------------
// The NNF steps
// ---------------------------------------------------------------------------

/// `m` means the same as `t`: the NNF of `t` may be computed as the NNF of `m`.
pub open spec fn rewrites(sig: Sig, t: Term, m: Term) -> bool {
    fwf(sig, t) ==> fwf(sig, m) && equiv_pol(sig, view(sig, t), view(sig, m), true)
}

pub proof fn lemma_rewrite(sig: Sig, t: Term, m: Term, r: Term, pol: bool)
    requires
        rewrites(sig, t, m),
        nnf_rel(sig, m, r, pol),
    ensures
        nnf_rel(sig, t, r, pol),
{
    if fwf(sig, t) {
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))] wf_interp(sig, I) implies (
        holds(sig.dt, I, view(sig, r)) == (holds(sig.dt, I, view(sig, t)) == pol)) by {
            assert(holds(sig.dt, I, view(sig, m)) == (holds(sig.dt, I, view(sig, t)) == true));
        }
    }
}

/// An atom: `t` itself, or `(not t)`.
pub proof fn lemma_nnf_atom(sig: Sig, t: Term, r: Term, pol: bool)
    requires
        (pol && r == t) || (!pol && repr_of(r) == ATerm::Not(t)),
    ensures
        nnf_rel(sig, t, r, pol),
{
    if !pol {
        lemma_view_not(sig, r, t);
    }
}

pub proof fn lemma_nnf_annot(sig: Sig, t: Term, a: Term)
    requires
        repr_of(t) matches ATerm::Annotated(x, _) && x == a,
    ensures
        rewrites(sig, t, a),
{
    lemma_view_annot(sig, t, a);
}

pub proof fn lemma_nnf_not(sig: Sig, t: Term, a: Term, r: Term, pol: bool)
    requires
        repr_of(t) == ATerm::Not(a),
        nnf_rel(sig, a, r, !pol),
    ensures
        nnf_rel(sig, t, r, pol),
{
    lemma_view_not(sig, t, a);
    if fwf(sig, t) {
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))] wf_interp(sig, I) implies (
        holds(sig.dt, I, view(sig, r)) == (holds(sig.dt, I, view(sig, t)) == pol)) by {
            assert(holds(sig.dt, I, view(sig, r)) == (holds(sig.dt, I, view(sig, a)) == !pol));
        }
    }
}

/// A Boolean constant with polarity `false`.
pub proof fn lemma_nnf_const(sig: Sig, t: Term, b: bool, r: Term)
    requires
        repr_of(t) matches ATerm::Constant(c, _) && const_view(c) == ConstView::Bool(b),
        repr_of(r) matches ATerm::Constant(c, _) && const_view(c) == ConstView::Bool(!b),
    ensures
        nnf_rel(sig, t, r, false),
{
    lemma_view_bool_const(sig, t, b);
    lemma_view_bool_const(sig, r, !b);
}

/// `(and)` is `true`; `(or)` is `false`.
pub proof fn lemma_nnf_andor_empty(sig: Sig, t: Term, is_and: bool, c: Term)
    requires
        is_andor(t, Seq::empty(), is_and),
        repr_of(c) matches ATerm::Constant(k, _) && const_view(k) == ConstView::Bool(is_and),
    ensures
        rewrites(sig, t, c),
{
    lemma_view_andor(sig, t, Seq::empty(), is_and);
    lemma_view_bool_const(sig, c, is_and);
    assert(view_all(sig, Seq::<Term>::empty()) =~= Seq::<STerm>::empty());
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, c))] wf_interp(sig, I) implies (
    holds(sig.dt, I, view(sig, c)) == (holds(sig.dt, I, view(sig, t)) == true)) by {
        lemma_holds_andor(sig.dt, I, Seq::empty(), is_and);
    }
}

/// `(and ts)` / `(or ts)`: push the polarity into the arguments, and swap `and`/`or` for
/// polarity `false`.
pub proof fn lemma_nnf_andor(
    sig: Sig,
    t: Term,
    ts: Seq<Term>,
    nts: Seq<Term>,
    r: Term,
    pol: bool,
    is_and: bool,
)
    requires
        is_andor(t, ts, is_and),
        nts.len() == ts.len(),
        forall|j: int| 0 <= j < ts.len() ==> nnf_rel(sig, #[trigger] ts[j], nts[j], pol),
        is_andor(r, nts, is_and == pol),
    ensures
        nnf_rel(sig, t, r, pol),
{
    lemma_view_andor(sig, t, ts, is_and);
    lemma_view_andor(sig, r, nts, is_and == pol);
    let vts = view_all(sig, ts);
    let vnts = view_all(sig, nts);
    if fwf(sig, t) {
        lemma_wf_andor(sig, vts, is_and);
        lemma_wf_andor(sig, vnts, is_and == pol);
        assert forall|j: int| 0 <= j < ts.len() implies #[trigger] fwf(sig, ts[j]) by {
            assert(wf_formula(sig, vts[j]));
        }
        assert forall|j: int| 0 <= j < nts.len() implies #[trigger] fwf(sig, nts[j]) by {
            assert(nnf_rel(sig, ts[j], nts[j], pol));
            assert(fwf(sig, ts[j]));
        }
        assert forall|j: int| 0 <= j < vnts.len() implies #[trigger] wf_formula(sig, vnts[j]) by {
            assert(fwf(sig, nts[j]));
        }
        assert forall|j: int| 0 <= j < nts.len() implies #[trigger] in_fragment(nts[j]) by {
            assert(fwf(sig, nts[j]));
        }
        assert(in_fragment(r));
        assert(wf_formula(sig, view(sig, r)));
        assert(fwf(sig, r));
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))] wf_interp(sig, I) implies (
        holds(sig.dt, I, view(sig, r)) == (holds(sig.dt, I, view(sig, t)) == pol)) by {
            lemma_holds_andor(sig.dt, I, vts, is_and);
            lemma_holds_andor(sig.dt, I, vnts, is_and == pol);
            assert forall|j: int| 0 <= j < ts.len() implies #[trigger] holds(sig.dt, I, vnts[j]) == (
            holds(sig.dt, I, vts[j]) == pol) by {
                assert(nnf_rel(sig, ts[j], nts[j], pol));
                assert(fwf(sig, ts[j]));
            }
            if is_and && pol || !is_and && !pol {
                // and/and with pol, or or/and with !pol.
                if is_and {
                    if holds(sig.dt, I, view(sig, t)) {
                        assert forall|j: int| 0 <= j < vnts.len() implies #[trigger] holds(sig.dt, I, vnts[j]) by {
                            assert(holds(sig.dt, I, vts[j]));
                        }
                    } else {
                        let j = choose|j: int| 0 <= j < vts.len() && !#[trigger] holds(sig.dt, I, vts[j]);
                        assert(!holds(sig.dt, I, vnts[j]));
                    }
                } else {
                    if holds(sig.dt, I, view(sig, t)) {
                        let j = choose|j: int| 0 <= j < vts.len() && #[trigger] holds(sig.dt, I, vts[j]);
                        assert(!holds(sig.dt, I, vnts[j]));
                    } else {
                        assert forall|j: int| 0 <= j < vnts.len() implies #[trigger] holds(sig.dt, I, vnts[j]) by {
                            assert(!holds(sig.dt, I, vts[j]));
                        }
                    }
                }
            } else {
                if is_and {
                    // and -> or, pol false
                    if holds(sig.dt, I, view(sig, t)) {
                        if exists|j: int| 0 <= j < vnts.len() && #[trigger] holds(sig.dt, I, vnts[j]) {
                            let j = choose|j: int| 0 <= j < vnts.len() && #[trigger] holds(sig.dt, I, vnts[j]);
                            assert(holds(sig.dt, I, vts[j]));
                        }
                    } else {
                        let j = choose|j: int| 0 <= j < vts.len() && !#[trigger] holds(sig.dt, I, vts[j]);
                        assert(holds(sig.dt, I, vnts[j]));
                    }
                } else {
                    // or -> or, pol true
                    if holds(sig.dt, I, view(sig, t)) {
                        let j = choose|j: int| 0 <= j < vts.len() && #[trigger] holds(sig.dt, I, vts[j]);
                        assert(holds(sig.dt, I, vnts[j]));
                    } else {
                        if exists|j: int| 0 <= j < vnts.len() && #[trigger] holds(sig.dt, I, vnts[j]) {
                            let j = choose|j: int| 0 <= j < vnts.len() && #[trigger] holds(sig.dt, I, vnts[j]);
                            assert(holds(sig.dt, I, vts[j]));
                        }
                    }
                }
            }
        }
    }
}

/// `(=> h1 ... hn c)` is `(or (not h1) ... (not hn) c)`.
pub proof fn lemma_nnf_implies(
    sig: Sig,
    t: Term,
    hs: Seq<Term>,
    c: Term,
    nts: Seq<Term>,
    r: Term,
    pol: bool,
)
    requires
        repr_of(t) matches ATerm::Implies(v, x) && v@ == hs && x == c,
        nts.len() == hs.len() + 1,
        forall|j: int| 0 <= j < hs.len() ==> nnf_rel(sig, #[trigger] hs[j], nts[j], !pol),
        nnf_rel(sig, c, nts[hs.len() as int], pol),
        is_andor(r, nts, !pol),
    ensures
        nnf_rel(sig, t, r, pol),
{
    lemma_view_implies(sig, t, hs, c);
    lemma_view_andor(sig, r, nts, !pol);
    let vhs = view_all(sig, hs);
    let vc = view(sig, c);
    let vnts = view_all(sig, nts);
    let n = hs.len() as int;
    if fwf(sig, t) {
        lemma_sort_seq_index(sig, Map::empty(), vhs, vhs.len() as int);
        assert forall|j: int| 0 <= j < hs.len() implies #[trigger] fwf(sig, hs[j]) by {
            assert(sort_seq(sig, Map::empty(), vhs, vhs.len() as int)[j] == Some(SSort::Bool));
        }
        assert(fwf(sig, c));
        assert forall|j: int| 0 <= j < nts.len() implies #[trigger] fwf(sig, nts[j]) by {
            if j < n {
                assert(nnf_rel(sig, hs[j], nts[j], !pol));
                assert(fwf(sig, hs[j]));
            }
        }
        lemma_wf_andor(sig, vnts, !pol);
        assert forall|j: int| 0 <= j < vnts.len() implies #[trigger] wf_formula(sig, vnts[j]) by {
            assert(fwf(sig, nts[j]));
        }
        assert forall|j: int| 0 <= j < nts.len() implies #[trigger] in_fragment(nts[j]) by {
            assert(fwf(sig, nts[j]));
        }
        assert(fwf(sig, r));
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))] wf_interp(sig, I) implies (
        holds(sig.dt, I, view(sig, r)) == (holds(sig.dt, I, view(sig, t)) == pol)) by {
            lemma_holds_andor(sig.dt, I, vnts, !pol);
            lemma_eval_seq_index(sig.dt, I, Map::empty(), vhs, vhs.len() as int);
            let vs = eval_seq(sig.dt, I, Map::empty(), vhs, vhs.len() as int);
            assert(holds(sig.dt, I, view(sig, t)) == (!all_true(vs) || holds(sig.dt, I, vc)));
            assert forall|j: int| 0 <= j < n implies #[trigger] holds(sig.dt, I, vnts[j]) == (
            as_bool(vs[j]) == !pol) by {
                assert(nnf_rel(sig, hs[j], nts[j], !pol));
                assert(fwf(sig, hs[j]));
                assert(holds(sig.dt, I, view(sig, nts[j])) == (holds(sig.dt, I, view(sig, hs[j]))
                    == !pol));
            }
            assert(holds(sig.dt, I, vnts[n]) == (holds(sig.dt, I, vc) == pol));
            if pol {
                // or of the negated hypotheses and the conclusion
                if holds(sig.dt, I, view(sig, t)) {
                    if holds(sig.dt, I, vc) {
                        assert(holds(sig.dt, I, vnts[n]));
                    } else {
                        let j = choose|j: int| 0 <= j < vs.len() && !as_bool(#[trigger] vs[j]);
                        assert(holds(sig.dt, I, vnts[j]));
                    }
                } else {
                    assert forall|j: int| 0 <= j < vnts.len() implies !#[trigger] holds(sig.dt, I, vnts[j]) by {
                        if j < n {
                            assert(as_bool(vs[j]));
                        }
                    }
                }
            } else {
                if holds(sig.dt, I, view(sig, t)) {
                    if holds(sig.dt, I, vc) {
                        assert(!holds(sig.dt, I, vnts[n]));
                    } else {
                        let j = choose|j: int| 0 <= j < vs.len() && !as_bool(#[trigger] vs[j]);
                        assert(!holds(sig.dt, I, vnts[j]));
                    }
                } else {
                    assert forall|j: int| 0 <= j < vnts.len() implies #[trigger] holds(sig.dt, I, vnts[j]) by {
                        if j < n {
                            assert(as_bool(vs[j]));
                        }
                    }
                }
            }
        }
    }
}

/// A Boolean `(= a b)` is `(and (or (not a) b) (or (not b) a))`.
pub proof fn lemma_nnf_bool_eq(
    sig: Sig,
    t: Term,
    a: Term,
    b: Term,
    na: Term,
    nb: Term,
    o1: Term,
    o2: Term,
    e: Term,
)
    requires
        repr_of(t) == ATerm::Eq(a, b),
        repr_of(na) == ATerm::Not(a),
        repr_of(nb) == ATerm::Not(b),
        is_andor(o1, seq![na, b], false),
        is_andor(o2, seq![nb, a], false),
        is_andor(e, seq![o1, o2], true),
        closed_term(sig, a) ==> sort_of(sig, Map::empty(), view(sig, a)) == Some(SSort::Bool),
    ensures
        rewrites(sig, t, e),
{
    lemma_view_eq2(sig, t, a, b);
    if fwf(sig, t) {
        let va = view(sig, a);
        let vb = view(sig, b);
        lemma_view_not(sig, na, a);
        lemma_view_not(sig, nb, b);
        lemma_view_andor(sig, o1, seq![na, b], false);
        lemma_view_andor(sig, o2, seq![nb, a], false);
        lemma_view_andor(sig, e, seq![o1, o2], true);
        let v1 = seq![STerm::Not(Box::new(va)), vb];
        let v2 = seq![STerm::Not(Box::new(vb)), va];
        assert(view_all(sig, seq![na, b]) =~= v1);
        assert(view_all(sig, seq![nb, a]) =~= v2);
        let v3 = seq![STerm::Or(v1), STerm::Or(v2)];
        assert(view_all(sig, seq![o1, o2]) =~= v3);
        assert(wf_formula(sig, va));
        assert(wf_formula(sig, vb));
        lemma_wf_andor(sig, v1, false);
        lemma_wf_andor(sig, v2, false);
        lemma_wf_andor(sig, v3, true);
        assert(wf_formula(sig, v1[0]));
        assert(wf_formula(sig, v2[0]));
        assert(wf_formula(sig, v3[0]));
        assert(wf_formula(sig, v3[1]));
        assert(in_fragment(o1));
        assert(in_fragment(o2));
        assert(fwf(sig, e));
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, e))] wf_interp(sig, I) implies (
        holds(sig.dt, I, view(sig, e)) == (holds(sig.dt, I, view(sig, t)) == true)) by {
            lemma_formula_is_bool(sig, I, va);
            lemma_formula_is_bool(sig, I, vb);
            lemma_holds_andor(sig.dt, I, v1, false);
            lemma_holds_andor(sig.dt, I, v2, false);
            lemma_holds_andor(sig.dt, I, v3, true);
            let ha = holds(sig.dt, I, va);
            let hb = holds(sig.dt, I, vb);
            assert(holds(sig.dt, I, v1[0]) == !ha);
            assert(holds(sig.dt, I, v2[0]) == !hb);
            assert(holds(sig.dt, I, v3[0]) == (!ha || hb)) by {
                if !ha || hb {
                    if !ha {
                        assert(holds(sig.dt, I, v1[0]));
                    } else {
                        assert(holds(sig.dt, I, v1[1]));
                    }
                }
            }
            assert(holds(sig.dt, I, v3[1]) == (!hb || ha)) by {
                if !hb || ha {
                    if !hb {
                        assert(holds(sig.dt, I, v2[0]));
                    } else {
                        assert(holds(sig.dt, I, v2[1]));
                    }
                }
            }
            assert(holds(sig.dt, I, view(sig, e)) == (holds(sig.dt, I, v3[0]) && holds(sig.dt, I, v3[1])));
            assert(holds(sig.dt, I, view(sig, t)) == (ha == hb));
        }
    }
}

/// A Boolean `(ite c a b)` is `(or (and c a) (and (not c) b))`.
pub proof fn lemma_nnf_ite(
    sig: Sig,
    t: Term,
    c: Term,
    a: Term,
    b: Term,
    nc: Term,
    ca: Term,
    ncb: Term,
    e: Term,
)
    requires
        repr_of(t) == ATerm::Ite(c, a, b),
        repr_of(nc) == ATerm::Not(c),
        is_andor(ca, seq![c, a], true),
        is_andor(ncb, seq![nc, b], true),
        is_andor(e, seq![ca, ncb], false),
    ensures
        rewrites(sig, t, e),
{
    lemma_view_ite(sig, t, c, a, b);
    if fwf(sig, t) {
        let vc = view(sig, c);
        let va = view(sig, a);
        let vb = view(sig, b);
        lemma_view_not(sig, nc, c);
        lemma_view_andor(sig, ca, seq![c, a], true);
        lemma_view_andor(sig, ncb, seq![nc, b], true);
        lemma_view_andor(sig, e, seq![ca, ncb], false);
        let v1 = seq![vc, va];
        let v2 = seq![STerm::Not(Box::new(vc)), vb];
        assert(view_all(sig, seq![c, a]) =~= v1);
        assert(view_all(sig, seq![nc, b]) =~= v2);
        let v3 = seq![STerm::And(v1), STerm::And(v2)];
        assert(view_all(sig, seq![ca, ncb]) =~= v3);
        lemma_wf_andor(sig, v1, true);
        lemma_wf_andor(sig, v2, true);
        lemma_wf_andor(sig, v3, false);
        assert(wf_formula(sig, v2[0]));
        assert(wf_formula(sig, v3[0]));
        assert(wf_formula(sig, v3[1]));
        assert(in_fragment(ca));
        assert(in_fragment(ncb));
        assert(fwf(sig, e));
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, e))] wf_interp(sig, I) implies (
        holds(sig.dt, I, view(sig, e)) == (holds(sig.dt, I, view(sig, t)) == true)) by {
            lemma_holds_andor(sig.dt, I, v1, true);
            lemma_holds_andor(sig.dt, I, v2, true);
            lemma_holds_andor(sig.dt, I, v3, false);
            let hc = holds(sig.dt, I, vc);
            let ha = holds(sig.dt, I, va);
            let hb = holds(sig.dt, I, vb);
            assert(holds(sig.dt, I, v3[0]) == (hc && ha)) by {
                if hc && ha {
                    assert forall|i: int| 0 <= i < v1.len() implies #[trigger] holds(sig.dt, I, v1[i]) by {}
                } else if !hc {
                    assert(!holds(sig.dt, I, v1[0]));
                } else {
                    assert(!holds(sig.dt, I, v1[1]));
                }
            }
            assert(holds(sig.dt, I, v3[1]) == (!hc && hb)) by {
                assert(holds(sig.dt, I, v2[0]) == !hc);
                if !hc && hb {
                    assert forall|i: int| 0 <= i < v2.len() implies #[trigger] holds(sig.dt, I, v2[i]) by {}
                } else if hc {
                    assert(!holds(sig.dt, I, v2[0]));
                } else {
                    assert(!holds(sig.dt, I, v2[1]));
                }
            }
            assert(holds(sig.dt, I, view(sig, e)) == (holds(sig.dt, I, v3[0]) || holds(sig.dt, I, v3[1]))) by {
                if holds(sig.dt, I, v3[0]) || holds(sig.dt, I, v3[1]) {
                    if holds(sig.dt, I, v3[0]) {
                        assert(holds(sig.dt, I, v3[0]));
                    } else {
                        assert(holds(sig.dt, I, v3[1]));
                    }
                }
            }
            assert(holds(sig.dt, I, view(sig, t)) == (if hc { ha } else { hb }));
        }
    }
}

/// `(distinct a b)` is `(not (= a b))`.
pub proof fn lemma_nnf_distinct2(sig: Sig, t: Term, ts: Seq<Term>, eq: Term, ne: Term)
    requires
        repr_of(t) matches ATerm::Distinct(v) && v@ == ts,
        ts.len() == 2,
        repr_of(eq) == ATerm::Eq(ts[0], ts[1]),
        repr_of(ne) == ATerm::Not(eq),
    ensures
        rewrites(sig, t, ne),
{
    assert(children(repr_of(t)) == ts);
    lemma_view_args(sig, t, ts);
    lemma_view_eq2(sig, eq, ts[0], ts[1]);
    lemma_view_not(sig, ne, eq);
    if fwf(sig, t) {
        let vts = view_all(sig, ts);
        lemma_sort_seq_index(sig, Map::empty(), vts, 2);
        let os = sort_seq(sig, Map::empty(), vts, 2);
        assert(same_sort(os));
        assert(os[1] == os[0]);
        assert(vts[0] == view(sig, ts[0]) && vts[1] == view(sig, ts[1]));
        assert(sort_of(sig, Map::empty(), view(sig, ts[0])) is Some);
        assert(sort_of(sig, Map::empty(), view(sig, ts[0])) == sort_of(sig, Map::empty(), view(sig, ts[1])));
        assert(in_fragment(ts[0]) && in_fragment(ts[1]));
        assert(in_fragment(eq));
        assert(wf_formula(sig, view(sig, eq)));
        assert(fwf(sig, ne));
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, ne))] wf_interp(sig, I) implies (
        holds(sig.dt, I, view(sig, ne)) == (holds(sig.dt, I, view(sig, t)) == true)) by {
            lemma_eval_seq_index(sig.dt, I, Map::empty(), vts, 2);
            let vs = eval_seq(sig.dt, I, Map::empty(), vts, 2);
            assert(view(sig, t) == STerm::Distinct(vts));
            assert(holds(sig.dt, I, view(sig, t)) == pairwise_distinct(vs));
            assert(vs[0] == eval(sig.dt, I, Map::empty(), view(sig, ts[0])));
            assert(vs[1] == eval(sig.dt, I, Map::empty(), view(sig, ts[1])));
            assert(eval(sig.dt, I, Map::empty(), view(sig, eq)) == Value::Bool(vs[0] == vs[1]));
            assert(holds(sig.dt, I, view(sig, ne)) == !as_bool(eval(sig.dt, I, Map::empty(), view(sig, eq))));
            assert(holds(sig.dt, I, view(sig, ne)) == !(vs[0] == vs[1]));
            if vs[0] != vs[1] {
                assert forall|i: int, j: int| 0 <= i < j < vs.len() implies #[trigger] vs[i] != #[trigger] vs[j] by {}
            } else {
                assert(!pairwise_distinct(vs) || vs[0] != vs[1]);
            }
        }
    }
}

/// `(distinct a)` is `true`.
pub proof fn lemma_nnf_distinct1(sig: Sig, t: Term, ts: Seq<Term>, c: Term)
    requires
        repr_of(t) matches ATerm::Distinct(v) && v@ == ts,
        ts.len() == 1,
        repr_of(c) matches ATerm::Constant(k, _) && const_view(k) == ConstView::Bool(true),
    ensures
        rewrites(sig, t, c),
{
    assert(children(repr_of(t)) == ts);
    lemma_view_args(sig, t, ts);
    lemma_view_bool_const(sig, c, true);
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, c))] wf_interp(sig, I) implies (
    holds(sig.dt, I, view(sig, c)) == (holds(sig.dt, I, view(sig, t)) == true)) by {
        let vs = eval_seq(sig.dt, I, Map::empty(), view_all(sig, ts), 1);
        lemma_eval_seq_index(sig.dt, I, Map::empty(), view_all(sig, ts), 1);
        assert(pairwise_distinct(vs));
    }
}

/// Three or more Boolean values cannot be pairwise distinct, so `(distinct a b c ...)` over
/// `Bool` is `false`.
pub proof fn lemma_nnf_distinct_many(sig: Sig, t: Term, ts: Seq<Term>, c: Term)
    requires
        repr_of(t) matches ATerm::Distinct(v) && v@ == ts,
        ts.len() >= 3,
        closed_term(sig, ts[0]) ==> sort_of(sig, Map::empty(), view(sig, ts[0])) == Some(SSort::Bool),
        repr_of(c) matches ATerm::Constant(k, _) && const_view(k) == ConstView::Bool(false),
    ensures
        rewrites(sig, t, c),
{
    assert(children(repr_of(t)) == ts);
    lemma_view_args(sig, t, ts);
    lemma_view_bool_const(sig, c, false);
    if fwf(sig, t) {
        let vts = view_all(sig, ts);
        let n = ts.len() as int;
        lemma_sort_seq_index(sig, Map::empty(), vts, n);
        let os = sort_seq(sig, Map::empty(), vts, n);
        assert(same_sort(os));
        assert(in_fragment(ts[0]));
        assert(os[0] == Some(SSort::Bool));
        assert(os[1] == Some(SSort::Bool));
        assert(os[2] == Some(SSort::Bool));
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, c))] wf_interp(sig, I) implies (
        holds(sig.dt, I, view(sig, c)) == (holds(sig.dt, I, view(sig, t)) == true)) by {
            lemma_eval_seq_index(sig.dt, I, Map::empty(), vts, n);
            let vs = eval_seq(sig.dt, I, Map::empty(), vts, n);
            lemma_formula_is_bool(sig, I, vts[0]);
            lemma_formula_is_bool(sig, I, vts[1]);
            lemma_formula_is_bool(sig, I, vts[2]);
            assert(vs[0] is Bool && vs[1] is Bool && vs[2] is Bool);
            if vs[0] == vs[1] {
                assert(!pairwise_distinct(vs) || vs[0] != vs[1]);
            } else if vs[0] == vs[2] {
                assert(!pairwise_distinct(vs) || vs[0] != vs[2]);
            } else {
                assert(vs[1] == vs[2]);
                assert(!pairwise_distinct(vs) || vs[1] != vs[2]);
            }
        }
    }
}

/// The loop invariant of the `xor` fold: `acc` is the left fold of the first `k` arguments.
pub open spec fn xor_acc(sig: Sig, t: Term, ts: Seq<Term>, acc: Term, k: int) -> bool {
    fwf(sig, t) ==> {
        &&& fwf(sig, acc)
        &&& forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, acc))]
            wf_interp(sig, I) ==> holds(sig.dt, I, view(sig, acc)) == xor_n(
                eval_seq(sig.dt, I, Map::empty(), view_all(sig, ts), ts.len() as int),
                k,
            )
    }
}

/// Facts about the arguments of a well-sorted `(xor ts)`.
pub proof fn lemma_xor_args(sig: Sig, t: Term, ts: Seq<Term>)
    requires
        repr_of(t) matches ATerm::Xor(v) && v@ == ts,
    ensures
        view(sig, t) == STerm::Xor(view_all(sig, ts)),
        fwf(sig, t) ==> forall|i: int| 0 <= i < ts.len() ==> #[trigger] fwf(sig, ts[i]),
{
    assert(children(repr_of(t)) == ts);
    lemma_view_args(sig, t, ts);
    if fwf(sig, t) {
        let vts = view_all(sig, ts);
        lemma_sort_seq_index(sig, Map::empty(), vts, vts.len() as int);
        assert forall|i: int| 0 <= i < ts.len() implies #[trigger] fwf(sig, ts[i]) by {
            assert(sort_seq(sig, Map::empty(), vts, vts.len() as int)[i] == Some(SSort::Bool));
        }
    }
}

pub proof fn lemma_xor_base(sig: Sig, t: Term, ts: Seq<Term>)
    requires
        repr_of(t) matches ATerm::Xor(v) && v@ == ts,
        ts.len() >= 1,
    ensures
        xor_acc(sig, t, ts, ts[0], 1),
{
    lemma_xor_args(sig, t, ts);
    if fwf(sig, t) {
        let vts = view_all(sig, ts);
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, ts[0]))] wf_interp(sig, I) implies holds(
            sig.dt,
            I,
            view(sig, ts[0]),
        ) == xor_n(eval_seq(sig.dt, I, Map::empty(), vts, ts.len() as int), 1) by {
            lemma_eval_seq_index(sig.dt, I, Map::empty(), vts, ts.len() as int);
            let vs = eval_seq(sig.dt, I, Map::empty(), vts, ts.len() as int);
            assert(xor_n(vs, 1) == (xor_n(vs, 0) != as_bool(vs[0])));
        }
    }
}

pub proof fn lemma_xor_step(sig: Sig, t: Term, ts: Seq<Term>, acc: Term, na: Term, acc2: Term, k: int)
    requires
        repr_of(t) matches ATerm::Xor(v) && v@ == ts,
        1 <= k < ts.len(),
        xor_acc(sig, t, ts, acc, k),
        repr_of(na) == ATerm::Not(acc),
        repr_of(acc2) == ATerm::Eq(na, ts[k]),
    ensures
        xor_acc(sig, t, ts, acc2, k + 1),
{
    lemma_xor_args(sig, t, ts);
    lemma_view_not(sig, na, acc);
    lemma_view_eq2(sig, acc2, na, ts[k]);
    if fwf(sig, t) {
        let vts = view_all(sig, ts);
        assert(fwf(sig, ts[k]));
        assert(fwf(sig, acc));
        assert(in_fragment(na));
        assert(wf_formula(sig, view(sig, na)));
        assert(in_fragment(acc2));
        assert(wf_formula(sig, view(sig, acc2)));
        assert(fwf(sig, acc2));
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, acc2))] wf_interp(sig, I) implies holds(
            sig.dt,
            I,
            view(sig, acc2),
        ) == xor_n(eval_seq(sig.dt, I, Map::empty(), vts, ts.len() as int), k + 1) by {
            lemma_eval_seq_index(sig.dt, I, Map::empty(), vts, ts.len() as int);
            let vs = eval_seq(sig.dt, I, Map::empty(), vts, ts.len() as int);
            lemma_formula_is_bool(sig, I, view(sig, ts[k]));
            assert(holds(sig.dt, I, view(sig, acc)) == xor_n(vs, k));
            assert(eval(sig.dt, I, Map::empty(), view(sig, na)) == Value::Bool(!holds(sig.dt, I, view(sig, acc))));
            assert(eval(sig.dt, I, Map::empty(), view(sig, acc2)) == Value::Bool(eval(sig.dt, I, Map::empty(), view(sig, na)) == eval(sig.dt, I, Map::empty(), view(sig, ts[k]))));
            assert(holds(sig.dt, I, view(sig, acc2)) == (Value::Bool(!holds(sig.dt, I, view(sig, acc))) == eval(sig.dt, I, Map::empty(), view(sig, ts[k]))));
            assert(vs[k] == eval(sig.dt, I, Map::empty(), view(sig, ts[k])));
            assert(xor_n(vs, k + 1) == (xor_n(vs, k) != as_bool(vs[k])));
        }
    }
}

pub proof fn lemma_xor_done(sig: Sig, t: Term, ts: Seq<Term>, acc: Term)
    requires
        repr_of(t) matches ATerm::Xor(v) && v@ == ts,
        xor_acc(sig, t, ts, acc, ts.len() as int),
    ensures
        rewrites(sig, t, acc),
{
    lemma_xor_args(sig, t, ts);
    if fwf(sig, t) {
        let vts = view_all(sig, ts);
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, acc))] wf_interp(sig, I) implies (
        holds(sig.dt, I, view(sig, acc)) == (holds(sig.dt, I, view(sig, t)) == true)) by {
            lemma_eval_seq_index(sig.dt, I, Map::empty(), vts, ts.len() as int);
            let vs = eval_seq(sig.dt, I, Map::empty(), vts, ts.len() as int);
            assert(holds(sig.dt, I, view(sig, t)) == xor_n(vs, vs.len() as int));
        }
    }
}

/// `op` is a comparison.
pub open spec fn is_cmp_op(op: ArithOp) -> bool {
    op == ArithOp::Le || op == ArithOp::Lt || op == ArithOp::Ge || op == ArithOp::Gt
}

pub proof fn lemma_qid_cmp(f: QualifiedIdentifier)
    requires
        qid_is_cmp(f),
    ensures
        qid_arith(f) matches Some(op) && is_cmp_op(op),
{
    let n = str_chars(f.0.symbol);
    assert(seq!['<', '='].len() == 2);
    if n == seq!['<', '='] {
        assert(n != seq!['+'] && n != seq!['-'] && n != seq!['*']);
        assert(n[0] != seq!['d', 'i', 'v'][0]);
        assert(n[0] != seq!['m', 'o', 'd'][0]);
        assert(n[0] != seq!['a', 'b', 's'][0]);
    } else if n == seq!['<'] {
        assert(n[0] != seq!['+'][0] && n[0] != seq!['-'][0] && n[0] != seq!['*'][0]);
        assert(n.len() != seq!['d', 'i', 'v'].len());
        assert(n != seq!['<', '=']);
    } else if n == seq!['>', '='] {
        assert(n != seq!['+'] && n != seq!['-'] && n != seq!['*']);
        assert(n[0] != seq!['d', 'i', 'v'][0]);
        assert(n[0] != seq!['m', 'o', 'd'][0]);
        assert(n[0] != seq!['a', 'b', 's'][0]);
        assert(n[0] != seq!['<', '='][0]);
        assert(n != seq!['<']);
    } else {
        assert(n[0] != seq!['+'][0] && n[0] != seq!['-'][0] && n[0] != seq!['*'][0]);
        assert(n.len() != seq!['d', 'i', 'v'].len());
        assert(n != seq!['<', '=']);
        assert(n[0] != seq!['<'][0]);
        assert(n != seq!['>', '=']);
    }
}

/// The `k`-th binary comparison of a chain.
pub open spec fn cmp_link(f: QualifiedIdentifier, args: Seq<Term>, c: Term, k: int) -> bool {
    repr_of(c) matches ATerm::App(g, v, _) && g == f && v@ == seq![args[k], args[k + 1]]
}

pub proof fn lemma_cmp_link_view(sig: Sig, f: QualifiedIdentifier, op: ArithOp, args: Seq<Term>, c: Term, k: int)
    requires
        cmp_link(f, args, c, k),
        qid_arith(f) == Some(op),
        0 <= k < args.len() - 1,
    ensures
        view(sig, c) == STerm::Arith(op, seq![view(sig, args[k]), view(sig, args[k + 1])]),
        in_fragment(c) == (in_fragment(args[k]) && in_fragment(args[k + 1])),
{
    let pair = seq![args[k], args[k + 1]];
    assert(children(repr_of(c)) == pair);
    lemma_view_args(sig, c, pair);
    assert(view_all(sig, pair) =~= seq![view(sig, args[k]), view(sig, args[k + 1])]);
    if in_fragment(args[k]) && in_fragment(args[k + 1]) {
        assert forall|i: int| 0 <= i < pair.len() implies #[trigger] in_fragment(pair[i]) by {}
    }
    if in_fragment(c) {
        assert(in_fragment(pair[0]));
        assert(in_fragment(pair[1]));
    }
}

pub proof fn lemma_cmp_pair_wf(sig: Sig, op: ArithOp, x: STerm, y: STerm)
    requires
        is_cmp_op(op),
        sort_of(sig, Map::empty(), x) == Some(SSort::Int),
        sort_of(sig, Map::empty(), y) == Some(SSort::Int),
    ensures
        wf_formula(sig, STerm::Arith(op, seq![x, y])),
{
    let pair = seq![x, y];
    lemma_sort_seq_index(sig, Map::empty(), pair, 2);
    assert(all_sort(sort_seq(sig, Map::empty(), pair, 2), SSort::Int));
}

pub proof fn lemma_cmp_pair_holds(dt: sundance_spec::syntax::DtSig, I: Interp, op: ArithOp, x: STerm, y: STerm)
    requires
        is_cmp_op(op),
    ensures
        holds(dt, I, STerm::Arith(op, seq![x, y])) == cmp(
            op,
            as_int(eval(dt, I, Map::empty(), x)),
            as_int(eval(dt, I, Map::empty(), y)),
        ),
{
    let pair = seq![x, y];
    lemma_eval_seq_index(dt, I, Map::empty(), pair, 2);
    let ps = eval_seq(dt, I, Map::empty(), pair, 2);
    if cmp(op, as_int(ps[0]), as_int(ps[1])) {
        assert forall|i: int| 0 <= i < ps.len() - 1 implies cmp(
            op,
            as_int(#[trigger] ps[i]),
            as_int(ps[i + 1]),
        ) by {}
    }
}

/// A chained comparison `(<= a b c)` is `(and (<= a b) (<= b c))`.
pub proof fn lemma_nnf_cmp_chain(sig: Sig, t: Term, f: QualifiedIdentifier, args: Seq<Term>, conj: Seq<Term>, a: Term)
    requires
        repr_of(t) matches ATerm::App(g, v, _) && g == f && v@ == args,
        qid_is_cmp(f),
        args.len() >= 2,
        conj.len() == args.len() - 1,
        forall|k: int| 0 <= k < conj.len() ==> cmp_link(f, args, #[trigger] conj[k], k),
        is_andor(a, conj, true),
    ensures
        rewrites(sig, t, a),
{
    lemma_qid_cmp(f);
    let op = qid_arith(f)->0;
    assert(children(repr_of(t)) == args);
    lemma_view_args(sig, t, args);
    let vargs = view_all(sig, args);
    assert(view(sig, t) == STerm::Arith(op, vargs));
    lemma_view_andor(sig, a, conj, true);
    let vconj = view_all(sig, conj);
    assert forall|k: int| 0 <= k < conj.len() implies #[trigger] view(sig, conj[k]) == STerm::Arith(
        op,
        seq![vargs[k], vargs[k + 1]],
    ) && in_fragment(conj[k]) == (in_fragment(args[k]) && in_fragment(args[k + 1])) by {
        lemma_cmp_link_view(sig, f, op, args, conj[k], k);
    }
    if fwf(sig, t) {
        cmp_chain_wf(sig, t, op, args, conj, a);
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, a))] wf_interp(sig, I) implies (
        holds(sig.dt, I, view(sig, a)) == (holds(sig.dt, I, view(sig, t)) == true)) by {
            cmp_chain_holds(sig, I, op, vargs, vconj);
        }
    }
}

proof fn cmp_chain_wf(sig: Sig, t: Term, op: ArithOp, args: Seq<Term>, conj: Seq<Term>, a: Term)
    requires
        is_cmp_op(op),
        args.len() >= 2,
        conj.len() == args.len() - 1,
        fwf(sig, t),
        view(sig, t) == STerm::Arith(op, view_all(sig, args)),
        in_fragment(t) == (forall|i: int| 0 <= i < args.len() ==> #[trigger] in_fragment(args[i])),
        forall|k: int| 0 <= k < conj.len() ==> #[trigger] view(sig, conj[k]) == STerm::Arith(
            op,
            seq![view_all(sig, args)[k], view_all(sig, args)[k + 1]],
        ) && in_fragment(conj[k]) == (in_fragment(args[k]) && in_fragment(args[k + 1])),
        view(sig, a) == STerm::And(view_all(sig, conj)),
        in_fragment(a) == (forall|i: int| 0 <= i < conj.len() ==> #[trigger] in_fragment(conj[i])),
    ensures
        fwf(sig, a),
{
    let vargs = view_all(sig, args);
    let vconj = view_all(sig, conj);
    let n = args.len() as int;
    lemma_sort_seq_index(sig, Map::empty(), vargs, n);
    let os = sort_seq(sig, Map::empty(), vargs, n);
    assert(all_sort(os, SSort::Int));
    assert forall|k: int| 0 <= k < conj.len() implies #[trigger] fwf(sig, conj[k]) by {
        assert(os[k] == Some(SSort::Int));
        assert(os[k + 1] == Some(SSort::Int));
        lemma_cmp_pair_wf(sig, op, vargs[k], vargs[k + 1]);
        assert(in_fragment(args[k]) && in_fragment(args[k + 1]));
    }
    lemma_wf_andor(sig, vconj, true);
    assert forall|k: int| 0 <= k < vconj.len() implies #[trigger] wf_formula(sig, vconj[k]) by {
        assert(fwf(sig, conj[k]));
    }
    assert forall|k: int| 0 <= k < conj.len() implies #[trigger] in_fragment(conj[k]) by {
        assert(fwf(sig, conj[k]));
    }
}

proof fn cmp_chain_holds(sig: Sig, I: Interp, op: ArithOp, vargs: Seq<STerm>, vconj: Seq<STerm>)
    requires
        is_cmp_op(op),
        vargs.len() >= 2,
        vconj.len() == vargs.len() - 1,
        forall|k: int| 0 <= k < vconj.len() ==> #[trigger] vconj[k] == STerm::Arith(op, seq![vargs[k], vargs[k + 1]]),
    ensures
        holds(sig.dt, I, STerm::And(vconj)) == holds(sig.dt, I, STerm::Arith(op, vargs)),
{
    lemma_holds_andor(sig.dt, I, vconj, true);
    let n = vargs.len() as int;
    lemma_eval_seq_index(sig.dt, I, Map::empty(), vargs, n);
    let vs = eval_seq(sig.dt, I, Map::empty(), vargs, n);
    assert forall|k: int| 0 <= k < vconj.len() implies #[trigger] holds(sig.dt, I, vconj[k]) == cmp(
        op,
        as_int(vs[k]),
        as_int(vs[k + 1]),
    ) by {
        lemma_cmp_pair_holds(sig.dt, I, op, vargs[k], vargs[k + 1]);
    }
    if holds(sig.dt, I, STerm::Arith(op, vargs)) {
        assert forall|k: int| 0 <= k < vconj.len() implies #[trigger] holds(sig.dt, I, vconj[k]) by {
            assert(cmp(op, as_int(vs[k]), as_int(vs[k + 1])));
        }
    }
    if holds(sig.dt, I, STerm::And(vconj)) {
        assert forall|i: int| 0 <= i < vs.len() - 1 implies cmp(
            op,
            as_int(#[trigger] vs[i]),
            as_int(vs[i + 1]),
        ) by {
            assert(holds(sig.dt, I, vconj[i]));
        }
    }
}

// ---------------------------------------------------------------------------
// The NNF
// ---------------------------------------------------------------------------

/// `t`, or `(not t)` for polarity `false`: `t` is an atom.
fn atom(ctx: &mut Context, t: &Term, pol: bool) -> (r: Term)
    ensures
        (pol && r == *t) || (!pol && repr_of(r) == ATerm::Not(*t)),
        ctx_frame(*old(ctx), *final(ctx)),
{
    if pol {
        term_clone(t)
    } else {
        mk_not(ctx, term_clone(t))
    }
}

/// The negation normal form of `t` (`pol`) or of `(not t)` (`!pol`). Boolean `=`, `distinct`,
/// `xor`, `=>`, `ite` and chained comparisons are expanded; quantifiers are atoms.
#[verifier::exec_allows_no_decreases_clause]
pub fn nnf(ctx: &mut Context, cache: &mut CNFCache, t: &Term, pol: bool) -> (r: Term)
    requires
        old(cache).inv(),
        sig_extends(ctx_sig(*old(ctx)), old(cache).vsig()),
    ensures
        final(cache).inv(),
        final(cache).same_lits(old(cache)),
        ctx_frame(*old(ctx), *final(ctx)),
        nnf_rel(old(cache).vsig(), *t, r, pol),
{
    let ghost sig = cache.vsig();
    if let Some(r) = cache.nnf_lookup(t, pol) {
        return r;
    }
    let r = match term_repr(t) {
        // omit attributes
        ATerm::Annotated(a, _) => {
            let r = nnf(ctx, cache, a, pol);
            proof {
                lemma_nnf_annot(sig, *t, *a);
                lemma_rewrite(sig, *t, *a, r, pol);
            }
            r
        },
        ATerm::Eq(a, b) => {
            // Check if it's comparing two booleans
            let bs = mk_bool_sort(ctx);
            let sa = term_sort(ctx, a, Ghost(sig));
            if !sort_eq(&sa, &bs) {
                // If not, then we regard a = b as an atom
                let r = atom(ctx, t, pol);
                proof {
                    lemma_nnf_atom(sig, *t, r, pol);
                }
                r
            } else {
                // If so, then we convert a = b to a <=> b
                let not_a = mk_not(ctx, term_clone(a));
                let not_b = mk_not(ctx, term_clone(b));
                let ghost (gna, gnb) = (not_a, not_b);
                let a_i_b = mk_or(ctx, vec![not_a, term_clone(b)]);
                let b_i_a = mk_or(ctx, vec![not_b, term_clone(a)]);
                let ghost (go1, go2) = (a_i_b, b_i_a);
                let eqf = mk_and(ctx, vec![a_i_b, b_i_a]);
                proof {
                    lemma_nnf_bool_eq(sig, *t, *a, *b, gna, gnb, go1, go2, eqf);
                }
                let r = nnf(ctx, cache, &eqf, pol);
                proof {
                    lemma_rewrite(sig, *t, eqf, r, pol);
                }
                r
            }
        },
        ATerm::Distinct(ts) => {
            let bs = mk_bool_sort(ctx);
            if ts.len() == 0 {
                let r = atom(ctx, t, pol);
                proof {
                    lemma_nnf_atom(sig, *t, r, pol);
                }
                r
            } else {
                let s = term_sort(ctx, &ts[0], Ghost(sig));
                // Check if ts are booleans
                if !sort_eq(&bs, &s) {
                    // If not, then this term is considered atomic
                    let r = atom(ctx, t, pol);
                    proof {
                        lemma_nnf_atom(sig, *t, r, pol);
                    }
                    r
                } else if ts.len() == 2 {
                    // If there are two terms, then these two must be unequal
                    let eq = mk_eq(ctx, term_clone(&ts[0]), term_clone(&ts[1]));
                    let eqf = mk_not(ctx, eq);
                    proof {
                        lemma_nnf_distinct2(sig, *t, ts@, eq, eqf);
                    }
                    let r = nnf(ctx, cache, &eqf, pol);
                    proof {
                        lemma_rewrite(sig, *t, eqf, r, pol);
                    }
                    r
                } else if ts.len() == 1 {
                    // A single value is pairwise distinct
                    let tr = mk_bool(ctx, true);
                    proof {
                        lemma_nnf_distinct1(sig, *t, ts@, tr);
                    }
                    let r = nnf(ctx, cache, &tr, pol);
                    proof {
                        lemma_rewrite(sig, *t, tr, r, pol);
                    }
                    r
                } else {
                    // more than two distinct booleans are not possible
                    let f = mk_bool(ctx, false);
                    proof {
                        lemma_nnf_distinct_many(sig, *t, ts@, f);
                    }
                    let r = nnf(ctx, cache, &f, pol);
                    proof {
                        lemma_rewrite(sig, *t, f, r, pol);
                    }
                    r
                }
            }
        },
        ATerm::Constant(c, _) => match const_bool(c) {
            Some(b) => {
                if pol {
                    let r = term_clone(t);
                    proof {
                        lemma_nnf_atom(sig, *t, r, pol);
                    }
                    r
                } else {
                    let r = mk_bool(ctx, !b);
                    proof {
                        lemma_nnf_const(sig, *t, b, r);
                    }
                    r
                }
            },
            None => {
                let r = atom(ctx, t, pol);
                proof {
                    lemma_nnf_atom(sig, *t, r, pol);
                }
                r
            },
        },
        ATerm::And(ts) => {
            if ts.len() == 0 {
                let tr = mk_bool(ctx, true);
                proof {
                    assert(ts@ =~= Seq::<Term>::empty());
                    lemma_nnf_andor_empty(sig, *t, true, tr);
                }
                let r = nnf(ctx, cache, &tr, pol);
                proof {
                    lemma_rewrite(sig, *t, tr, r, pol);
                }
                r
            } else {
                let nts = nnf_args(ctx, cache, ts, pol);
                let ghost gnts = nts@;
                // notice that `(not (and a b))` is `(or (not a) (not b))`
                let r = if pol {
                    mk_and(ctx, nts)
                } else {
                    mk_or(ctx, nts)
                };
                proof {
                    lemma_nnf_andor(sig, *t, ts@, gnts, r, pol, true);
                }
                r
            }
        },
        ATerm::Or(ts) => {
            if ts.len() == 0 {
                let f = mk_bool(ctx, false);
                proof {
                    assert(ts@ =~= Seq::<Term>::empty());
                    lemma_nnf_andor_empty(sig, *t, false, f);
                }
                let r = nnf(ctx, cache, &f, pol);
                proof {
                    lemma_rewrite(sig, *t, f, r, pol);
                }
                r
            } else {
                let nts = nnf_args(ctx, cache, ts, pol);
                let ghost gnts = nts@;
                // notice that `(not (or a b))` is `(and (not a) (not b))`
                let r = if pol {
                    mk_or(ctx, nts)
                } else {
                    mk_and(ctx, nts)
                };
                proof {
                    lemma_nnf_andor(sig, *t, ts@, gnts, r, pol, false);
                }
                r
            }
        },
        ATerm::Implies(ts, b) => {
            // notice `(=> a1 a2 ... an b)` is `(or (not a1) ... (not an) b)`
            let mut nts = nnf_args(ctx, cache, ts, !pol);
            let nb = nnf(ctx, cache, b, pol);
            let ghost gnts0 = nts@;
            nts.push(nb);
            let ghost gnts = nts@;
            proof {
                assert(gnts[ts@.len() as int] == nb);
                assert forall|j: int| 0 <= j < ts@.len() implies nnf_rel(sig, #[trigger] ts@[j], gnts[j], !pol) by {
                    assert(gnts[j] == gnts0[j]);
                }
            }
            let r = if pol {
                mk_or(ctx, nts)
            } else {
                mk_and(ctx, nts)
            };
            proof {
                lemma_nnf_implies(sig, *t, ts@, *b, gnts, r, pol);
            }
            r
        },
        ATerm::Not(a) => {
            let r = nnf(ctx, cache, a, !pol);
            proof {
                lemma_nnf_not(sig, *t, *a, r, pol);
            }
            r
        },
        ATerm::Ite(b, x, y) => {
            // notice `(ite b t e)` is `(or (and b t) (and (not b) e))`
            let not_b = mk_not(ctx, term_clone(b));
            let ghost gnb = not_b;
            let bt = mk_and(ctx, vec![term_clone(b), term_clone(x)]);
            let not_b_e = mk_and(ctx, vec![not_b, term_clone(y)]);
            let ghost (gbt, gnbe) = (bt, not_b_e);
            let eqf = mk_or(ctx, vec![bt, not_b_e]);
            proof {
                lemma_nnf_ite(sig, *t, *b, *x, *y, gnb, gbt, gnbe, eqf);
            }
            let r = nnf(ctx, cache, &eqf, pol);
            proof {
                lemma_rewrite(sig, *t, eqf, r, pol);
            }
            r
        },
        ATerm::Xor(ts) => {
            if ts.len() == 0 {
                let r = atom(ctx, t, pol);
                proof {
                    lemma_nnf_atom(sig, *t, r, pol);
                }
                r
            } else {
                // `(xor a b)` is `(= (not a) b)`. Do a left-fold over the terms,
                // so that e.g. `(xor a1 a2 a3)` becomes `(= (not (= (not a1) a2)) a3)`
                let mut acc = term_clone(&ts[0]);
                proof {
                    lemma_xor_base(sig, *t, ts@);
                }
                let mut k: usize = 1;
                while k < ts.len()
                    invariant
                        1 <= k <= ts.len(),
                        repr_of(*t) == ATerm::Xor(*ts),
                        xor_acc(sig, *t, ts@, acc, k as int),
                        ctx_frame(*old(ctx), *ctx),
                    decreases ts.len() - k,
                {
                    let not_acc = mk_not(ctx, acc);
                    let ghost (gacc, gna) = (acc, not_acc);
                    acc = mk_eq(ctx, not_acc, term_clone(&ts[k]));
                    proof {
                        lemma_xor_step(sig, *t, ts@, gacc, gna, acc, k as int);
                    }
                    k = k + 1;
                }
                proof {
                    lemma_xor_done(sig, *t, ts@, acc);
                }
                let r = nnf(ctx, cache, &acc, pol);
                proof {
                    lemma_rewrite(sig, *t, acc, r, pol);
                }
                r
            }
        },
        ATerm::App(f, args, _) => {
            if args.len() > 2 && qid_cmp(f) {
                let bool_sort = mk_bool_sort(ctx);
                let mut conjuncts: Vec<Term> = Vec::new();
                let mut k: usize = 0;
                while k + 1 < args.len()
                    invariant
                        k + 1 <= args.len(),
                        conjuncts@.len() == k,
                        forall|j: int| 0 <= j < k ==> cmp_link(*f, args@, #[trigger] conjuncts@[j], j),
                        ctx_frame(*old(ctx), *ctx),
                    decreases args.len() - k,
                {
                    let c = mk_app(
                        ctx,
                        qid_clone(f),
                        vec![term_clone(&args[k]), term_clone(&args[k + 1])],
                        Some(sort_clone(&bool_sort)),
                    );
                    conjuncts.push(c);
                    k = k + 1;
                }
                let ghost gconj = conjuncts@;
                let a = mk_and(ctx, conjuncts);
                proof {
                    lemma_nnf_cmp_chain(sig, *t, *f, args@, gconj, a);
                }
                let r = nnf(ctx, cache, &a, pol);
                proof {
                    lemma_rewrite(sig, *t, a, r, pol);
                }
                r
            } else {
                let r = atom(ctx, t, pol);
                proof {
                    lemma_nnf_atom(sig, *t, r, pol);
                }
                r
            }
        },
        // all other cases are regarded as atoms
        _ => {
            let r = atom(ctx, t, pol);
            proof {
                lemma_nnf_atom(sig, *t, r, pol);
            }
            r
        },
    };
    // Cache the result (and, for polarity `true`, record that the result is its own NNF)
    cache.nnf_store(t, pol, &r);
    r
}

/// The NNFs of `ts`, with polarity `pol`.
#[verifier::exec_allows_no_decreases_clause]
fn nnf_args(ctx: &mut Context, cache: &mut CNFCache, ts: &Vec<Term>, pol: bool) -> (r: Vec<Term>)
    requires
        old(cache).inv(),
        sig_extends(ctx_sig(*old(ctx)), old(cache).vsig()),
    ensures
        final(cache).inv(),
        final(cache).same_lits(old(cache)),
        ctx_frame(*old(ctx), *final(ctx)),
        r@.len() == ts@.len(),
        forall|j: int| 0 <= j < ts@.len() ==> nnf_rel(old(cache).vsig(), #[trigger] ts@[j], r@[j], pol),
{
    let mut nts: Vec<Term> = Vec::with_capacity(ts.len());
    let mut k: usize = 0;
    while k < ts.len()
        invariant
            k <= ts.len(),
            nts@.len() == k,
            cache.inv(),
            cache.same_lits(old(cache)),
            ctx_frame(*old(ctx), *ctx),
            sig_extends(ctx_sig(*ctx), cache.vsig()),
            forall|j: int| 0 <= j < k ==> nnf_rel(old(cache).vsig(), #[trigger] ts@[j], nts@[j], pol),
        decreases ts.len() - k,
    {
        let x = nnf(ctx, cache, &ts[k], pol);
        nts.push(x);
        k = k + 1;
    }
    nts
}

} // verus!
