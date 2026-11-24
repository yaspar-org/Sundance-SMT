// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified input side constraints: `preprocess::check_for_function_bool`, moved into
//! `verus!`.
//!
//! For every subterm `t` of a formula (outside quantifier bodies), [`side_constraints`] adds:
//! * for `t = (ite b x y)`: the CNF of `(and (=> b (= t x)) (=> (not b) (= t y)))`;
//! * for `t = (abs x)`: the CNF of `(and (=> (>= x 0) (= t x)) (=> (not (>= x 0)) (= t (- x))))`;
//! * for a Boolean `t` without a literal: the Tseitin definitions of `t` (no top-level unit), and
//!   `t`'s literal is registered;
//! * for `t` of a datatype sort: its datatype axioms (`dt_axioms::datatype_axioms`).
//!
//! The first two and the datatype axioms are valid formulas, so all their clauses are proved
//! (`cnf_valid`); the third are Tseitin definitions, proved by `tseitin`. Every clause the
//! traversal appends is proved (`side_post`).
//!
//! The traversal, the order of the clauses and the allocation order are unchanged. The
//! `--ddsmt` branch (quantifiers) is unverified; `--ddsmt` is outside the verified configuration.

use crate::solver_state::SolverState;
use crate::verified::clause_buf::ClauseBuf;
use crate::verified::nnf::nnf;
#[cfg(verus_only)]
use crate::verified::nnf::*;
use crate::verified::solver_state_spec::*;
use crate::verified::tseitin::{cnf_valid, tseitin};
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::yaspar_spec::*;
#[cfg(verus_only)]
use sundance_spec::denote::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
#[cfg(verus_only)]
use sundance_spec::syntax::{ArithOp, Sig, Sort as SSort, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::tseitin::*;
#[cfg(verus_only)]
use sundance_spec::typing::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use yaspar_ir::ast::QualifiedIdentifier;
use yaspar_ir::ast::Sort as YSort;
use yaspar_ir::ast::Term;

verus! {

broadcast use axiom_depth;

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

/// `(=> h c)` with a single hypothesis.
pub proof fn lemma_implies1(sig: Sig, r: Term, h: Term, c: Term)
    requires
        repr_of(r) matches ATerm::Implies(v, x) && v@ == seq![h] && x == c,
    ensures
        view(sig, r) == STerm::Implies(seq![view(sig, h)], Box::new(view(sig, c))),
        in_fragment(r) == (in_fragment(h) && in_fragment(c)),
        wf_formula(sig, view(sig, r)) == (wf_formula(sig, view(sig, h)) && wf_formula(sig, view(sig, c))),
        forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))]
            holds(sig.dt, I, view(sig, r)) == (!holds(sig.dt, I, view(sig, h)) || holds(sig.dt, I, view(sig, c))),
{
    lemma_view_implies(sig, r, seq![h], c);
    assert(view_all(sig, seq![h]) =~= seq![view(sig, h)]);
    let hs = seq![view(sig, h)];
    lemma_sort_seq_index(sig, Map::empty(), hs, 1);
    if in_fragment(h) && in_fragment(c) {
        let ss_ = seq![h];
        assert forall|i: int| 0 <= i < ss_.len() implies #[trigger] in_fragment(ss_[i]) by {}
    }
    if in_fragment(r) {
        assert(in_fragment(seq![h][0]));
    }
    let os = sort_seq(sig, Map::empty(), hs, 1);
    assert(os[0] == sort_of(sig, Map::empty(), view(sig, h)));
    if wf_formula(sig, view(sig, h)) {
        assert(all_sort(os, SSort::Bool));
    }
    if wf_formula(sig, view(sig, r)) {
        assert(all_sort(os, SSort::Bool));
        assert(os[0] == Some(SSort::Bool));
    }
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))]
        holds(sig.dt, I, view(sig, r)) == (!holds(sig.dt, I, view(sig, h)) || holds(sig.dt, I, view(sig, c))) by {
        lemma_eval_seq_index(sig.dt, I, Map::empty(), hs, 1);
        let vs = eval_seq(sig.dt, I, Map::empty(), hs, 1);
        if as_bool(vs[0]) {
            assert(all_true(vs));
        } else {
            assert(!all_true(vs));
        }
    }
}

/// `(and a b)` with two arguments.
pub proof fn lemma_and2(sig: Sig, r: Term, a: Term, b: Term)
    requires
        is_andor(r, seq![a, b], true),
    ensures
        in_fragment(r) == (in_fragment(a) && in_fragment(b)),
        wf_formula(sig, view(sig, r)) == (wf_formula(sig, view(sig, a)) && wf_formula(sig, view(sig, b))),
        forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))]
            holds(sig.dt, I, view(sig, r)) == (holds(sig.dt, I, view(sig, a)) && holds(sig.dt, I, view(sig, b))),
{
    lemma_view_andor(sig, r, seq![a, b], true);
    let vs = seq![view(sig, a), view(sig, b)];
    assert(view_all(sig, seq![a, b]) =~= vs);
    lemma_wf_andor(sig, vs, true);
    if in_fragment(a) && in_fragment(b) {
        let ss_ = seq![a, b];
        assert forall|i: int| 0 <= i < ss_.len() implies #[trigger] in_fragment(ss_[i]) by {}
    }
    if in_fragment(r) {
        assert(in_fragment(seq![a, b][0]));
        assert(in_fragment(seq![a, b][1]));
    }
    if wf_formula(sig, view(sig, a)) && wf_formula(sig, view(sig, b)) {
        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] wf_formula(sig, vs[i]) by {}
    }
    if wf_formula(sig, view(sig, r)) {
        assert(wf_formula(sig, vs[0]));
        assert(wf_formula(sig, vs[1]));
    }
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))]
        holds(sig.dt, I, view(sig, r)) == (holds(sig.dt, I, view(sig, a)) && holds(sig.dt, I, view(sig, b))) by {
        lemma_holds_andor(sig.dt, I, vs, true);
        if holds(sig.dt, I, view(sig, a)) && holds(sig.dt, I, view(sig, b)) {
            assert forall|i: int| 0 <= i < vs.len() implies #[trigger] holds(sig.dt, I, vs[i]) by {}
        }
        if holds(sig.dt, I, view(sig, r)) {
            assert(holds(sig.dt, I, vs[0]));
            assert(holds(sig.dt, I, vs[1]));
        }
    }
}

/// `phi` holds in every well-formed interpretation of `sig`.
pub open spec fn valid_formula(sig: Sig, phi: STerm) -> bool {
    forall|I: Interp| #![trigger holds(sig.dt, I, phi)] wf_interp(sig, I) ==> holds(sig.dt, I, phi)
}

/// The `ite` axiom `(and (=> b (= t x)) (=> (not b) (= t y)))` for `t = (ite b x y)` is a valid
/// formula.
pub proof fn lemma_ite_axiom(
    sig: Sig,
    t: Term,
    b: Term,
    x: Term,
    y: Term,
    eq1: Term,
    imp1: Term,
    eq2: Term,
    nb: Term,
    imp2: Term,
    ax: Term,
)
    requires
        repr_of(t) == ATerm::Ite(b, x, y),
        closed_term(sig, t),
        repr_of(eq1) == ATerm::Eq(t, x),
        repr_of(imp1) matches ATerm::Implies(v, c) && v@ == seq![b] && c == eq1,
        repr_of(eq2) == ATerm::Eq(t, y),
        repr_of(nb) == ATerm::Not(b),
        repr_of(imp2) matches ATerm::Implies(v, c) && v@ == seq![nb] && c == eq2,
        is_andor(ax, seq![imp1, imp2], true),
    ensures
        fwf(sig, ax),
        valid_formula(sig, view(sig, ax)),
{
    lemma_view_ite(sig, t, b, x, y);
    lemma_view_eq2(sig, eq1, t, x);
    lemma_view_eq2(sig, eq2, t, y);
    lemma_view_not(sig, nb, b);
    lemma_implies1(sig, imp1, b, eq1);
    lemma_implies1(sig, imp2, nb, eq2);
    lemma_and2(sig, ax, imp1, imp2);
    let (vt, vb, vx, vy) = (view(sig, t), view(sig, b), view(sig, x), view(sig, y));
    assert(sort_of(sig, Map::empty(), vb) == Some(SSort::Bool));
    assert(sort_of(sig, Map::empty(), vt) == sort_of(sig, Map::empty(), vx));
    assert(fwf(sig, ax));
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, ax))] wf_interp(sig, I) implies holds(
        sig.dt,
        I,
        view(sig, ax),
    ) by {
        let e = Map::<sundance_spec::syntax::Sym, Value>::empty();
        if holds(sig.dt, I, vb) {
            assert(eval(sig.dt, I, e, vt) == eval(sig.dt, I, e, vx));
            assert(holds(sig.dt, I, view(sig, eq1)));
        } else {
            assert(eval(sig.dt, I, e, vt) == eval(sig.dt, I, e, vy));
            assert(holds(sig.dt, I, view(sig, eq2)));
        }
    }
}

proof fn lemma_arith_names()
    ensures
        arith_op(seq!['a', 'b', 's']) == Some(ArithOp::Abs),
        arith_op(seq!['>', '=']) == Some(ArithOp::Ge),
        arith_op(seq!['-']) == Some(ArithOp::Sub),
{
    let abs = seq!['a', 'b', 's'];
    assert(abs != seq!['+'] && abs != seq!['-'] && abs != seq!['*']);
    assert(abs[0] != seq!['d', 'i', 'v'][0]);
    assert(abs[0] != seq!['m', 'o', 'd'][0]);
    let ge = seq!['>', '='];
    assert(ge != seq!['+'] && ge != seq!['-'] && ge != seq!['*']);
    assert(ge.len() != seq!['d', 'i', 'v'].len());
    assert(ge.len() != seq!['m', 'o', 'd'].len());
    assert(ge.len() != seq!['a', 'b', 's'].len());
    assert(ge[0] != seq!['<', '='][0]);
    assert(ge.len() != seq!['<'].len());
    let m = seq!['-'];
    assert(m[0] != seq!['+'][0]);
}

/// The function symbol of an application.
pub open spec fn app_head(a: ATerm) -> QualifiedIdentifier {
    match a {
        ATerm::App(f, _, _) => f,
        _ => arbitrary(),
    }
}

/// The view of an application of the unindexed interpreted symbol `f`.
pub proof fn lemma_view_arith_app(sig: Sig, r: Term, f: QualifiedIdentifier, args: Seq<Term>, op: ArithOp)
    requires
        repr_of(r) matches ATerm::App(g, v, _) && g == f && v@ == args,
        qid_arith(f) == Some(op),
    ensures
        view(sig, r) == STerm::Arith(op, view_all(sig, args)),
        in_fragment(r) == (forall|i: int| 0 <= i < args.len() ==> #[trigger] in_fragment(args[i])),
{
    assert(children(repr_of(r)) == args);
    lemma_view_args(sig, r, args);
}

/// The `abs` axiom `(and (=> (>= x 0) (= t x)) (=> (not (>= x 0)) (= t (- x))))` for
/// `t = (abs x)` is a valid formula.
pub proof fn lemma_abs_axiom(
    sig: Sig,
    t: Term,
    x: Term,
    zero: Term,
    ge0: Term,
    negx: Term,
    eq1: Term,
    imp1: Term,
    eq2: Term,
    nge: Term,
    imp2: Term,
    ax: Term,
)
    requires
        repr_of(t) matches ATerm::App(f, v, _) && v@ == seq![x] && f.0.indices@.len() == 0 && str_chars(
            f.0.symbol,
        ) == seq!['a', 'b', 's'],
        closed_term(sig, t),
        repr_of(zero) matches ATerm::Constant(c, _) && const_view(c) == ConstView::Numeral(0),
        repr_of(ge0) matches ATerm::App(f, v, _) && v@ == seq![x, zero] && f.0.indices@.len() == 0
            && str_chars(f.0.symbol) == seq!['>', '='],
        repr_of(negx) matches ATerm::App(f, v, _) && v@ == seq![x] && f.0.indices@.len() == 0
            && str_chars(f.0.symbol) == seq!['-'],
        repr_of(eq1) == ATerm::Eq(t, x),
        repr_of(imp1) matches ATerm::Implies(v, c) && v@ == seq![ge0] && c == eq1,
        repr_of(eq2) == ATerm::Eq(t, negx),
        repr_of(nge) == ATerm::Not(ge0),
        repr_of(imp2) matches ATerm::Implies(v, c) && v@ == seq![nge] && c == eq2,
        is_andor(ax, seq![imp1, imp2], true),
    ensures
        fwf(sig, ax),
        valid_formula(sig, view(sig, ax)),
{
    lemma_arith_names();
    let e = Map::<sundance_spec::syntax::Sym, Value>::empty();
    let vx = view(sig, x);
    let fa = app_head(repr_of(t));
    let fg = app_head(repr_of(ge0));
    let fm = app_head(repr_of(negx));
    lemma_view_arith_app(sig, t, fa, seq![x], ArithOp::Abs);
    lemma_view_arith_app(sig, ge0, fg, seq![x, zero], ArithOp::Ge);
    lemma_view_arith_app(sig, negx, fm, seq![x], ArithOp::Sub);
    assert(view_all(sig, seq![x]) =~= seq![vx]);
    assert(view_all(sig, seq![x, zero]) =~= seq![vx, STerm::IntLit(0)]);
    let vt = STerm::Arith(ArithOp::Abs, seq![vx]);
    let vg = STerm::Arith(ArithOp::Ge, seq![vx, STerm::IntLit(0)]);
    let vn = STerm::Arith(ArithOp::Sub, seq![vx]);
    assert(view(sig, t) == vt);
    assert(view(sig, ge0) == vg);
    assert(view(sig, negx) == vn);
    // fragment
    assert(in_fragment(seq![x][0]));
    assert(in_fragment(x));
    assert(in_fragment(zero));
    let ss_ = seq![x, zero];
    assert forall|i: int| 0 <= i < ss_.len() implies #[trigger] in_fragment(ss_[i]) by {}
    assert(in_fragment(ge0));
    let ss_ = seq![x];
    assert forall|i: int| 0 <= i < ss_.len() implies #[trigger] in_fragment(ss_[i]) by {}
    assert(in_fragment(negx));
    lemma_view_eq2(sig, eq1, t, x);
    lemma_view_eq2(sig, eq2, t, negx);
    lemma_view_not(sig, nge, ge0);
    lemma_implies1(sig, imp1, ge0, eq1);
    lemma_implies1(sig, imp2, nge, eq2);
    lemma_and2(sig, ax, imp1, imp2);
    // sorts: `x` is an `Int`
    lemma_sort_seq_index(sig, Map::empty(), seq![vx], 1);
    assert(sort_of(sig, Map::empty(), vt) is Some);
    assert(sort_seq(sig, Map::empty(), seq![vx], 1)[0] == Some(SSort::Int));
    assert(sort_of(sig, Map::empty(), vx) == Some(SSort::Int));
    assert(sort_of(sig, Map::empty(), vt) == Some(SSort::Int));
    lemma_sort_seq_index(sig, Map::empty(), seq![vx, STerm::IntLit(0)], 2);
    assert(all_sort(sort_seq(sig, Map::empty(), seq![vx, STerm::IntLit(0)], 2), SSort::Int));
    assert(sort_of(sig, Map::empty(), vg) == Some(SSort::Bool));
    assert(sort_of(sig, Map::empty(), vn) == Some(SSort::Int));
    assert(wf_formula(sig, view(sig, eq1)));
    assert(wf_formula(sig, view(sig, eq2)));
    assert(wf_formula(sig, view(sig, nge)));
    assert(fwf(sig, ax));
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, ax))] wf_interp(sig, I) implies holds(
        sig.dt,
        I,
        view(sig, ax),
    ) by {
        lemma_eval_has_sort(sig, I, e, Map::empty(), vx, SSort::Int);
        let xv = eval(sig.dt, I, e, vx);
        assert(xv is Int);
        let n = as_int(xv);
        lemma_eval_seq_index(sig.dt, I, e, seq![vx], 1);
        assert(eval(sig.dt, I, e, vt) == Value::Int(if n >= 0 { n } else { -n }));
        assert(eval(sig.dt, I, e, vn) == Value::Int(-n));
        assert(eval(sig.dt, I, e, STerm::IntLit(0)) == Value::Int(0));
        crate::verified::nnf::lemma_cmp_pair_holds(sig.dt, I, ArithOp::Ge, vx, STerm::IntLit(0));
        assert(holds(sig.dt, I, vg) == (n >= 0));
        if n >= 0 {
            assert(xv == Value::Int(n));
            assert(holds(sig.dt, I, view(sig, eq1)));
        } else {
            assert(holds(sig.dt, I, view(sig, eq2)));
        }
    }
}

// ---------------------------------------------------------------------------
// The side constraints
// ---------------------------------------------------------------------------

/// The solver state is set up for the front end: the cache's viewing signature is the one the
/// `Context` declares, possibly extended by Skolem constants (which the `Context` does not
/// declare).
pub open spec fn ss_ok(ss: SolverState) -> bool {
    &&& ss_cache(ss).inv()
    &&& sundance_spec::syntax::sig_extends(ctx_sig(ss_ctx(ss)), ss_cache(ss).vsig())
}

/// The solver state only grew, and `new_out` is `old_out` plus proved clauses.
pub open spec fn side_post(old_ss: SolverState, new_ss: SolverState, old_out: ClauseBuf, new_out: ClauseBuf) -> bool {
    &&& ss_grows(old_ss, new_ss)
    &&& ss_ok(new_ss)
    &&& new_out.wf()
    &&& new_out.tracks(&ss_cache(new_ss))
    &&& new_out.extends(&old_out)
    &&& new_out.proved_from(old_out.view().len() as int)
}

pub(crate) proof fn lemma_side_post_refl(ss: SolverState, out: ClauseBuf)
    requires
        ss_ok(ss),
        out.wf(),
        out.tracks(&ss_cache(ss)),
    ensures
        side_post(ss, ss, out, out),
{
    ss_cache(ss).lemma_grows_refl();
}

pub(crate) proof fn lemma_side_post_trans(
    s1: SolverState,
    s2: SolverState,
    s3: SolverState,
    o1: ClauseBuf,
    o2: ClauseBuf,
    o3: ClauseBuf,
)
    requires
        side_post(s1, s2, o1, o2),
        side_post(s2, s3, o2, o3),
    ensures
        side_post(s1, s3, o1, o3),
{
    ss_cache(s1).lemma_grows_trans(&ss_cache(s2), &ss_cache(s3));
    assert(interned(ss_ctx(s1)).subset_of(interned(ss_ctx(s3))));
    assert forall|j: int| #![trigger o3.proved()[j]] o1.view().len() <= j < o3.proved().len() implies o3.proved()[j] by {
        if j < o2.view().len() {
            assert(o2.proved()[j]);
        }
    }
}

/// A buffer that tracks the cache keeps tracking it when the cache grows.
pub(crate) proof fn lemma_tracks_grow(out: ClauseBuf, c1: crate::verified::cnf_cache::CNFCache, c2: crate::verified::cnf_cache::CNFCache)
    requires
        out.tracks(&c1),
        c1.grows_to(&c2),
    ensures
        out.tracks(&c2),
{
    lemma_lits_extend_trans(out.lits(), c1.lits(), c2.lits());
}

/// The CNF of a valid axiom `ax` (built by the caller): its NNF is registered in the e-graph
/// (`insert_predecessor`), then encoded (`cnf_tseitin`).
pub(crate) fn axiom_cnf(ss: &mut SolverState, ax: &Term, from_quantifier: bool, out: &mut ClauseBuf)
    requires
        ss_ok(*old(ss)),
        fwf(ss_cache(*old(ss)).vsig(), *ax),
        valid_formula(ss_cache(*old(ss)).vsig(), view(ss_cache(*old(ss)).vsig(), *ax)),
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
{
    let ghost vsig = ss_cache(*ss).vsig();
    let ghost s0 = *ss;
    let (ctx, cache) = ss_parts(ss);
    let n = nnf(ctx, cache, ax, true);
    proof {
        ss_cache(s0).lemma_grows_refl();
        assert(ss_cache(s0).grows_to(&ss_cache(*ss)));
        lemma_tracks_grow(*out, ss_cache(s0), ss_cache(*ss));
        assert forall|I: Interp| #![trigger holds(vsig.dt, I, view(vsig, n))] wf_interp(vsig, I) implies holds(
            vsig.dt,
            I,
            view(vsig, n),
        ) by {
            assert(holds(vsig.dt, I, view(vsig, n)) == (holds(vsig.dt, I, view(vsig, *ax)) == true));
        }
    }
    let ghost s1 = *ss;
    ss_insert_predecessor(ss, &n, from_quantifier);
    proof {
        lemma_tracks_grow(*out, ss_cache(s1), ss_cache(*ss));
    }
    let ghost s2 = *ss;
    let (ctx, cache) = ss_parts(ss);
    cnf_valid(ctx, cache, &n, out);
    proof {
        ss_cache(s0).lemma_grows_trans(&ss_cache(s1), &ss_cache(s2));
        ss_cache(s0).lemma_grows_trans(&ss_cache(s2), &ss_cache(*ss));
    }
}

/// `ite` axioms (formerly `preprocess::process_ite`).
fn process_ite(ss: &mut SolverState, t: &Term, from_quantifier: bool, out: &mut ClauseBuf)
    requires
        ss_ok(*old(ss)),
        closed_term(ss_cache(*old(ss)).vsig(), *t),
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
{
    let ghost vsig = ss_cache(*ss).vsig();
    let ghost s0 = *ss;
    if let ATerm::Ite(b, t1, t2) = term_repr(t) {
        let (ctx, _cache) = ss_parts(ss);
        let eq1 = mk_eq(ctx, term_clone(t), term_clone(t1));
        let ghost geq1 = eq1;
        let hs1 = vec![term_clone(b)];
        proof {
            assert(hs1@ =~= seq![*b]);
        }
        let imp1 = mk_implies(ctx, hs1, eq1);
        let eq2 = mk_eq(ctx, term_clone(t), term_clone(t2));
        let not_b = mk_not(ctx, term_clone(b));
        let ghost (geq2, gnb) = (eq2, not_b);
        let hs2 = vec![not_b];
        proof {
            assert(hs2@ =~= seq![gnb]);
        }
        let imp2 = mk_implies(ctx, hs2, eq2);
        let ghost (gi1, gi2) = (imp1, imp2);
        let conj = vec![imp1, imp2];
        proof {
            assert(conj@ =~= seq![gi1, gi2]);
        }
        let ite_axioms = mk_and(ctx, conj);
        proof {

            lemma_ite_axiom(vsig, *t, *b, *t1, *t2, geq1, gi1, geq2, gnb, gi2, ite_axioms);
            ss_cache(s0).lemma_grows_refl();
        }
        axiom_cnf(ss, &ite_axioms, from_quantifier, out);
    } else {
        proof {
            lemma_side_post_refl(*ss, *out);
        }
    }
}

/// `abs` axioms (formerly `preprocess::process_abs`).
fn process_abs(ss: &mut SolverState, t: &Term, from_quantifier: bool, out: &mut ClauseBuf)
    requires
        ss_ok(*old(ss)),
        closed_term(ss_cache(*old(ss)).vsig(), *t),
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
{
    let ghost vsig = ss_cache(*ss).vsig();
    if let ATerm::App(f, args, _) = term_repr(t) {
        if qid_is_abs(f) && args.len() == 1 {
            let (ctx, _cache) = ss_parts(ss);
            let x = term_clone(&args[0]);
            let int_sort = mk_int_sort(ctx);
            let bool_sort = mk_bool_sort(ctx);
            let zero = mk_zero(ctx, sort_clone(&int_sort));
            let ghost gzero = zero;
            let geq = mk_qid_ge(ctx);
            let ge_args = vec![term_clone(&x), zero];
            proof {
                assert(ge_args@ =~= seq![args@[0], gzero]);
            }
            let geq_zero = mk_app(ctx, geq, ge_args, Some(bool_sort));
            let minus = mk_qid_minus(ctx);
            let neg_args = vec![term_clone(&x)];
            proof {
                assert(neg_args@ =~= seq![args@[0]]);
            }
            let neg_t = mk_app(ctx, minus, neg_args, Some(int_sort));
            let ghost (gge, gneg) = (geq_zero, neg_t);
            let eq1 = mk_eq(ctx, term_clone(t), x);
            let hs1 = vec![term_clone(&geq_zero)];
            proof {
                assert(hs1@ =~= seq![gge]);
            }
            let imp1 = mk_implies(ctx, hs1, eq1);
            let eq2 = mk_eq(ctx, term_clone(t), neg_t);
            let neg = mk_not(ctx, geq_zero);
            let ghost (geq1, gi1, geq2, gng) = (eq1, imp1, eq2, neg);
            let hs2 = vec![neg];
            proof {
                assert(hs2@ =~= seq![gng]);
            }
            let imp2 = mk_implies(ctx, hs2, eq2);
            let ghost gi2 = imp2;
            let conj = vec![imp1, imp2];
            proof {
                assert(conj@ =~= seq![gi1, gi2]);
            }
            let abs_axioms = mk_and(ctx, conj);
            proof {
                assert(args@ =~= seq![args@[0]]);
                lemma_abs_axiom(
                    vsig,
                    *t,
                    args@[0],
                    gzero,
                    gge,
                    gneg,
                    geq1,
                    gi1,
                    geq2,
                    gng,
                    gi2,
                    abs_axioms,
                );
            }
            axiom_cnf(ss, &abs_axioms, from_quantifier, out);
            return;
        }
    }
    proof {
        lemma_side_post_refl(*ss, *out);
    }
}

/// A Boolean subterm without a literal: its Tseitin definitions (without the top-level unit),
/// and its literal is registered. Returns the sort of `t`.
fn bool_subterm(ss: &mut SolverState, t: &Term, from_quantifier: bool, out: &mut ClauseBuf) -> (r: YSort)
    requires
        ss_ok(*old(ss)),
        closed_term(ss_cache(*old(ss)).vsig(), *t),
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
        ss_cache(*final(ss)).vsig() == ss_cache(*old(ss)).vsig(),
        sort_of(ss_cache(*old(ss)).vsig(), Map::empty(), view(ss_cache(*old(ss)).vsig(), *t)) == Some(
            sort_view(ss_cache(*old(ss)).vsig(), r),
        ),
{
    let ghost vsig = ss_cache(*ss).vsig();
    let ghost s0 = *ss;
    let (ctx, cache) = ss_parts(ss);
    let sort = term_sort(ctx, t, Ghost(vsig));
    let bs = mk_bool_sort(ctx);
    // checking if term is a bool
    if sort_eq(&sort, &bs) {
        // if a term is a bool, but not part of the cnf, we need to add it
        if cache.lookup(t).is_none() {
            let ghost sig = cache.sig();
            proof {
                assert(fwf(vsig, *t));
                cache.lemma_vsig_extends();
            }
            let nnf_term = nnf(ctx, cache, t, true);
            proof {
                lemma_sort_of_extends(vsig, sig, Map::empty(), view(vsig, nnf_term));
                ss_cache(s0).lemma_grows_refl();
                assert(ss_cache(s0).grows_to(cache));
                lemma_tracks_grow(*out, ss_cache(s0), *cache);
            }
            let v = tseitin(ctx, cache, &nnf_term, out);
            let ghost s1 = *ss;
            proof {
                ss_cache(s0).lemma_grows_refl();
            }
            ss_insert_predecessor(ss, &nnf_term, from_quantifier);
            let ghost s2 = *ss;
            let (_ctx, cache) = ss_parts(ss);
            proof {
                lemma_tracks_grow(*out, ss_cache(s1), ss_cache(s2));
                ss_cache(s0).lemma_grows_trans(&ss_cache(s1), &ss_cache(s2));
                // `v` stands for the NNF of `t`, hence for `t`.
                lemma_denotes_extend(sig, sig, ss_cache(s1).lits(), cache.lits(), v as int, view(vsig, nnf_term));
                assert forall|I: Interp| #![trigger holds(sig.dt, I, view(vsig, *t))] wf_interp(sig, I) implies holds(
                    sig.dt,
                    I,
                    view(vsig, *t),
                ) == holds(sig.dt, I, view(vsig, nnf_term)) by {
                    lemma_wf_interp_mono(vsig, sig, I);
                    assert(holds(vsig.dt, I, view(vsig, nnf_term)) == (holds(vsig.dt, I, view(vsig, *t)) == true));
                }
                lemma_denotes_equiv(sig, cache.lits(), v as int, view(vsig, nnf_term), view(vsig, *t));
            }
            // The top-level unit is not added: the term is not asserted.
            match cache.lookup(t) {
                Some(l) => {
                    if l != v {
                        literal_mismatch();
                    }
                },
                None => {
                    // For terms like ite/implies, Tseitin encodes the NNF, so only the NNF's uid
                    // has a literal. Register the original term too, so that downstream code
                    // can find its literal.
                    let ghost c3 = *cache;
                    cache.insert(t, v);
                    proof {
                        ss_cache(s0).lemma_grows_trans(&ss_cache(s2), &*cache);
                        lemma_tracks_grow(*out, ss_cache(s2), *cache);
                    }
                },
            }
            return sort;
        }
    }
    proof {
        ss_cache(s0).lemma_grows_refl();
        lemma_tracks_grow(*out, ss_cache(s0), ss_cache(*ss));
    }
    sort
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn literal_mismatch()
    ensures
        false,
{
    panic!("check_for_function_bool: the literal of a term differs from the literal of its NNF")
}

/// The side constraints of the subterms of `t` (outside quantifier bodies), in order. See the
/// module documentation.
#[verifier::exec_allows_no_decreases_clause]
pub fn side_constraints(
    ss: &mut SolverState,
    t: &Term,
    from_quantifier: bool,
    ddsmt: bool,
    lazy_dt: bool,
    out: &mut ClauseBuf,
)
    requires
        ss_ok(*old(ss)),
        wf_sig(ss_cache(*old(ss)).vsig()),
        closed_term(ss_cache(*old(ss)).vsig(), *t),
        !ddsmt,
        lazy_dt,
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
{
    let ghost vsig = ss_cache(*ss).vsig();
    let ghost (s0, o0) = (*ss, *out);
    process_ite(ss, t, from_quantifier, out);
    let ghost (s1, o1) = (*ss, *out);
    process_abs(ss, t, from_quantifier, out);
    let ghost (s2, o2) = (*ss, *out);
    let sort = bool_subterm(ss, t, from_quantifier, out);
    let ghost (s3, o3) = (*ss, *out);
    // if a term has a datatype type, then create tester applications for each constructor
    crate::verified::dt_axioms::datatype_axioms(ss, t, &sort, from_quantifier, lazy_dt, ddsmt, out);
    proof {
        lemma_side_post_trans(s0, s1, s2, o0, o1, o2);
        lemma_side_post_trans(s0, s2, s3, o0, o2, o3);
        lemma_side_post_trans(s0, s3, *ss, o0, o3, *out);
    }
    match term_repr(t) {
        ATerm::App(_, items, _) | ATerm::And(items) | ATerm::Or(items) | ATerm::Xor(items)
        | ATerm::Distinct(items) => {
            proof {
                lemma_args_closed(vsig, *t, items@);
            }
            side_args(ss, items, from_quantifier, ddsmt, lazy_dt, out);
        },
        ATerm::Eq(a, b) => {
            proof {
                lemma_view_eq2(vsig, *t, *a, *b);
            }
            side_constraints(ss, a, from_quantifier, ddsmt, lazy_dt, out);
            side_constraints(ss, b, from_quantifier, ddsmt, lazy_dt, out);
        },
        ATerm::Not(a) => {
            proof {
                lemma_view_not(vsig, *t, *a);
            }
            side_constraints(ss, a, from_quantifier, ddsmt, lazy_dt, out);
        },
        ATerm::Annotated(a, _) => {
            proof {
                lemma_view_annot(vsig, *t, *a);
            }
            side_constraints(ss, a, from_quantifier, ddsmt, lazy_dt, out);
        },
        ATerm::Implies(items, p) => {
            proof {
                lemma_view_implies(vsig, *t, items@, *p);
                lemma_args_closed(vsig, *t, items@);
            }
            side_constraints(ss, p, from_quantifier, ddsmt, lazy_dt, out);
            side_args(ss, items, from_quantifier, ddsmt, lazy_dt, out);
        },
        ATerm::Ite(b, x, y) => {
            proof {
                lemma_view_ite(vsig, *t, *b, *x, *y);
            }
            side_constraints(ss, b, from_quantifier, ddsmt, lazy_dt, out);
            side_constraints(ss, x, from_quantifier, ddsmt, lazy_dt, out);
            side_constraints(ss, y, from_quantifier, ddsmt, lazy_dt, out);
        },
        ATerm::Forall(..) | ATerm::Exists(..) => {
            // if we have a forall statement equivalent to false, it must be false (just an
            // optimization to help with ddsmt)
            if ddsmt {
                let cs = ss_ddsmt_quantifier(ss, t, from_quantifier, lazy_dt);
                out.extend_unproved(cs);
            }
        },
        // `let` is eliminated and `match` is rejected before solving (outside the fragment);
        // constants, globals and locals have no subterms.
        _ => {},
    }
}

/// The side constraints of each of `items`, in order.
#[verifier::exec_allows_no_decreases_clause]
fn side_args(
    ss: &mut SolverState,
    items: &Vec<Term>,
    from_quantifier: bool,
    ddsmt: bool,
    lazy_dt: bool,
    out: &mut ClauseBuf,
)
    requires
        ss_ok(*old(ss)),
        wf_sig(ss_cache(*old(ss)).vsig()),
        forall|i: int| 0 <= i < items@.len() ==> closed_term(ss_cache(*old(ss)).vsig(), #[trigger] items@[i]),
        !ddsmt,
        lazy_dt,
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
{
    let ghost vsig = ss_cache(*ss).vsig();
    proof {
        lemma_side_post_refl(*ss, *out);
    }
    let mut k: usize = 0;
    while k < items.len()
        invariant
            k <= items@.len(),
            side_post(*old(ss), *ss, *old(out), *out),
            vsig == ss_cache(*old(ss)).vsig(),
            forall|i: int| 0 <= i < items@.len() ==> closed_term(vsig, #[trigger] items@[i]),
            !ddsmt,
            lazy_dt,
            wf_sig(vsig),
            ss_cache(*ss).vsig() == vsig,
        decreases items.len() - k,
    {
        let ghost (s1, o1) = (*ss, *out);
        side_constraints(ss, &items[k], from_quantifier, ddsmt, lazy_dt, out);
        proof {
            lemma_side_post_trans(*old(ss), s1, *ss, *old(out), o1, *out);
        }
        k = k + 1;
    }
}

/// The arguments of a closed, well-sorted n-ary term are closed and well-sorted.
pub(crate) proof fn lemma_args_closed(sig: Sig, t: Term, items: Seq<Term>)
    requires
        closed_term(sig, t),
        (repr_of(t) matches ATerm::App(_, v, _) && v@ == items) || (repr_of(t) matches ATerm::And(v)
            && v@ == items) || (repr_of(t) matches ATerm::Or(v) && v@ == items) || (repr_of(t) matches ATerm::Xor(
            v,
        ) && v@ == items) || (repr_of(t) matches ATerm::Distinct(v) && v@ == items) || (repr_of(t) matches ATerm::Implies(
            v,
            _,
        ) && v@ == items),
    ensures
        forall|i: int| 0 <= i < items.len() ==> closed_term(sig, #[trigger] items[i]),
{
    if let ATerm::Implies(v, c) = repr_of(t) {
        lemma_view_implies(sig, t, items, c);
    } else {
        assert(children(repr_of(t)) == items);
        lemma_view_args(sig, t, items);
    }
    lemma_args_some(sig, Map::empty(), view(sig, t));
    assert(term_args(view(sig, t)) == view_all(sig, items));
    assert forall|i: int| 0 <= i < items.len() implies closed_term(sig, #[trigger] items[i]) by {
        assert(term_args(view(sig, t))[i] == view(sig, items[i]));
        assert(in_fragment(items[i]));
    }
}

} // verus!
