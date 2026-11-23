// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The Nelson–Oppen trichotomy `(< x y) ∨ (> x y) ∨ (= x y)` (verified).
//!
//! When the arithmetic model gives two terms the same value but merging them in the e-graph
//! fails, the propagator splits on their order with the clause of the three atoms
//! ([`trichotomy_clause`]). The clause is valid when both terms are `Int`s: two integers are
//! less, greater or equal. It is not valid for terms of another sort (the comparisons read
//! the values as integers, and `=` compares the values themselves), so the sorts are checked
//! here, and a pair that is not of two `Int` terms gets no clause.
//!
//! The term allocations, e-graph registrations and literal allocations happen in the order
//! of the former `nelson_oppen_trichotomy_terms` and `emit_trichotomy_for_pair`.

use crate::solver_state::SolverState;
use crate::verified::clause_buf::ClauseBuf;
#[cfg(verus_only)]
use crate::verified::clause_queue::clause_of;
#[cfg(verus_only)]
use crate::verified::nnf::{is_cmp_op, lemma_cmp_pair_holds};
#[cfg(verus_only)]
use crate::verified::side::{app_head, lemma_view_arith_app, ss_ok};
use crate::verified::solver_state_spec::*;
#[cfg(verus_only)]
use crate::verified::term_lits::lemma_ss_grows_trans;
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::yaspar_spec::*;
#[cfg(verus_only)]
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::denote::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
#[cfg(verus_only)]
use sundance_spec::syntax::{ArithOp, Sig, Sort as SSort, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::typing::*;
use vstd::prelude::*;

verus! {

/// What [`trichotomy_clause`] needs of the pair: both uids are stored terms, and both terms
/// are closed, well-sorted terms of the fragment.
pub open spec fn tri_ok(ss: SolverState, x: u64, y: u64) -> bool {
    let tt = ss_terms(ss);
    let vsig = ss_cache(ss).vsig();
    &&& tt.term_at(x) matches Some(t) && closed_term(vsig, t)
    &&& tt.term_at(y) matches Some(t) && closed_term(vsig, t)
}

/// `<` and `>` are the comparisons `Lt` and `Gt`.
proof fn lemma_lt_gt_names()
    ensures
        arith_op(seq!['<']) == Some(ArithOp::Lt),
        arith_op(seq!['>']) == Some(ArithOp::Gt),
{
    let lt = seq!['<'];
    let gt = seq!['>'];
    assert(lt[0] != seq!['+'][0] && lt[0] != seq!['-'][0] && lt[0] != seq!['*'][0]);
    assert(lt.len() != seq!['d', 'i', 'v'].len());
    assert(lt.len() != seq!['m', 'o', 'd'].len());
    assert(lt.len() != seq!['a', 'b', 's'].len());
    assert(lt.len() != seq!['<', '='].len());
    assert(gt[0] != seq!['+'][0] && gt[0] != seq!['-'][0] && gt[0] != seq!['*'][0]);
    assert(gt.len() != seq!['d', 'i', 'v'].len());
    assert(gt.len() != seq!['m', 'o', 'd'].len());
    assert(gt.len() != seq!['a', 'b', 's'].len());
    assert(gt.len() != seq!['<', '='].len());
    assert(gt.len() != seq!['>', '='].len());
    assert(gt[0] != lt[0]);
}

/// The atoms of the trichotomy of `a` and `b` are formulas, if `a` and `b` are `Int`s.
proof fn lemma_atoms_wf(sig: Sig, a: STerm, b: STerm)
    requires
        sort_of(sig, Map::empty(), a) == Some(SSort::Int),
        sort_of(sig, Map::empty(), b) == Some(SSort::Int),
    ensures
        wf_formula(sig, STerm::Arith(ArithOp::Lt, seq![a, b])),
        wf_formula(sig, STerm::Arith(ArithOp::Gt, seq![a, b])),
        wf_formula(sig, STerm::Eq(Box::new(a), Box::new(b))),
{
    let ab = seq![a, b];
    lemma_sort_seq_index(sig, Map::empty(), ab, 2);
    assert(all_sort(sort_seq(sig, Map::empty(), ab, 2), SSort::Int));
}

/// **The trichotomy is valid**: if `l1`, `l2`, `l3` stand for `(< a b)`, `(> a b)` and
/// `(= a b)`, for two `Int`s `a` and `b`, the clause `l1 ∨ l2 ∨ l3` holds in every
/// well-formed interpretation.
pub proof fn lemma_trichotomy_valid(sig: Sig, lits: LitMap, l1: int, l2: int, l3: int, a: STerm, b: STerm)
    requires
        sort_of(sig, Map::empty(), a) == Some(SSort::Int),
        sort_of(sig, Map::empty(), b) == Some(SSort::Int),
        lit_denotes(sig, lits, l1, STerm::Arith(ArithOp::Lt, seq![a, b])),
        lit_denotes(sig, lits, l2, STerm::Arith(ArithOp::Gt, seq![a, b])),
        lit_denotes(sig, lits, l3, STerm::Eq(Box::new(a), Box::new(b))),
    ensures
        valid_clause(sig, lits, seq![l1, l2, l3]),
{
    let c = seq![l1, l2, l3];
    let e = Map::<sundance_spec::syntax::Sym, Value>::empty();
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies c[i] != 0 && lits.contains_key(var_of(c[i])) by {
        if i == 0 {
        } else if i == 1 {
        } else {
        }
    }
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, lits),
        c,
    ) by {
        let asg = induced(sig.dt, I, lits);
        lemma_eval_has_sort(sig, I, e, Map::empty(), a, SSort::Int);
        lemma_eval_has_sort(sig, I, e, Map::empty(), b, SSort::Int);
        let va = eval(sig.dt, I, e, a);
        let vb = eval(sig.dt, I, e, b);
        assert(va is Int);
        assert(vb is Int);
        assert(is_cmp_op(ArithOp::Lt));
        assert(is_cmp_op(ArithOp::Gt));
        lemma_cmp_pair_holds(sig.dt, I, ArithOp::Lt, a, b);
        lemma_cmp_pair_holds(sig.dt, I, ArithOp::Gt, a, b);
        let lt = STerm::Arith(ArithOp::Lt, seq![a, b]);
        let gt = STerm::Arith(ArithOp::Gt, seq![a, b]);
        let eq = STerm::Eq(Box::new(a), Box::new(b));
        assert(lit_true(asg, l1) == holds(sig.dt, I, lt));
        assert(lit_true(asg, l2) == holds(sig.dt, I, gt));
        assert(lit_true(asg, l3) == holds(sig.dt, I, eq));
        if as_int(va) < as_int(vb) {
            assert(lit_true(asg, c[0]));
        } else if as_int(va) > as_int(vb) {
            assert(lit_true(asg, c[1]));
        } else {
            assert(va == vb);
            assert(holds(sig.dt, I, eq));
            assert(lit_true(asg, c[2]));
        }
    }
}

/// **The trichotomy clause** `(< x y) ∨ (> x y) ∨ (= x y)` of the terms with uids `x` and
/// `y` (formerly `nelson_oppen_trichotomy_terms` and the body of `emit_trichotomy_for_pair`):
/// the three atoms are built, registered in the e-graph (`insert_predecessor`, as dynamic
/// terms) and given literals. Verified: the clause, the only one in the returned buffer, is
/// valid. `None` (no clause, nothing built) unless both terms are `Int`s.
///
/// Call-site obligation (the unverified `emit_trichotomy_for_pair`): `tri_ok`, both terms are
/// closed terms of the fragment.
pub fn trichotomy_clause(ss: &mut SolverState, x: u64, y: u64) -> (r: Option<ClauseBuf>)
    requires
        ss_ok(*old(ss)),
        ss_terms(*old(ss)).inv(),
        tri_ok(*old(ss), x, y),
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_terms(*old(ss)).grows_to(&ss_terms(*final(ss))),
        ss_ok(*final(ss)),
        r matches Some(b) ==> b.wf() && b.tracks(&ss_cache(*final(ss))) && b.hyps() == Seq::<STerm>::empty()
            && b.view().len() == 1 && b.proved()[0],
{
    let ghost s0 = *ss;
    let ghost c0 = ss_cache(s0);
    let ghost sig = c0.sig();
    let ghost vsig = c0.vsig();
    let ghost tab = ss_terms(s0);
    proof {
        c0.lemma_grows_refl();
        tab.lemma_grows_refl();
        c0.lemma_vsig_extends();
    }
    let tt = ss_terms_ref(ss);
    let tx = tt.get_term(x);
    let ty = tt.get_term(y);
    let (ctx, _cache) = ss_parts(ss);
    let sx = term_sort(ctx, &tx, Ghost(vsig));
    let sy = term_sort(ctx, &ty, Ghost(vsig));
    let int_sort = mk_int_sort(ctx);
    if !(sort_eq(&sx, &int_sort) && sort_eq(&sy, &int_sort)) {
        proof {
            assert(ss_grows(s0, *ss));
        }
        return None;
    }
    let ghost vx = view(vsig, tx);
    let ghost vy = view(vsig, ty);
    proof {
        assert(sort_of(vsig, Map::empty(), vx) == Some(SSort::Int));
        assert(sort_of(vsig, Map::empty(), vy) == Some(SSort::Int));
        lemma_sort_of_extends(vsig, sig, Map::empty(), vx);
        lemma_sort_of_extends(vsig, sig, Map::empty(), vy);
        lemma_atoms_wf(sig, vx, vy);
        lemma_lt_gt_names();
    }
    let bool_sort = mk_bool_sort(ctx);
    let lt = mk_qid_lt(ctx);
    let lt_term = mk_app(ctx, lt, vec![term_clone(&tx), term_clone(&ty)], Some(sort_clone(&bool_sort)));
    let gt = mk_qid_gt(ctx);
    let gt_term = mk_app(ctx, gt, vec![term_clone(&tx), term_clone(&ty)], Some(bool_sort));
    let eq_term = mk_eq(ctx, term_clone(&tx), term_clone(&ty));
    let ghost vlt = STerm::Arith(ArithOp::Lt, seq![vx, vy]);
    let ghost vgt = STerm::Arith(ArithOp::Gt, seq![vx, vy]);
    let ghost veq = STerm::Eq(Box::new(vx), Box::new(vy));
    proof {
        let args = seq![tx, ty];
        assert(view_all(vsig, args) =~= seq![vx, vy]);
        lemma_view_arith_app(vsig, lt_term, app_head(repr_of(lt_term)), args, ArithOp::Lt);
        lemma_view_arith_app(vsig, gt_term, app_head(repr_of(gt_term)), args, ArithOp::Gt);
        lemma_view_eq(vsig, eq_term, tx, ty);
        assert(view(vsig, lt_term) == vlt);
        assert(view(vsig, gt_term) == vgt);
        assert(view(vsig, eq_term) == veq);
    }
    let ghost s1 = *ss;
    proof {
        assert(ss_grows(s0, s1));
    }
    ss_insert_predecessor(ss, &lt_term, true);
    ss_insert_predecessor(ss, &gt_term, true);
    ss_insert_predecessor(ss, &eq_term, true);
    let ghost s2 = *ss;
    proof {
        lemma_ss_grows_trans(s0, s1, s2);
        assert(ss_cache(s2).sig() == sig);
        assert(ss_cache(s2).vsig() == vsig);
    }
    let (_ctx, cache) = ss_parts(ss);
    let lt_lit = cache.new_var_for_term(&lt_term);
    let ghost k1 = *cache;
    let gt_lit = cache.new_var_for_term(&gt_term);
    let ghost k2 = *cache;
    let eq_lit = cache.new_var_for_term(&eq_term);
    let ghost k3 = *cache;
    proof {
        lemma_denotes_extend(sig, sig, k1.lits(), k3.lits(), lt_lit as int, vlt);
        lemma_denotes_extend(sig, sig, k2.lits(), k3.lits(), gt_lit as int, vgt);
        lemma_trichotomy_valid(sig, k3.lits(), lt_lit as int, gt_lit as int, eq_lit as int, vx, vy);
    }
    let clause = vec![lt_lit, gt_lit, eq_lit];
    proof {
        assert(clause_of(clause@) =~= seq![lt_lit as int, gt_lit as int, eq_lit as int]);
    }
    let mut out = ClauseBuf::new(cache);
    out.push_valid(cache, clause);
    proof {
        let s3 = *ss;
        assert(ss_cache(s2).grows_to(&ss_cache(s3)));
        lemma_ss_grows_trans(s0, s2, s3);
        tab.lemma_grows_trans(&ss_terms(s2), &ss_terms(s3));
        assert(ss_ok(s3));
    }
    Some(out)
}

} // verus!
