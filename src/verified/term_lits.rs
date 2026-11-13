// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! E-graph ids and SAT literals, read back as terms (verified).
//!
//! * [`make_eq`] (`SolverState::make_eq`): the literal of the equation between two e-graph
//!   ids. It stands for `(= a b)`, where `a` and `b` are the terms the ids stand for in the
//!   term table (`TermTable::eterm`). Conflict clauses of the theories are built from these
//!   literals, so this is what lets a later proof read a clause of `-make_eq(x, y)`s as a
//!   clause about terms. The shortcuts for `true`/`false` (an equation with a Boolean
//!   constant is the literal of the other side, or its negation) are proved here.
//! * [`term_of_lit`] (`SolverState::get_term_from_lit`): the term a literal stands for.
//!
//! The order of table lookups, term allocations and literal allocations is unchanged.

use crate::solver_state::SolverState;
use crate::verified::cnf_cache::CNFCache;
#[cfg(verus_only)]
use crate::verified::collections_spec::map_injective;
#[cfg(verus_only)]
use crate::verified::nnf::lemma_view_not;
use crate::verified::solver_state_spec::*;
use crate::verified::term_table::*;
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::yaspar_spec::*;
#[cfg(verus_only)]
use sundance_spec::denote::*;
#[cfg(verus_only)]
use sundance_spec::syntax::{Sig, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::typing::wf_formula;
use vstd::prelude::*;
use yaspar_ir::ast::Term;

verus! {

broadcast use {
    crate::verified::collections_spec::group_collections_axioms,
    axiom_uid_injective,
};

/// The view of `(= a b)`.
pub open spec fn eq_view(vsig: Sig, a: Term, b: Term) -> STerm {
    STerm::Eq(Box::new(view(vsig, a)), Box::new(view(vsig, b)))
}

/// What `make_eq(x, y)` needs: if both ids stand for terms, their equation is a well-sorted
/// formula (the two terms have the same sort).
pub open spec fn eq_ok(ss: SolverState, x: u32, y: u32) -> bool {
    let tt = ss_terms(ss);
    let c = ss_cache(ss);
    tt.eterm(x) is Some && tt.eterm(y) is Some ==> wf_formula(
        c.sig(),
        eq_view(c.vsig(), tt.eterm(x).unwrap(), tt.eterm(y).unwrap()),
    )
}

/// Literal `l` stands for `(= a b)` (read through cache `c`), where `a` and `b` are the terms
/// the e-graph ids `x` and `y` stand for in table `tt`.
pub open spec fn denotes_eq(c: CNFCache, tt: TermTable, l: int, x: u32, y: u32) -> bool {
    &&& tt.eterm(x) is Some
    &&& tt.eterm(y) is Some
    &&& lit_denotes(c.sig(), c.lits(), l, eq_view(c.vsig(), tt.eterm(x).unwrap(), tt.eterm(y).unwrap()))
}

proof fn lemma_view_bool(sig: Sig, t: Term, b: bool)
    requires
        is_bool_const(t, b),
    ensures
        view(sig, t) == STerm::BoolLit(b),
{
}

/// `ss_grows` is transitive.
pub proof fn lemma_ss_grows_trans(a: SolverState, b: SolverState, c: SolverState)
    requires
        ss_grows(a, b),
        ss_grows(b, c),
    ensures
        ss_grows(a, c),
{
    ss_cache(a).lemma_grows_trans(&ss_cache(b), &ss_cache(c));
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn no_egraph_id(u: u64) -> (r: u32)
    ensures
        false,
{
    panic!("to_egraph_id: no egraph ID for solver uid {}", u)
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn no_solver_uid(e: u32) -> (r: u64)
    ensures
        false,
{
    panic!("to_solver_uid: no solver uid for egraph id {}", e)
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn no_literal(u: u64) -> (r: i32)
    ensures
        false,
{
    panic!("no literal for term uid {}", u)
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn no_term_for_lit(l: i32) -> (r: Term)
    ensures
        false,
{
    panic!("no term for literal {}", l)
}

/// The e-graph id of uid `u` (`SolverState::to_egraph_id`); panics if unmapped.
pub fn to_egraph_id(tt: &TermTable, u: u64) -> (e: u32)
    ensures
        tt.ids().contains_key(u) && tt.ids()[u] == e,
{
    match tt.egraph_id(u) {
        Some(e) => e,
        None => no_egraph_id(u),
    }
}

/// The uid of e-graph id `e` (`SolverState::to_solver_uid`); panics if unmapped.
pub fn to_solver_uid(tt: &TermTable, e: u32) -> (u: u64)
    ensures
        tt.ids().contains_key(u) && tt.ids()[u] == e,
{
    match tt.solver_uid(e) {
        Some(u) => u,
        None => no_solver_uid(e),
    }
}

/// The literal of the term with uid `u` (`SolverState::get_lit_from_u64`); panics if none.
fn lit_of_uid(c: &CNFCache, u: u64) -> (l: i32)
    requires
        c.inv(),
    ensures
        c.denotes_uid(l as int, u),
{
    match c.lookup_uid(u) {
        Some(l) => l,
        None => no_literal(u),
    }
}

/// The e-graph id `x` maps back to uid `u`, whose term is `t`: `x` stands for `t`.
proof fn lemma_eterm_of(tt: TermTable, u: u64, x: u32)
    requires
        tt.inv(),
        tt.ids().contains_key(u),
        tt.ids()[u] == x,
    ensures
        tt.eterm(x) == tt.term_at(u),
        tt.term_at(u) is Some,
        uid_of(tt.term_at(u).unwrap()) == u,
{
    tt.lemma_eterm(u);
}

/// The literal of the term with uid `u` stands for that term.
proof fn lemma_lit_of(c: CNFCache, tt: TermTable, l: i32, u: u64)
    requires
        tt.inv(),
        tt.term_at(u) is Some,
        c.denotes_uid(l as int, u),
    ensures
        c.denotes(l as int, tt.term_at(u).unwrap()),
{
    tt.lemma_term_uid(u);
}

/// The literal of the equation between e-graph ids `x` and `y` (`SolverState::make_eq`).
pub fn make_eq(ss: &mut SolverState, x: u32, y: u32) -> (r: i32)
    requires
        ss_cache(*old(ss)).inv(),
        ss_terms(*old(ss)).inv(),
        eq_ok(*old(ss), x, y),
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_terms(*old(ss)).grows_to(&ss_terms(*final(ss))),
        denotes_eq(ss_cache(*final(ss)), ss_terms(*old(ss)), r as int, x, y),
{
    let ghost s0 = *ss;
    let ghost tab = ss_terms(s0);
    let ghost c0 = ss_cache(s0);
    let ghost sig = c0.sig();
    let ghost vsig = c0.vsig();
    let ghost lits = c0.lits();
    let tt = ss_terms_ref(ss);
    let true_uid = tt.true_uid();
    let false_uid = tt.false_uid();
    let true_id = to_egraph_id(tt, true_uid);
    let false_id = to_egraph_id(tt, false_uid);
    proof {
        c0.lemma_grows_refl();
        tab.lemma_grows_refl();
        tab.lemma_bool_uids();
        lemma_eterm_of(tab, true_uid, true_id);
        lemma_eterm_of(tab, false_uid, false_id);
        lemma_view_bool(vsig, tab.term_at(true_uid).unwrap(), true);
        lemma_view_bool(vsig, tab.term_at(false_uid).unwrap(), false);
        // The two constants have distinct e-graph ids (the id map is injective).
        tab.lemma_ids_injective();
        assert(map_injective(tab.ids()));
        assert(true_id != false_id);
    }
    let cache = ss_cache_ref(ss);
    if (x == false_id && y == true_id) || (x == true_id && y == false_id) {
        let l = lit_of_uid(cache, false_uid);
        proof {
            lemma_lit_of(c0, tab, l, false_uid);
            lemma_denotes_const_eq(sig, lits, l as int, x == true_id, y == true_id);
        }
        l
    } else if (x == true_id && y == true_id) || (x == false_id && y == false_id) {
        let l = lit_of_uid(cache, true_uid);
        proof {
            lemma_lit_of(c0, tab, l, true_uid);
            lemma_denotes_const_eq(sig, lits, l as int, x == true_id, y == true_id);
        }
        l
    } else if x == true_id {
        let uy = to_solver_uid(tt, y);
        let l = lit_of_uid(cache, uy);
        proof {
            lemma_eterm_of(tab, uy, y);
            lemma_lit_of(c0, tab, l, uy);
            lemma_denotes_eq_bool(sig, lits, l as int, view(vsig, tab.eterm(y).unwrap()), true);
        }
        l
    } else if y == true_id {
        let ux = to_solver_uid(tt, x);
        let l = lit_of_uid(cache, ux);
        proof {
            lemma_eterm_of(tab, ux, x);
            lemma_lit_of(c0, tab, l, ux);
            lemma_denotes_eq_bool(sig, lits, l as int, view(vsig, tab.eterm(x).unwrap()), true);
        }
        l
    } else if x == false_id {
        let uy = to_solver_uid(tt, y);
        let l = lit_of_uid(cache, uy);
        proof {
            lemma_eterm_of(tab, uy, y);
            lemma_lit_of(c0, tab, l, uy);
            c0.lemma_lit_ok(l as int, view(vsig, tab.eterm(y).unwrap()));
            lemma_denotes_eq_bool(sig, lits, l as int, view(vsig, tab.eterm(y).unwrap()), false);
        }
        -l
    } else if y == false_id {
        let ux = to_solver_uid(tt, x);
        let l = lit_of_uid(cache, ux);
        proof {
            lemma_eterm_of(tab, ux, x);
            lemma_lit_of(c0, tab, l, ux);
            c0.lemma_lit_ok(l as int, view(vsig, tab.eterm(x).unwrap()));
            lemma_denotes_eq_bool(sig, lits, l as int, view(vsig, tab.eterm(x).unwrap()), false);
        }
        -l
    } else {
        // Reuse an existing literal under either orientation: user asserts may register
        // `(= a b)` while congruence merges produce `(= b a)` (`CNFCache::eq_lit`).
        let sx = to_solver_uid(tt, x);
        let sy = to_solver_uid(tt, y);
        let tx = tt.get_term(sx);
        let ty = tt.get_term(sy);
        let ghost gx = tx;
        let ghost gy = ty;
        proof {
            lemma_eterm_of(tab, sx, x);
            lemma_eterm_of(tab, sy, y);
        }
        let (ctx, cache) = ss_parts(ss);
        let (found, eq_xy) = cache.eq_lit(ctx, tx, ty);
        let ghost s1 = *ss;
        proof {
            assert(ss_cache(s1) == c0);
            assert(ss_grows(s0, s1));
        }
        if let Some(l) = found {
            return l;
        }
        ss_insert_predecessor(ss, &eq_xy, true);
        let ghost s2 = *ss;
        let (_ctx, cache) = ss_parts(ss);
        proof {
            lemma_view_eq(vsig, eq_xy, gx, gy);
        }
        let r = cache.new_var_for_term(&eq_xy);
        proof {
            let s3 = *ss;
            assert(ss_grows(s2, s3));
            lemma_ss_grows_trans(s0, s1, s2);
            lemma_ss_grows_trans(s0, s2, s3);
            tab.lemma_grows_trans(&ss_terms(s2), &ss_terms(s3));
        }
        r
    }
}

/// The term literal `lit` stands for, if any (`SolverState::get_term_from_lit_safe`): the
/// term of `lit`, or `(not t)` for the term `t` of `-lit`.
pub fn term_of_lit_opt(ss: &mut SolverState, lit: i32) -> (r: Option<Term>)
    requires
        ss_cache(*old(ss)).inv(),
        ss_terms(*old(ss)).inv(),
        lit != i32::MIN,
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_terms(*final(ss)) == ss_terms(*old(ss)),
        ss_cache(*final(ss)) == ss_cache(*old(ss)),
        r matches Some(t) ==> ss_cache(*final(ss)).denotes(lit as int, t),
{
    let ghost s0 = *ss;
    let ghost tab = ss_terms(s0);
    let ghost c0 = ss_cache(s0);
    proof {
        c0.lemma_grows_refl();
    }
    let cache = ss_cache_ref(ss);
    if let Some(u) = cache.reverse(lit) {
        let t = ss_terms_ref(ss).get_term(u);
        Some(t)
    } else if let Some(u) = cache.reverse(-lit) {
        let t = ss_terms_ref(ss).get_term(u);
        let ghost gt = t;
        let (ctx, _cache) = ss_parts(ss);
        let nt = mk_not(ctx, t);
        proof {
            lemma_view_not(c0.vsig(), nt, gt);
            lemma_denotes_not(c0.sig(), c0.lits(), -lit, view(c0.vsig(), gt));
        }
        Some(nt)
    } else {
        None
    }
}

/// The term literal `lit` stands for (`SolverState::get_term_from_lit`); panics if none.
pub fn term_of_lit(ss: &mut SolverState, lit: i32) -> (r: Term)
    requires
        ss_cache(*old(ss)).inv(),
        ss_terms(*old(ss)).inv(),
        lit != i32::MIN,
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_terms(*final(ss)) == ss_terms(*old(ss)),
        ss_cache(*final(ss)) == ss_cache(*old(ss)),
        ss_cache(*final(ss)).denotes(lit as int, r),
{
    match term_of_lit_opt(ss, lit) {
        Some(t) => t,
        None => no_term_for_lit(lit),
    }
}

} // verus!
