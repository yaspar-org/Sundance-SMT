// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Spec-level substitution with renaming of bound variables.
//!
//! This is what yaspar-ir's `Term::subst` computes (trusted assumption T-Y10 in
//! `VERIFICATION_PLAN.md`): free variables in the domain of `sigma` are
//! replaced, and **every** bound variable is renamed to a fresh one by `rho`
//! (yaspar's `SubstituterInner::setup_quantifier_scope` allocates a new
//! `LocalId` per binder). These are definitions only. The substitution lemma,
//! that `subst` meets `eval` when `rename_ok` holds, is still to be proved.

use crate::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn rename(rho: Map<Sym, Sym>, x: Sym) -> Sym {
    if rho.contains_key(x) {
        rho[x]
    } else {
        x
    }
}

pub open spec fn rename_binders(rho: Map<Sym, Sym>, vars: Seq<(Sym, Sort)>) -> Seq<(Sym, Sort)> {
    vars.map_values(|p: (Sym, Sort)| (rename(rho, p.0), p.1))
}

/// Replace the free variables in `dom(sigma)` and rename variables in `dom(rho)`.
/// `rho` takes precedence: under `rename_ok` its domain is exactly the bound
/// variables, so a bound occurrence is renamed and never substituted.
pub open spec fn subst(t: Term, sigma: Map<Sym, Term>, rho: Map<Sym, Sym>) -> Term
    decreases t,
{
    match t {
        Term::BoolLit(_) => t,
        Term::IntLit(_) => t,
        Term::Var(x) => if rho.contains_key(x) {
            Term::Var(rho[x])
        } else if sigma.contains_key(x) {
            sigma[x]
        } else {
            t
        },
        Term::App(f, args) => Term::App(f, subst_seq(args, sigma, rho, args.len() as int)),
        Term::Arith(op, args) => Term::Arith(op, subst_seq(args, sigma, rho, args.len() as int)),
        Term::Eq(a, b) => Term::Eq(
            Box::new(subst(*a, sigma, rho)),
            Box::new(subst(*b, sigma, rho)),
        ),
        Term::Distinct(args) => Term::Distinct(subst_seq(args, sigma, rho, args.len() as int)),
        Term::Not(a) => Term::Not(Box::new(subst(*a, sigma, rho))),
        Term::And(args) => Term::And(subst_seq(args, sigma, rho, args.len() as int)),
        Term::Or(args) => Term::Or(subst_seq(args, sigma, rho, args.len() as int)),
        Term::Xor(args) => Term::Xor(subst_seq(args, sigma, rho, args.len() as int)),
        Term::Implies(hs, c) => Term::Implies(
            subst_seq(hs, sigma, rho, hs.len() as int),
            Box::new(subst(*c, sigma, rho)),
        ),
        Term::Ite(c, a, b) => Term::Ite(
            Box::new(subst(*c, sigma, rho)),
            Box::new(subst(*a, sigma, rho)),
            Box::new(subst(*b, sigma, rho)),
        ),
        Term::Forall(vars, body) => Term::Forall(
            rename_binders(rho, vars),
            Box::new(subst(*body, sigma, rho)),
        ),
        Term::Exists(vars, body) => Term::Exists(
            rename_binders(rho, vars),
            Box::new(subst(*body, sigma, rho)),
        ),
    }
}

/// `subst` of the first `n` terms of `ts` (mirrors `eval_seq`).
pub open spec fn subst_seq(ts: Seq<Term>, sigma: Map<Sym, Term>, rho: Map<Sym, Sym>, n: int) -> Seq<
    Term,
>
    decreases ts, n,
{
    if n <= 0 || n > ts.len() {
        Seq::empty()
    } else {
        subst_seq(ts, sigma, rho, n - 1).push(subst(ts[n - 1], sigma, rho))
    }
}

/// The symbols bound by the binders of `vars`.
pub open spec fn binder_syms(vars: Seq<(Sym, Sort)>) -> Set<Sym> {
    vars.map_values(|p: (Sym, Sort)| p.0).to_set()
}

/// Variables bound somewhere in `t`.
pub open spec fn bound_vars(t: Term) -> Set<Sym>
    decreases t,
{
    match t {
        Term::App(_, args) => bound_vars_seq(args, args.len() as int),
        Term::Arith(_, args) => bound_vars_seq(args, args.len() as int),
        Term::Distinct(args) => bound_vars_seq(args, args.len() as int),
        Term::And(args) => bound_vars_seq(args, args.len() as int),
        Term::Or(args) => bound_vars_seq(args, args.len() as int),
        Term::Xor(args) => bound_vars_seq(args, args.len() as int),
        Term::Implies(hs, c) => bound_vars_seq(hs, hs.len() as int) + bound_vars(*c),
        Term::Eq(a, b) => bound_vars(*a) + bound_vars(*b),
        Term::Not(a) => bound_vars(*a),
        Term::Ite(c, a, b) => bound_vars(*c) + bound_vars(*a) + bound_vars(*b),
        Term::Forall(vars, body) => binder_syms(vars) + bound_vars(*body),
        Term::Exists(vars, body) => binder_syms(vars) + bound_vars(*body),
        _ => Set::empty(),
    }
}

pub open spec fn bound_vars_seq(ts: Seq<Term>, n: int) -> Set<Sym>
    decreases ts, n,
{
    if n <= 0 || n > ts.len() {
        Set::empty()
    } else {
        bound_vars_seq(ts, n - 1) + bound_vars(ts[n - 1])
    }
}

/// Variables occurring free in `t`.
pub open spec fn free_vars(t: Term) -> Set<Sym>
    decreases t,
{
    match t {
        Term::Var(x) => set![x],
        Term::App(_, args) => free_vars_seq(args, args.len() as int),
        Term::Arith(_, args) => free_vars_seq(args, args.len() as int),
        Term::Distinct(args) => free_vars_seq(args, args.len() as int),
        Term::And(args) => free_vars_seq(args, args.len() as int),
        Term::Or(args) => free_vars_seq(args, args.len() as int),
        Term::Xor(args) => free_vars_seq(args, args.len() as int),
        Term::Implies(hs, c) => free_vars_seq(hs, hs.len() as int) + free_vars(*c),
        Term::Eq(a, b) => free_vars(*a) + free_vars(*b),
        Term::Not(a) => free_vars(*a),
        Term::Ite(c, a, b) => free_vars(*c) + free_vars(*a) + free_vars(*b),
        Term::Forall(vars, body) => free_vars(*body) - binder_syms(vars),
        Term::Exists(vars, body) => free_vars(*body) - binder_syms(vars),
        _ => Set::empty(),
    }
}

pub open spec fn free_vars_seq(ts: Seq<Term>, n: int) -> Set<Sym>
    decreases ts, n,
{
    if n <= 0 || n > ts.len() {
        Set::empty()
    } else {
        free_vars_seq(ts, n - 1) + free_vars(ts[n - 1])
    }
}

pub open spec fn closed(t: Term) -> bool {
    free_vars(t) =~= Set::empty()
}

/// The conditions under which yaspar's renaming is a proper alpha-renaming:
/// `rho` renames exactly the bound variables of `t`, injectively, to variables
/// that occur nowhere in `t` or in the substituted terms, and the substituted
/// terms are closed.
pub open spec fn rename_ok(t: Term, sigma: Map<Sym, Term>, rho: Map<Sym, Sym>) -> bool {
    &&& rho.dom() =~= bound_vars(t)
    &&& forall|x: Sym, y: Sym|
        #![trigger rho[x], rho[y]]
        rho.contains_key(x) && rho.contains_key(y) && rho[x] == rho[y] ==> x == y
    &&& forall|x: Sym| #![trigger rho[x]]
        rho.contains_key(x) ==> !bound_vars(t).contains(rho[x]) && !free_vars(t).contains(rho[x])
    &&& forall|x: Sym| #![trigger sigma[x]] sigma.contains_key(x) ==> closed(sigma[x])
}

} // verus!
