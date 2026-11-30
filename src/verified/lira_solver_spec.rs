// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The trust layer of the incremental backend's simplex solver (`LIRASolver`, which wraps an
//! `LRASolver`, which owns the verified [`Basis`]).
//!
//! Everything here is **trusted**: each item is listed in `VERIFICATION_PLAN.md` (T-A1, T-A2),
//! reviewed and approved by the user (2026-11-30). It follows the `SolverState` trust layer (`solver_state_spec.rs`):
//! `LIRASolver` is an opaque type to Verus, verified code reaches its basis through
//! [`lira_basis_ref`] / [`lira_basis_mut`] (T-A1, field accesses), and calls the unverified
//! solver through *hooks* (T-A2), one-line `external_body` wrappers whose postconditions say
//! what they do to the basis.
//!
//! The postconditions that the hooks claim for the basis are those of the verified [`Basis`]
//! methods they reach. The argument (S15, `VERIFICATION_PLAN.md`): the basis's fields are private
//! to `basis.rs`, so `LRASolver` and `LIRASolver` change it only through its methods. The only
//! methods that add a definition, a permanent relation or a literal reason are
//! [`Basis::add_row`] (a definition), [`Basis::assert_rel`] (a reason) and the constructors;
//! every other `&mut` method ensures `inv()`, the same definitions and `claims_kept`. Outside
//! tests, `Basis::assert_rel` is called only by verified code (`verified/lira_state.rs`), and
//! `Basis::add_row` only by `LRASolver::add_relation`, which [`lra_add_relation`] wraps. The
//! search (`LIRASolver::solve`, `LRASolver::solve`) reaches neither. As for the other basis
//! methods (S9), their preconditions at the unverified call sites are an encapsulation argument.

use crate::arithmetic::lia::config::SolverConfig;
use crate::arithmetic::lia::context::ConvContext;
use crate::arithmetic::lia::linear_system::Rel;
use crate::arithmetic::lia::lira_solver::LIRASolver;
use crate::arithmetic::lia::lra_solver::LRASolver;
use crate::arithmetic::lia::solver_result::{
    Assignment, SolverDecision, SolverError, SolverResult,
};
use crate::arithmetic::lia::variables::Var;
use crate::verified::basis::Basis;
#[cfg(verus_only)]
use crate::verified::linear_rel::mons_view;
use dashu::rational::RBig;
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLIRASolver(LIRASolver);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSolverConfig(SolverConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExModel(Model);

/// The outcome of a solve: a model (opaque; the `sat` path, which carries no claim), an
/// infeasible system (the basis keeps the conflict for `Basis::explain`), or a resource limit.
pub enum SolveOutcome {
    Feasible(Model),
    Infeasible,
    Unknown,
}

/// TRUSTED (T-A1): the basis of the solver's LRA solver (`LIRASolver::lra_solver`,
/// `LRASolver::basis`).
pub uninterp spec fn lira_basis(s: LIRASolver) -> Basis;

/// TRUSTED (T-A1): a solver around `b`, with `config` (`LRASolver::from_basis`, which indexes
/// the variable records in their order, and `LIRASolver::new`; neither touches the basis).
#[verifier::external_body]
pub fn lira_new(b: Basis, config: SolverConfig) -> (r: LIRASolver)
    ensures
        lira_basis(r) == b,
{
    LIRASolver::new(LRASolver::from_basis(b, ConvContext::new()), config)
}

/// TRUSTED (T-A1): the basis, borrowed.
#[verifier::external_body]
#[inline(always)]
pub fn lira_basis_ref(s: &LIRASolver) -> (r: &Basis)
    ensures
        *r == lira_basis(*s),
{
    s.lra_solver().basis()
}

/// TRUSTED (T-A1): the basis, borrowed mutably.
#[verifier::external_body]
#[inline(always)]
pub fn lira_basis_mut(s: &mut LIRASolver) -> (r: &mut Basis)
    ensures
        *r == lira_basis(*old(s)),
        lira_basis(*final(s)) == *final(r),
{
    s.lra_solver_mut().basis_mut()
}

/// TRUSTED (T-A2): the index of `x`'s record (`LRASolver::var_to_idx`). Promises nothing: the
/// basis checks that a record stands for what it is used for.
#[verifier::external_body]
#[inline(always)]
pub fn lra_index(s: &LIRASolver, x: Var) -> Option<usize> {
    s.lra_solver().index_of(&x)
}

/// TRUSTED (T-A2): the LRA solver's backtracking level. Promises nothing: a level only decides
/// when a bound is relaxed, and a bound's reason stays valid at every level.
#[verifier::external_body]
#[inline(always)]
pub fn lra_level(s: &LIRASolver) -> usize {
    s.lra_solver().backtrack_level()
}

/// TRUSTED (T-A2): a new backtracking level (`clear_unsat_state`, then
/// `set_bounds_backtrack`), returning the old one. Neither touches the basis.
#[verifier::external_body]
#[inline(always)]
pub fn lra_new_level(s: &mut LIRASolver) -> (r: usize)
    ensures
        lira_basis(*final(s)) == lira_basis(*old(s)),
{
    let lra = s.lra_solver_mut();
    lra.clear_unsat_state();
    lra.set_bounds_backtrack()
}

/// TRUSTED (T-A2): `LRASolver::clear_unsat_state`, which does not touch the basis.
#[verifier::external_body]
#[inline(always)]
pub fn lra_clear_unsat(s: &mut LIRASolver)
    ensures
        lira_basis(*final(s)) == lira_basis(*old(s)),
{
    s.lra_solver_mut().clear_unsat_state()
}

/// TRUSTED (T-A2): `LRASolver::ensure_var`, which adds a record for `v` with `Basis::add_col`
/// if there is none.
#[verifier::external_body]
#[inline(always)]
pub fn lra_ensure_var(s: &mut LIRASolver, v: Var) -> (r: SolverResult<()>)
    requires
        lira_basis(*old(s)).inv(),
    ensures
        lira_basis(*final(s)).inv(),
        lira_basis(*final(s)).defs() == lira_basis(*old(s)).defs(),
        lira_basis(*final(s)).claims_kept(&lira_basis(*old(s))),
{
    s.lra_solver_mut().ensure_var(v)
}

/// TRUSTED (T-A2): `LRASolver::add_relation`: `ensure_var` for each term (`Basis::add_col`),
/// then the row `slack = Σ terms` (`Basis::add_row`). The relation's kind and constant are not
/// read.
#[verifier::external_body]
#[inline(always)]
pub fn lra_add_relation(s: &mut LIRASolver, rel: Rel<RBig>, slack: Var) -> (r: SolverResult<()>)
    requires
        lira_basis(*old(s)).inv(),
    ensures
        lira_basis(*final(s)).inv(),
        lira_basis(*final(s)).claims_kept(&lira_basis(*old(s))),
        r is Ok ==> lira_basis(*final(s)).defs() == lira_basis(*old(s)).defs().push((slack, mons_view(rel.terms@))),
        r is Err ==> lira_basis(*final(s)).defs() == lira_basis(*old(s)).defs(),
{
    s.lra_solver_mut().add_relation(rel, slack)
}

/// TRUSTED (T-A2): the full check (`LIRASolver::solve`: the unit cube test, the rational
/// relaxation, rounding, branch-and-bound). It changes the basis only through methods that keep
/// its invariant, its definitions and its claims.
#[verifier::external_body]
pub fn lira_solve(s: &mut LIRASolver) -> (r: SolverResult<SolveOutcome>)
    requires
        lira_basis(*old(s)).inv(),
    ensures
        lira_basis(*final(s)).inv(),
        lira_basis(*final(s)).defs() == lira_basis(*old(s)).defs(),
        lira_basis(*final(s)).claims_kept(&lira_basis(*old(s))),
{
    Ok(outcome(s.solve()?.decision))
}

/// TRUSTED (T-A2): the partial check, the rational relaxation only (`LRASolver::solve`), at the
/// root of the branch-and-bound search: an error if a search is open. As for [`lira_solve`].
#[verifier::external_body]
pub fn lra_partial_solve(s: &mut LIRASolver) -> (r: SolverResult<SolveOutcome>)
    requires
        lira_basis(*old(s)).inv(),
    ensures
        lira_basis(*final(s)).inv(),
        lira_basis(*final(s)).defs() == lira_basis(*old(s)).defs(),
        lira_basis(*final(s)).claims_kept(&lira_basis(*old(s))),
{
    let lra = s.lra_solver_mut();
    if lra.branch_depth() != 0 {
        return Err(SolverError("partial check: a branch-and-bound search is open".to_string()));
    }
    lra.clear_unsat_state();
    Ok(outcome(lra.solve()?.decision))
}

} // verus!

/// A model of the rational relaxation or of branch-and-bound.
#[derive(Debug)]
pub struct Model(pub Assignment<Var>);

fn outcome(d: SolverDecision) -> SolveOutcome {
    match d {
        SolverDecision::FEASIBLE(a) => SolveOutcome::Feasible(Model(a)),
        SolverDecision::INFEASIBLE(_) => SolveOutcome::Infeasible,
        SolverDecision::UNKNOWN => SolveOutcome::Unknown,
    }
}
