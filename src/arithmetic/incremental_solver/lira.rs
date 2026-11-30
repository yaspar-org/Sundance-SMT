// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Internal-solver implementation of [`IncrementalArithSolver`].
//!
//! A persistent [`LIRASolver`](crate::arithmetic::lia::lira_solver::LIRASolver) kept in sync with the SAT trail via decision-level push and
//! backtrack, with constraints tracked by SAT literal so they can be cited in an unsat core. It
//! is the internal-solver analogue of [`crate::arithmetic::incremental_solver`]'s Z3 backend.
//!
//! How it maps onto the incremental [`LRASolver`]
//!
//! [`LRASolver`]: crate::arithmetic::lia::lra_solver::LRASolver
//!
//! - Each [`VarId`] denotes an affine form over internal [`Var`](crate::arithmetic::lia::variables::Var)s. A free variable is a fresh
//!   internal var; a variable registered with a definition *is* its (substituted) definition.
//!   Definitions therefore add no rows or bounds and hold at every decision level. This matters
//!   because [`crate::arithmetic::incremental_solver::translation::ArithTranslator`] registers a
//!   term's `VarId` once and never re-registers it after a backtrack.
//! - A pushed constraint `Σ aᵢ xᵢ ⋈ c` is normalized and tightened to the integer grid
//!   (`Rel::normalize`, `Rel::tighten_integral`), giving a canonical linear form
//!   `Σ a'ᵢ xᵢ` (sorted, coprime, leading coefficient positive) and bound(s). A single-variable
//!   form `x` is bounded directly; otherwise the form's slack row is looked up in a cache and
//!   created (via `LRASolver::add_relation`) only on first use, so re-asserting an atom, its
//!   negation, or the same form with another constant shares one row. The tableau grows with the
//!   number of distinct forms, not the number of pushes; on backtrack the bound trail relaxes the
//!   bounds and the rows stay.
//! - Every bound carries its *reason*: the literal whose constraint it came from (with the
//!   relation, as ghost state), or "permanent" for a definitional bound. The bound and its reason
//!   live together in the verified basis (`verified/basis.rs`), which also keeps the bound trail,
//!   so backtracking restores both at once. Conflict clauses are built by verified code from the
//!   reasons (`Basis::explain`, `Basis::assert_rel`). A bound that crosses the opposite one is
//!   never asserted; it is recorded as a pending conflict and reported by the next check.
//! - The state, and its push, backtrack and check paths, are verified
//!   (`verified/lira_state.rs`): every conflict is a `Refutation` whose cited relations are the
//!   relations the forms built for the cited literals' constraints, whose permanent relations are
//!   quotient rows', and whose definitions' slacks are slacks. The translator turns it into a
//!   valid clause (`ArithTranslator::check_backend`).
//! - Decision levels are tracked by capturing an `LRASolver::set_bounds_backtrack` token at each
//!   level boundary and replaying it (`Basis::relax_above`). A SAT backtrack only
//!   relaxes bounds and keeps the current assignment, which still satisfies the simplex
//!   invariants; restoring a snapshot instead would recompute every basic variable on every
//!   backtrack.
//! - **`div`/`mod` by a nonzero constant** (resolved from the denominator's affine form):
//!   `div(a, n)` is a quotient var `q`, shared per `(a, n)`, constrained by the single row
//!   `0 ≤ a − n·q ≤ |n| − 1`; `mod(a, n) = a − n·q`. That row is definitional, so its bounds are
//!   *permanent*: they cite no literal and are re-asserted whenever a backtrack relaxes them.
//! - **`div`/`mod` by anything else** (a variable, an uninterpreted term, or zero) is an opaque
//!   integer var, shared per `(a, b)`, with no constraints: the solver knows less about it, which
//!   is sound for conflicts, and the egraph still equates it with congruent terms. This mirrors
//!   how the translation layer treats non-linear products. From then on the solver is not exact
//!   ([`IncrementalArithSolver::is_exact`]): a model it accepts may give the term a value that
//!   is not the quotient.
//! - **Integer reasoning is enforced** via the `LIRASolver`'s branch-and-bound;
//!   [`IncrementalArithSolver::check_partial_trail`] only checks the rational relaxation, which is
//!   sound for conflicts.

use crate::arithmetic::incremental_solver::{
    ArithCheckResult, ArithConstraint, ArithExpr, IncrementalArithSolver, PartialCheckResult, VarId,
};
use crate::arithmetic::lia::config::SolverConfig;
use crate::arithmetic::lia::solver_result::SolverResult;
use crate::debug_println;
pub use crate::verified::lira_state::LiraIncrementalState;
#[cfg(test)]
use crate::verified::lira_state::PARTIAL_CHECK_ASSERTION_BATCH;
use crate::verified::lira_state::{LiraCheck, LiraPartial};

// The state and its push, backtrack and check paths are verified (`verified/lira_state.rs`):
// every conflict is a `Refutation` whose claims are the forms' (`ref_ok`). These are the
// unverified entry points the `IncrementalArithSolver` trait and the unit tests use.
impl LiraIncrementalState {
    /// Create a fresh incremental solver with the default [`SolverConfig`].
    pub fn new() -> Self {
        Self::with_config(SolverConfig::default())
    }

    /// Register a fresh integer variable; see [`IncrementalArithSolver::register_var`]. Errors if
    /// `definition` refers to an unregistered variable.
    pub fn try_register_var(
        &mut self,
        definition: Option<ArithExpr>,
        report_in_model: bool,
    ) -> SolverResult<VarId> {
        self.register_var(definition, report_in_model)
    }

    /// Push a constraint tracked by SAT literal `lit`; see
    /// [`IncrementalArithSolver::push_constraint`]. Errors if either side refers to an
    /// unregistered variable.
    pub fn try_push_constraint(
        &mut self,
        constraint: ArithConstraint,
        lit: i32,
    ) -> SolverResult<()> {
        self.push_constraint(&constraint, lit)
    }

    /// Check all currently-pushed constraints; see [`IncrementalArithSolver::check`].
    ///
    /// Variables that are unconstrained (never referenced by any row) default to `0`.
    pub fn try_check(&mut self) -> SolverResult<ArithCheckResult> {
        Ok(match self.check()? {
            LiraCheck::Sat(model) => ArithCheckResult::Sat(self.model_buckets(&model)),
            LiraCheck::Unsat(conflict) => {
                debug_println!(21, 0, "[lira-inc] UNSAT core={:?}", conflict.clause());
                ArithCheckResult::Unsat(conflict.clause().clone())
            }
            LiraCheck::Unknown => ArithCheckResult::Unknown,
        })
    }

    /// Check the rational relaxation only; see [`IncrementalArithSolver::check_partial_trail`].
    pub fn try_check_partial_trail(&mut self) -> SolverResult<PartialCheckResult> {
        Ok(match self.check_partial()? {
            LiraPartial::Unchanged => PartialCheckResult::Unchanged,
            LiraPartial::Sat => PartialCheckResult::Sat,
            LiraPartial::Unsat(conflict) => PartialCheckResult::Unsat(conflict.clause().clone()),
        })
    }
}

impl Default for LiraIncrementalState {
    fn default() -> Self {
        Self::new()
    }
}

// The trait is how the unit tests drive the backend; the solver's translator calls the verified
// methods directly (`verified/translation.rs`).
impl IncrementalArithSolver for LiraIncrementalState {
    fn register_var(&mut self, definition: Option<ArithExpr>, report_in_model: bool) -> VarId {
        self.try_register_var(definition, report_in_model)
            .unwrap_or_else(|e| panic!("lira-inc: register_var failed: {}", e.0))
    }

    fn mark_model_var(&mut self, var: VarId) {
        LiraIncrementalState::mark_model_var(self, var)
    }

    fn notify_new_decision_level(&mut self) {
        LiraIncrementalState::notify_new_decision_level(self)
    }

    fn notify_backtrack(&mut self, level: usize) {
        LiraIncrementalState::notify_backtrack(self, level)
    }

    fn push_constraint(&mut self, constraint: ArithConstraint, lit: i32) {
        self.try_push_constraint(constraint, lit)
            .unwrap_or_else(|e| panic!("lira-inc: push_constraint failed: {}", e.0))
    }

    fn push_equality(&mut self, a: VarId, b: VarId, lit: i32) {
        IncrementalArithSolver::push_constraint(
            self,
            ArithConstraint::Eq(ArithExpr::var(a), ArithExpr::var(b)),
            lit,
        )
    }

    fn check(&mut self) -> ArithCheckResult {
        self.try_check()
            .unwrap_or_else(|e| panic!("lira-inc: check failed: {}", e.0))
    }

    fn check_partial_trail(&mut self) -> PartialCheckResult {
        self.try_check_partial_trail()
            .unwrap_or_else(|e| panic!("lira-inc: partial check failed: {}", e.0))
    }

    fn is_exact(&self) -> bool {
        LiraIncrementalState::is_exact(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arithmetic::lia::solver_result::BoundSide;
    use crate::arithmetic::lia::variables::Var;
    use crate::utils::DeterministicHashSet;
    use dashu::integer::IBig;

    /// Helper: linear expr `coeff * var`.
    fn term(var: VarId, coeff: i32) -> ArithExpr {
        ArithExpr::linear(vec![(var, IBig::from(coeff))], IBig::from(0))
    }

    /// Helper: `coeff * div(a, b)`.
    fn div_term(a: VarId, b: VarId, coeff: i32) -> ArithExpr {
        ArithExpr {
            terms: vec![],
            constant: IBig::from(0),
            divs: vec![(a, b, IBig::from(coeff))],
            mods: vec![],
        }
    }

    /// Helper: `coeff * mod(a, b)`.
    fn mod_term(a: VarId, b: VarId, coeff: i32) -> ArithExpr {
        ArithExpr {
            terms: vec![],
            constant: IBig::from(0),
            divs: vec![],
            mods: vec![(a, b, IBig::from(coeff))],
        }
    }

    /// Register a hidden variable defined as the constant `c` (usable as a divisor).
    fn const_var(s: &mut LiraIncrementalState, c: i32) -> VarId {
        s.try_register_var(Some(ArithExpr::constant(c)), false)
            .unwrap()
    }

    fn is_sat(r: &ArithCheckResult) -> bool {
        matches!(r, ArithCheckResult::Sat(_))
    }

    #[test]
    fn empty_system_is_sat() {
        let mut s = LiraIncrementalState::new();
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn single_feasible_constraint() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        // x <= 5
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(5)), 10)
            .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn conflicting_constraints_are_unsat_with_core() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        // x >= 5 (encoded as 5 <= x), lit 10
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(5), term(x, 1)), 10)
            .unwrap();
        // x <= 1, lit 20
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(1)), 20)
            .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Unsat(core) => {
                // Both tracking lits (negated) should appear in the conflict clause.
                assert!(core.contains(&-10), "core {core:?} missing -10");
                assert!(core.contains(&-20), "core {core:?} missing -20");
            }
            _ => panic!("expected UNSAT"),
        }
    }

    #[test]
    fn backtrack_recovers_from_conflict() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        // Level 0: x >= 5.
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(5), term(x, 1)), 10)
            .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));

        // Level 1: add x <= 1, making the system infeasible.
        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(1)), 20)
            .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));

        // Backtrack to level 0: the x <= 1 bound is relaxed and the system is feasible.
        s.notify_backtrack(0);
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(buckets) => {
                // Verify the popped x <= 1 bound is actually gone: only x >= 5 remains, so x's
                // model value must be >= 5 (i.e. strictly above the relaxed upper bound of 1).
                let x_val = buckets
                    .iter()
                    .find(|(_, vars)| vars.contains(&x))
                    .map(|(val, _)| val.clone())
                    .expect("x should appear in the model");
                assert!(
                    x_val >= IBig::from(5),
                    "x = {x_val} should be >= 5 with the x <= 1 bound relaxed"
                );
            }
            _ => panic!("expected SAT after backtrack"),
        }
    }

    #[test]
    fn assert_backtrack_reassert_constraint() {
        // C: x >= 5 (encoded as 5 <= x). D: x <= 1. C alone is feasible; C && D is not.
        // Exercises assert → backtrack → assert-again of the same constraint D.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();

        // Assert C at level 0; feasible on its own.
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(5), term(x, 1)), 10)
            .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));

        // Push a decision level, assert D; C && D is infeasible.
        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(1)), 20)
            .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));

        // Backtrack to where only C is asserted; D's bound is relaxed, so feasible again.
        s.notify_backtrack(0);
        assert!(is_sat(&s.try_check().unwrap()));

        // Assert D again: re-asserting the previously-backtracked constraint must once
        // more render the system infeasible.
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(1)), 20)
            .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
    }

    #[test]
    fn definition_is_enforced_in_model() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        // y := x + 3
        let y = s
            .try_register_var(
                Some(ArithExpr::linear(vec![(x, IBig::from(1))], IBig::from(3))),
                true,
            )
            .unwrap();
        // Pin x == 4, so y must be 7.
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(4)), 10)
            .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(buckets) => {
                // x is 4, y is 7.
                assert!(buckets.get(&IBig::from(4)).unwrap().contains(&x));
                assert!(buckets.get(&IBig::from(7)).unwrap().contains(&y));
            }
            _ => panic!("expected SAT"),
        }
    }

    #[test]
    fn equality_constraint_ties_two_vars() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let y = s.try_register_var(None, true).unwrap();
        // x == y (via push_equality), and x == 9.
        s.push_equality(x, y, 10);
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(9)), 20)
            .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(buckets) => {
                let nine = buckets.get(&IBig::from(9)).unwrap();
                assert!(nine.contains(&x) && nine.contains(&y));
            }
            _ => panic!("expected SAT"),
        }
    }

    #[test]
    fn strict_inequality_conflict() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        // x < 3 and x > 3 (encoded as 3 < x): infeasible.
        s.try_push_constraint(ArithConstraint::Lt(term(x, 1), ArithExpr::constant(3)), 10)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Lt(ArithExpr::constant(3), term(x, 1)), 20)
            .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
    }

    #[test]
    fn model_only_reports_marked_vars() {
        let mut s = LiraIncrementalState::new();
        let reported = s.try_register_var(None, true).unwrap();
        let hidden = s.try_register_var(None, false).unwrap();
        s.try_push_constraint(
            ArithConstraint::Eq(term(reported, 1), ArithExpr::constant(1)),
            10,
        )
        .unwrap();
        s.try_push_constraint(
            ArithConstraint::Eq(term(hidden, 1), ArithExpr::constant(2)),
            20,
        )
        .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(buckets) => {
                let all_reported: DeterministicHashSet<VarId> =
                    buckets.values().flatten().copied().collect();
                assert!(all_reported.contains(&reported));
                assert!(!all_reported.contains(&hidden));
            }
            _ => panic!("expected SAT"),
        }
        // mark_model_var makes the hidden var appear.
        s.mark_model_var(hidden);
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(buckets) => {
                assert!(buckets.get(&IBig::from(2)).unwrap().contains(&hidden));
            }
            _ => panic!("expected SAT"),
        }
    }

    #[test]
    fn nested_levels_backtrack_partially() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        // L0: x >= 0.
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(0), term(x, 1)), 10)
            .unwrap();
        // L1: x <= 10.
        s.notify_new_decision_level();
        s.try_push_constraint(
            ArithConstraint::Leq(term(x, 1), ArithExpr::constant(10)),
            20,
        )
        .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));
        // L2: x <= -1, contradicts x >= 0.
        s.notify_new_decision_level();
        s.try_push_constraint(
            ArithConstraint::Leq(term(x, 1), ArithExpr::constant(-1)),
            30,
        )
        .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
        // Backtrack to L1: x <= -1 relaxed, but x <= 10 still active. Feasible.
        s.notify_backtrack(1);
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn integrality_is_enforced() {
        // `3x >= 1 && 3x <= 2` pins x to [1/3, 2/3]: the rational relaxation is feasible but
        // there is no integer in that interval, so the LIRA solver must report UNSAT. A pure
        // LRA frontend would (unsoundly) report SAT here.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        // 3x >= 1, encoded as 1 <= 3x.
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(1), term(x, 3)), 10)
            .unwrap();
        // 3x <= 2.
        s.try_push_constraint(ArithConstraint::Leq(term(x, 3), ArithExpr::constant(2)), 20)
            .unwrap();
        assert!(
            matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)),
            "x in [1/3, 2/3] has no integer solution; branch-and-bound must report UNSAT"
        );
    }

    #[test]
    fn div_floor_semantics_sat() {
        // x = 3, div(x, 2) = 1: floor(3/2) = 1 holds under Euclidean division.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let two = const_var(&mut s, 2);
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(3)), 10)
            .unwrap();
        s.try_push_constraint(
            ArithConstraint::Eq(div_term(x, two, 1), ArithExpr::constant(1)),
            20,
        )
        .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn div_constant_numerator_floor_sat() {
        // r = div(7, 2), r = 3: Euclidean 7 = 2*3 + 1.
        let mut s = LiraIncrementalState::new();
        let seven = const_var(&mut s, 7);
        let two = const_var(&mut s, 2);
        let r = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(r, 1), div_term(seven, two, 1)), 10)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(r, 1), ArithExpr::constant(3)), 20)
            .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn div_wrong_quotient_unsat() {
        // r = div(7, 2), r = 4: 2*4 = 8 > 7 violates the remainder bound.
        let mut s = LiraIncrementalState::new();
        let seven = const_var(&mut s, 7);
        let two = const_var(&mut s, 2);
        let r = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(r, 1), div_term(seven, two, 1)), 10)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(r, 1), ArithExpr::constant(4)), 20)
            .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
    }

    #[test]
    fn div_negative_numerator_floors() {
        // div(-1, 2) = -1 under Euclidean semantics (-1 = 2*(-1) + 1).
        let mut s = LiraIncrementalState::new();
        let neg1 = const_var(&mut s, -1);
        let two = const_var(&mut s, 2);
        let r = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(r, 1), div_term(neg1, two, 1)), 10)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(r, 1), ArithExpr::constant(-1)), 20)
            .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn div_negative_denominator_floors() {
        // div(9, -2) = -4 under Euclidean semantics (9 = (-2)*(-4) + 1).
        let mut s = LiraIncrementalState::new();
        let nine = const_var(&mut s, 9);
        let neg2 = const_var(&mut s, -2);
        let r = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(r, 1), div_term(nine, neg2, 1)), 10)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(r, 1), ArithExpr::constant(-4)), 20)
            .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn mod_matches_euclidean_remainder() {
        // x = 7, mod(x, 3) = 1 (7 = 3*2 + 1).
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let three = const_var(&mut s, 3);
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(7)), 10)
            .unwrap();
        s.try_push_constraint(
            ArithConstraint::Eq(mod_term(x, three, 1), ArithExpr::constant(1)),
            20,
        )
        .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn mod_out_of_range_unsat() {
        // mod(x, 3) = 5 exceeds the remainder bound (0 <= r <= 2), infeasible even over the reals.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let three = const_var(&mut s, 3);
        s.try_push_constraint(
            ArithConstraint::Eq(mod_term(x, three, 1), ArithExpr::constant(5)),
            10,
        )
        .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
    }

    #[test]
    fn mod_lra_does_not_over_approximate_integrality() {
        // x = 7, mod(x, 3) = 2 has no integer solution (7 mod 3 = 1), but the real quotient
        // q = 5/3 satisfies the Euclidean rows, so the LIRA frontend reports Unsat.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let three = const_var(&mut s, 3);
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(7)), 10)
            .unwrap();
        s.try_push_constraint(
            ArithConstraint::Eq(mod_term(x, three, 1), ArithExpr::constant(2)),
            20,
        )
        .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
    }

    #[test]
    fn div_constraint_backtracks() {
        // L0: div(x, 2) = 5 forces 10 <= x <= 11. L1: x <= 3 conflicts; backtrack recovers.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let two = const_var(&mut s, 2);
        s.try_push_constraint(
            ArithConstraint::Eq(div_term(x, two, 1), ArithExpr::constant(5)),
            10,
        )
        .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));

        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(3)), 20)
            .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));

        s.notify_backtrack(0);
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn non_constant_divisor_is_opaque() {
        // div(x, d) and mod(x, d) with a free d are opaque vars: each is shared by every
        // occurrence, so div(x, d) <= 0 and div(x, d) >= 1 conflict, but div(x, d) and mod(x, d)
        // are unrelated.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let d = s.try_register_var(None, false).unwrap(); // no constant definition
        let q = s.try_register_var(Some(div_term(x, d, 1)), true).unwrap();
        s.try_push_constraint(
            ArithConstraint::Leq(div_term(x, d, 1), ArithExpr::constant(0)),
            10,
        )
        .unwrap();
        s.try_push_constraint(
            ArithConstraint::Leq(ArithExpr::constant(7), mod_term(x, d, 1)),
            20,
        )
        .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(buckets) => {
                let q_val = buckets
                    .iter()
                    .find(|(_, vars)| vars.contains(&q))
                    .map(|(v, _)| v.clone())
                    .expect("q in model");
                assert!(q_val <= IBig::ZERO, "div(x, d) = {q_val} should be <= 0");
            }
            r => panic!("expected SAT, got {r:?}"),
        }
        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(1), term(q, 1)), 30)
            .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Unsat(core) => {
                assert!(core.contains(&-10) && core.contains(&-30), "core {core:?}");
                assert!(
                    !core.contains(&-20),
                    "mod(x, d) is unrelated: core {core:?}"
                );
            }
            r => panic!("expected UNSAT, got {r:?}"),
        }
    }

    #[test]
    fn opaque_div_mod_makes_the_solver_inexact() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let three = const_var(&mut s, 3);
        s.try_register_var(Some(div_term(x, three, 1)), true)
            .unwrap();
        assert!(s.is_exact(), "div by a constant is interpreted");
        let d = s.try_register_var(None, false).unwrap();
        s.try_register_var(Some(mod_term(x, d, 1)), true).unwrap();
        assert!(!s.is_exact(), "mod by a variable is opaque");
    }

    #[test]
    fn zero_divisor_is_opaque() {
        // SMT-LIB leaves div/mod by zero unspecified, so they are opaque too.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let zero = const_var(&mut s, 0);
        s.try_push_constraint(
            ArithConstraint::Eq(div_term(x, zero, 1), ArithExpr::constant(5)),
            10,
        )
        .unwrap();
        s.try_push_constraint(
            ArithConstraint::Eq(mod_term(x, zero, 1), ArithExpr::constant(-3)),
            20,
        )
        .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn unregistered_divisor_is_an_error() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        assert!(
            s.try_push_constraint(
                ArithConstraint::Leq(div_term(x, 99, 1), ArithExpr::constant(0)),
                10
            )
            .is_err()
        );
    }

    #[test]
    fn constant_divisor_registered_above_backtrack_survives() {
        // A constant registered at level 1 is a substituted definition, not a relaxable row, so
        // it stays usable as a divisor after backtracking below the level it was registered at.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();

        s.notify_new_decision_level();
        let two = const_var(&mut s, 2);
        s.try_push_constraint(
            ArithConstraint::Eq(div_term(x, two, 1), ArithExpr::constant(5)),
            10,
        )
        .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));

        s.notify_backtrack(0);
        s.try_push_constraint(
            ArithConstraint::Eq(div_term(x, two, 1), ArithExpr::constant(5)),
            20,
        )
        .unwrap();
        // div(x, 2) = 5 still forces 10 <= x <= 11.
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(9)), 30)
            .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
    }

    #[test]
    fn euclidean_row_survives_backtrack() {
        // The quotient for div(x, 2) is created at level 1. Its Euclidean row is definitional, so
        // after backtracking to level 0 the shared quotient must still satisfy it: with x = 7,
        // div(x, 2) = 4 is infeasible. (Were the row relaxed, q would be free and this SAT.)
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let two = const_var(&mut s, 2);

        s.notify_new_decision_level();
        s.try_push_constraint(
            ArithConstraint::Eq(div_term(x, two, 1), ArithExpr::constant(5)),
            10,
        )
        .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));

        s.notify_backtrack(0);
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(7)), 20)
            .unwrap();
        s.try_push_constraint(
            ArithConstraint::Eq(div_term(x, two, 1), ArithExpr::constant(4)),
            30,
        )
        .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Unsat(core) => {
                // The definitional row cites nothing; only the two constraints do.
                assert!(core.contains(&-20) && core.contains(&-30), "core {core:?}");
                assert!(
                    !core.contains(&-10),
                    "core {core:?} cites a relaxed constraint"
                );
            }
            r => panic!("expected UNSAT, got {r:?}"),
        }
    }

    #[test]
    fn constant_divisor_at_level_zero_survives_backtrack() {
        // A constant registered at level 0 stays valid as a divisor across backtracking.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let two = const_var(&mut s, 2);

        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(3)), 10)
            .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));

        // Backtrack to level 0: `two` was registered at level 0, so it survives and can
        // still serve as a divisor.
        s.notify_backtrack(0);
        s.try_push_constraint(
            ArithConstraint::Eq(div_term(x, two, 1), ArithExpr::constant(1)),
            20,
        )
        .unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(3)), 30)
            .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn definition_at_level_zero_survives_backtrack() {
        // y := x + 3 registered at level 0. A level-1 assert of x is relaxed on backtrack,
        // but the definition equality persists (asserted at level 0), so re-pinning x
        // after backtracking still forces y = x + 3.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let y = s
            .try_register_var(
                Some(ArithExpr::linear(vec![(x, IBig::from(1))], IBig::from(3))),
                true,
            )
            .unwrap();

        // Level 1: x == 4 ⇒ y == 7.
        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(4)), 10)
            .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(b) => {
                assert!(b.get(&IBig::from(4)).unwrap().contains(&x));
                assert!(b.get(&IBig::from(7)).unwrap().contains(&y));
            }
            _ => panic!("expected SAT"),
        }

        // Backtrack to level 0: x == 4 relaxed, but y := x + 3 still holds. Re-assert
        // x == 100 ⇒ y == 103.
        s.notify_backtrack(0);
        s.try_push_constraint(
            ArithConstraint::Eq(term(x, 1), ArithExpr::constant(100)),
            20,
        )
        .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(b) => {
                assert!(b.get(&IBig::from(100)).unwrap().contains(&x));
                assert!(b.get(&IBig::from(103)).unwrap().contains(&y));
            }
            _ => panic!("expected SAT"),
        }
    }

    #[test]
    fn definition_above_backtrack_level_persists() {
        // A definition registered above the backtrack target is substituted, so it holds at every
        // level: the translator never re-registers a VarId after backtracking.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(4)), 10)
            .unwrap();

        // Level 1: introduce y := x + 3 ⇒ y == 7.
        s.notify_new_decision_level();
        let y = s
            .try_register_var(
                Some(ArithExpr::linear(vec![(x, IBig::from(1))], IBig::from(3))),
                true,
            )
            .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(b) => assert!(b.get(&IBig::from(7)).unwrap().contains(&y)),
            _ => panic!("expected SAT"),
        }

        // Backtrack to level 0: y is still x + 3, so y == 0 conflicts with x == 4.
        s.notify_backtrack(0);
        s.try_push_constraint(ArithConstraint::Eq(term(y, 1), ArithExpr::constant(0)), 20)
            .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
    }

    #[test]
    fn reasserted_definition_recouples_variable() {
        // Full cycle: def → solve → backtrack → solve → assert the (redundant) defining
        // equality explicitly → solve. The definition survives the backtrack throughout.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(4)), 10)
            .unwrap();

        // Level 1: y := x + 3 ⇒ y == 7.
        s.notify_new_decision_level();
        let y = s
            .try_register_var(
                Some(ArithExpr::linear(vec![(x, IBig::from(1))], IBig::from(3))),
                true,
            )
            .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));

        // Backtrack to level 0: y's definition persists.
        s.notify_backtrack(0);
        assert!(is_sat(&s.try_check().unwrap()));

        // Assert y == x + 3 explicitly. With x == 4 still active this forces y == 7; pinning
        // y == 0 must conflict.
        s.notify_new_decision_level();
        s.try_push_constraint(
            ArithConstraint::Eq(
                term(y, 1),
                ArithExpr::linear(vec![(x, IBig::from(1))], IBig::from(3)),
            ),
            20,
        )
        .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(b) => assert!(b.get(&IBig::from(7)).unwrap().contains(&y)),
            _ => panic!("expected SAT with y == x + 3"),
        }

        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Eq(term(y, 1), ArithExpr::constant(0)), 30)
            .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
    }

    #[test]
    fn unregistered_var_is_rejected() {
        let mut s = LiraIncrementalState::new();
        // VarId 99 was never registered.
        assert!(
            s.try_push_constraint(
                ArithConstraint::Leq(term(99, 1), ArithExpr::constant(0)),
                10
            )
            .is_err()
        );
    }

    #[test]
    fn trivial_constraints() {
        // Constraints whose variables cancel are decided by their constant: x <= x + 1 holds
        // (no row), x == x + 1 is UNSAT citing only its own lit.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let x_plus_1 = ArithExpr::linear(vec![(x, IBig::from(1))], IBig::from(1));
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), x_plus_1.clone()), 10)
            .unwrap();
        assert!(is_sat(&s.try_check().unwrap()));
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), x_plus_1), 20)
            .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Unsat(core) => assert_eq!(core, vec![-20]),
            r => panic!("expected UNSAT, got {r:?}"),
        }
    }

    #[test]
    fn aliased_definition_equality_is_trivial() {
        // y := x substitutes to the same internal var, so x == y has no variables left.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let y = s.try_register_var(Some(term(x, 1)), true).unwrap();
        s.push_equality(x, y, 10);
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), ArithExpr::constant(3)), 20)
            .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Sat(b) => {
                let three = b.get(&IBig::from(3)).unwrap();
                assert!(three.contains(&x) && three.contains(&y));
            }
            r => panic!("expected SAT, got {r:?}"),
        }
    }

    #[test]
    fn repushed_active_lit_is_noop_and_repushable_after_backtrack() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(5), term(x, 1)), 10)
            .unwrap();
        s.notify_new_decision_level();
        let le1 = ArithConstraint::Leq(term(x, 1), ArithExpr::constant(1));
        s.try_push_constraint(le1.clone(), 20).unwrap();
        // Re-pushing the active lit 20 must not add another row.
        s.try_push_constraint(le1.clone(), 20).unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
        s.notify_backtrack(0);
        assert!(is_sat(&s.try_check().unwrap()));
        // After backtrack, lit 20 is inactive and pushing it again re-asserts it.
        s.try_push_constraint(le1, 20).unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
    }

    #[test]
    fn partial_check_is_batched_and_finds_relaxation_conflicts() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let y = s.try_register_var(None, true).unwrap();
        let sum = ArithExpr::linear(vec![(x, IBig::from(1)), (y, IBig::from(1))], IBig::ZERO);
        // x + y >= 5, x <= 1, y <= 1: infeasible already over the reals, but only via simplex.
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(5), sum), 1)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(1)), 2)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Leq(term(y, 1), ArithExpr::constant(1)), 3)
            .unwrap();
        // Below the batch threshold the check is skipped.
        assert!(matches!(
            s.try_check_partial_trail().unwrap(),
            PartialCheckResult::Unchanged
        ));
        // Pad with redundant constraints up to the threshold.
        for lit in 4..=(PARTIAL_CHECK_ASSERTION_BATCH as i32) {
            s.try_push_constraint(
                ArithConstraint::Leq(term(x, 1), ArithExpr::constant(100 + lit)),
                lit,
            )
            .unwrap();
        }
        match s.try_check_partial_trail().unwrap() {
            PartialCheckResult::Unsat(mut core) => {
                core.sort();
                assert_eq!(core, vec![-3, -2, -1]);
            }
            r => panic!("expected partial UNSAT, got {r:?}"),
        }
    }

    #[test]
    fn partial_and_full_checks_explain_the_same_conflict() {
        // A conflict of the rational relaxation: the partial check and the full check that
        // follows both explain the root conflict the basis keeps, so they give the same clause.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let y = s.try_register_var(None, true).unwrap();
        let sum = ArithExpr::linear(vec![(x, IBig::from(1)), (y, IBig::from(1))], IBig::ZERO);
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(5), sum), 1)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(1)), 2)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Leq(term(y, 1), ArithExpr::constant(1)), 3)
            .unwrap();
        s.test_set_pending_partial(PARTIAL_CHECK_ASSERTION_BATCH);
        let partial = match s.try_check_partial_trail().unwrap() {
            PartialCheckResult::Unsat(core) => core,
            r => panic!("expected partial UNSAT, got {r:?}"),
        };
        let full = match s.try_check().unwrap() {
            ArithCheckResult::Unsat(core) => core,
            r => panic!("expected UNSAT, got {r:?}"),
        };
        assert_eq!(partial, vec![-3, -2, -1]);
        assert_eq!(partial, full);
    }

    #[test]
    fn crossing_bounds_conflict_immediately() {
        // x >= 5 then x <= 1 are direct bounds on x; the second crosses the first and is reported
        // by the next (even partial, unbatched) check, citing exactly the two literals.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(5), term(x, 1)), 1)
            .unwrap();
        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(1)), 2)
            .unwrap();
        match s.try_check_partial_trail().unwrap() {
            PartialCheckResult::Unsat(mut core) => {
                core.sort();
                assert_eq!(core, vec![-2, -1]);
            }
            r => panic!("expected partial UNSAT, got {r:?}"),
        }
        // Backtracking below the level it was found at clears the pending conflict.
        s.notify_backtrack(0);
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn pending_conflict_survives_backtrack_to_its_level() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(5), term(x, 1)), 1)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Leq(term(x, 1), ArithExpr::constant(1)), 2)
            .unwrap();
        s.notify_new_decision_level();
        s.notify_backtrack(1);
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unsat(_)));
        s.notify_backtrack(0);
        assert!(is_sat(&s.try_check().unwrap()));
    }

    #[test]
    fn shared_form_reuses_slack_and_tracks_tightest_lit() {
        // x + y <= 5 (lit 1) and 2x + 2y <= 7 (lit 2, i.e. x + y <= 3) share one slack. The
        // conflict with x + y >= 4 cites the tighter lit 2; after backtracking it away, the
        // responsible lit reverts to 1.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let y = s.try_register_var(None, true).unwrap();
        let sum =
            |k: i32| ArithExpr::linear(vec![(x, IBig::from(k)), (y, IBig::from(k))], IBig::ZERO);
        s.try_push_constraint(ArithConstraint::Leq(sum(1), ArithExpr::constant(5)), 1)
            .unwrap();
        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Leq(sum(2), ArithExpr::constant(7)), 2)
            .unwrap();
        assert_eq!(s.test_num_slacks(), 1);
        s.notify_new_decision_level();
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(4), sum(1)), 3)
            .unwrap();
        assert_eq!(
            s.test_num_slacks(),
            1,
            "opposite polarity must reuse the slack"
        );
        match s.try_check().unwrap() {
            ArithCheckResult::Unsat(mut core) => {
                core.sort();
                assert_eq!(core, vec![-3, -2]);
            }
            r => panic!("expected UNSAT, got {r:?}"),
        }
        s.notify_backtrack(1);
        s.notify_backtrack(0);
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(6), sum(1)), 4)
            .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Unsat(mut core) => {
                core.sort();
                assert_eq!(core, vec![-4, -1]);
            }
            r => panic!("expected UNSAT, got {r:?}"),
        }
    }

    #[test]
    fn single_var_constraints_add_no_rows() {
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        for (lit, c) in [(1, 10), (2, 7), (3, 9)] {
            s.try_push_constraint(
                ArithConstraint::Leq(term(x, 1), ArithExpr::constant(c)),
                lit,
            )
            .unwrap();
        }
        // 3x >= 4 tightens to x >= 2.
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(4), term(x, 3)), 4)
            .unwrap();
        assert_eq!(s.test_num_slacks(), 0);
        let lra = s.test_solver().lra_solver();
        assert_eq!(lra.bound_lit(&Var::int(2), BoundSide::Upper), Some(2));
        assert_eq!(lra.bound_lit(&Var::int(2), BoundSide::Lower), Some(4));
        assert!(is_sat(&s.try_check().unwrap()));
    }

    /// A test constraint `a·x + b·y ⋈ c` over two integer vars; `kind` 0/1/2 = `≤`/`<`/`=`.
    #[derive(Clone, Copy, Debug)]
    struct TestCon {
        a: i64,
        b: i64,
        kind: u8,
        c: i64,
    }

    impl TestCon {
        fn holds(&self, x: i64, y: i64) -> bool {
            let l = self.a * x + self.b * y;
            match self.kind {
                0 => l <= self.c,
                1 => l < self.c,
                _ => l == self.c,
            }
        }

        fn to_arith(self, x: VarId, y: VarId) -> ArithConstraint {
            let l = ArithExpr::linear(
                vec![(x, IBig::from(self.a)), (y, IBig::from(self.b))],
                IBig::ZERO,
            );
            let r = ArithExpr::constant(self.c);
            match self.kind {
                0 => ArithConstraint::Leq(l, r),
                1 => ArithConstraint::Lt(l, r),
                _ => ArithConstraint::Eq(l, r),
            }
        }
    }

    /// Whether the constraints have a common integer solution in `[-r, r]²`.
    fn brute_force_sat(cons: &[TestCon], r: i64) -> bool {
        (-r..=r).any(|x| (-r..=r).any(|y| cons.iter().all(|c| c.holds(x, y))))
    }

    #[test]
    fn randomized_verdicts_and_cores_match_brute_force() {
        // Deterministic LCG.
        let mut state: u64 = 0x2545_f491_4f6c_dd1d;
        let mut next = |n: u64| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % n
        };
        for _round in 0..300 {
            let mut s = LiraIncrementalState::new();
            let x = s.try_register_var(None, true).unwrap();
            let y = s.try_register_var(None, true).unwrap();
            // Box both vars to [-4, 4] with literals of their own (direct bounds) so
            // branch-and-bound terminates and must cite them.
            let mut cons: Vec<TestCon> = vec![
                TestCon {
                    a: 1,
                    b: 0,
                    kind: 0,
                    c: 4,
                },
                TestCon {
                    a: -1,
                    b: 0,
                    kind: 0,
                    c: 4,
                },
                TestCon {
                    a: 0,
                    b: 1,
                    kind: 0,
                    c: 4,
                },
                TestCon {
                    a: 0,
                    b: -1,
                    kind: 0,
                    c: 4,
                },
            ];
            // `active[l]`: indices into `cons` pushed at level `l` (lit = index + 1).
            let mut active: Vec<Vec<usize>> = vec![(0..4).collect()];
            for (i, con) in cons.iter().enumerate() {
                s.try_push_constraint(con.to_arith(x, y), i as i32 + 1)
                    .unwrap();
            }
            for _step in 0..12 {
                match next(10) {
                    0..=1 => {
                        s.notify_new_decision_level();
                        active.push(Vec::new());
                    }
                    2 if active.len() > 1 => {
                        let level = next(active.len() as u64 - 1) as usize;
                        s.notify_backtrack(level);
                        active.truncate(level + 1);
                    }
                    _ => {
                        let con = TestCon {
                            a: next(7) as i64 - 3,
                            b: next(7) as i64 - 3,
                            kind: next(3) as u8,
                            c: next(13) as i64 - 6,
                        };
                        cons.push(con);
                        let i = cons.len() - 1;
                        s.try_push_constraint(con.to_arith(x, y), i as i32 + 1)
                            .unwrap();
                        active.last_mut().unwrap().push(i);
                    }
                }
                let live: Vec<TestCon> = active.iter().flatten().map(|&i| cons[i]).collect();
                let expect_sat = brute_force_sat(&live, 4);
                match s.try_check().unwrap() {
                    ArithCheckResult::Sat(buckets) => {
                        assert!(expect_sat, "SAT reported for {live:?}");
                        let val = |v| {
                            let (k, _) = buckets.iter().find(|(_, vs)| vs.contains(&v)).unwrap();
                            i64::try_from(k.clone()).unwrap()
                        };
                        let (vx, vy) = (val(x), val(y));
                        assert!(
                            live.iter().all(|c| c.holds(vx, vy)),
                            "bad model {vx},{vy} for {live:?}"
                        );
                    }
                    ArithCheckResult::Unsat(core) => {
                        assert!(!expect_sat, "UNSAT reported for {live:?}");
                        let core_cons: Vec<TestCon> = core
                            .iter()
                            .map(|lit| {
                                let i = (-lit - 1) as usize;
                                assert!(
                                    active.iter().flatten().any(|&j| j == i),
                                    "core cites inactive lit {}",
                                    -lit
                                );
                                cons[i]
                            })
                            .collect();
                        // Integer points of these small systems lie well inside [-40, 40]².
                        assert!(
                            !brute_force_sat(&core_cons, 40),
                            "unsound core {core_cons:?} for {live:?}"
                        );
                    }
                    ArithCheckResult::Unknown => panic!("unexpected UNKNOWN for {live:?}"),
                }
            }
        }
    }

    #[test]
    fn partial_check_ignores_integrality() {
        // x + y = 1 and x - y = 0 pin x = y = 1/2: feasible over the reals (each constraint is
        // integer-tight on its own), but not over the integers. The partial check reports Sat;
        // the full check (branch-and-bound) reports Unsat.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let y = s.try_register_var(None, true).unwrap();
        let sum = ArithExpr::linear(vec![(x, IBig::from(1)), (y, IBig::from(1))], IBig::ZERO);
        let diff = ArithExpr::linear(vec![(x, IBig::from(1)), (y, IBig::from(-1))], IBig::ZERO);
        s.try_push_constraint(ArithConstraint::Eq(sum, ArithExpr::constant(1)), 1)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Eq(diff, ArithExpr::constant(0)), 2)
            .unwrap();
        for lit in 3..=(PARTIAL_CHECK_ASSERTION_BATCH as i32) {
            s.try_push_constraint(
                ArithConstraint::Leq(term(x, 1), ArithExpr::constant(100)),
                lit,
            )
            .unwrap();
        }
        let r = s.try_check_partial_trail().unwrap();
        assert!(matches!(r, PartialCheckResult::Sat), "got {r:?}");
        let r = s.try_check().unwrap();
        assert!(matches!(r, ArithCheckResult::Unsat(_)), "got {r:?}");
    }

    #[test]
    fn integrality_is_enforced_after_earlier_pivots() {
        // A first check pivots the persistent tableau. The unit cube test of a later check must
        // not round basic variables independently of their rows (it used to, returning x = 0
        // here even though 3x >= 1).
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(ArithConstraint::Leq(ArithExpr::constant(1), term(x, 3)), 1)
            .unwrap();
        s.try_push_constraint(ArithConstraint::Leq(term(x, 3), ArithExpr::constant(2)), 2)
            .unwrap();
        s.test_solver_mut().lra_solver_mut().solve().unwrap();
        let r = s.try_check().unwrap();
        assert!(matches!(r, ArithCheckResult::Unsat(_)), "got {r:?}");
    }

    #[test]
    fn gcd_infeasible_equality_is_unsat() {
        // 2x + 2y = 1 has no integer solution (gcd 2 does not divide 1) but is feasible over the
        // reals and unbounded, where branch-and-bound would diverge. It is refuted on its own.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let y = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(
            ArithConstraint::Eq(
                ArithExpr::linear(vec![(x, IBig::from(2)), (y, IBig::from(2))], IBig::from(0)),
                ArithExpr::constant(1),
            ),
            10,
        )
        .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Unsat(core) => assert_eq!(core, vec![-10]),
            r => panic!("expected UNSAT, got {r:?}"),
        }
    }

    /// `x = 2a` and `x = 2b + 1`: no integer solution, but each equality is tight on its own and
    /// the rational relaxation is unbounded, so branch-and-bound never terminates.
    fn push_parity_conflict(s: &mut LiraIncrementalState) {
        let x = s.try_register_var(None, true).unwrap();
        let a = s.try_register_var(None, true).unwrap();
        let b = s.try_register_var(None, true).unwrap();
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), term(a, 2)), 10)
            .unwrap();
        let two_b_plus_one = ArithExpr::linear(vec![(b, IBig::from(2))], IBig::ONE);
        s.try_push_constraint(ArithConstraint::Eq(term(x, 1), two_b_plus_one), 20)
            .unwrap();
    }

    #[test]
    fn branch_and_bound_stops_at_deadline() {
        // Deadline already passed: branch-and-bound gives up at its first branch.
        let config = SolverConfig {
            deadline: Some(std::time::Instant::now()),
            ..SolverConfig::default()
        };
        let mut s = LiraIncrementalState::with_config(config);
        push_parity_conflict(&mut s);
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unknown));

        // Deadline during the search: the search, and the unwinding of its deep stack, end
        // shortly after it.
        let start = std::time::Instant::now();
        let config = SolverConfig {
            deadline: Some(start + std::time::Duration::from_millis(300)),
            ..SolverConfig::default()
        };
        let mut s = LiraIncrementalState::with_config(config);
        push_parity_conflict(&mut s);
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unknown));
        assert!(
            start.elapsed() < std::time::Duration::from_secs(10),
            "took {:?}",
            start.elapsed()
        );
        // Giving up leaves no stale conflict: after backtracking past the constraints, the
        // (empty) system is not reported Unsat. It may still be Unknown, as the deadline has
        // passed.
        let mut s = LiraIncrementalState::with_config(SolverConfig {
            deadline: Some(std::time::Instant::now()),
            ..SolverConfig::default()
        });
        s.notify_new_decision_level();
        push_parity_conflict(&mut s);
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unknown));
        s.notify_backtrack(0);
        assert!(!matches!(
            s.try_check().unwrap(),
            ArithCheckResult::Unsat(_)
        ));
    }

    #[test]
    fn branch_and_bound_budget_exhaustion_is_unknown() {
        let config = SolverConfig {
            max_lra_solve_calls: Some(1),
            ..SolverConfig::default()
        };
        let mut s = LiraIncrementalState::with_config(config);
        let x = s.try_register_var(None, true).unwrap();
        let y = s.try_register_var(None, true).unwrap();
        // x + y = 1 and x - y = 0 pin x = y = 1/2: no integer solution, but each constraint is
        // tight on its own, so showing it needs branching, which the one-solve budget forbids.
        s.try_push_constraint(
            ArithConstraint::Eq(
                ArithExpr::linear(vec![(x, IBig::from(1)), (y, IBig::from(1))], IBig::from(0)),
                ArithExpr::constant(1),
            ),
            10,
        )
        .unwrap();
        s.try_push_constraint(
            ArithConstraint::Eq(
                ArithExpr::linear(vec![(x, IBig::from(1)), (y, IBig::from(-1))], IBig::from(0)),
                ArithExpr::constant(0),
            ),
            20,
        )
        .unwrap();
        assert!(matches!(s.try_check().unwrap(), ArithCheckResult::Unknown));
    }

    #[test]
    fn unbounded_integer_strip_is_unsat() {
        // −1 < x − y < 0: rationally feasible, unbounded, no integer point. Integer tightening
        // makes the relaxation infeasible, so branch-and-bound (which diverges here) never runs.
        let mut s = LiraIncrementalState::new();
        let x = s.try_register_var(None, true).unwrap();
        let y = s.try_register_var(None, true).unwrap();
        let x_minus_y =
            ArithExpr::linear(vec![(x, IBig::from(1)), (y, IBig::from(-1))], IBig::ZERO);
        s.try_push_constraint(
            ArithConstraint::Lt(x_minus_y.clone(), ArithExpr::constant(0)),
            1,
        )
        .unwrap();
        s.try_push_constraint(ArithConstraint::Lt(ArithExpr::constant(-1), x_minus_y), 2)
            .unwrap();
        match s.try_check().unwrap() {
            ArithCheckResult::Unsat(core) => {
                assert!(core.contains(&-1) && core.contains(&-2), "core {core:?}")
            }
            r => panic!("expected UNSAT, got {r:?}"),
        }
    }
}
