// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Sunstone's response-style external propagator, over Sundance's pull-style one.
//!
//! Sundance's propagator implements CaDiCaL's IPASIR-UP trait: the SAT solver pulls each
//! queued clause one literal at a time (`cb_has_external_clause`, then
//! `cb_add_external_clause_lit` until `0`), and new observed variables are registered with the
//! solver from inside a callback. Sunstone's trait instead has every callback return a
//! [`CallbackResponse`] that carries the new clauses, whole, and the new observed variables.
//! [`SunstoneAdapter`] forwards each callback to the pull-style propagator and then builds the
//! response by pulling, as CaDiCaL does, so the clause order (the last queued clause first),
//! the clause counts and the proof-tracer registration of each literal are the same.
//!
//! This module is not part of the verified claim: Sunstone's `unsat` is outside it, as
//! MiniSat's is, and `--verified-fragment` rejects `--sat-backend sunstone`. Sunstone's trait
//! is a Verus trait, so the impl is inside `verus!`, but its methods are `external_body`
//! (TRUSTED, T-C2 in `VERIFICATION_PLAN.md`). Only Sunstone's own verified code relies on
//! their postconditions.

use crate::debug_println;
use cadical_sys::ExternalPropagator as PullPropagator;
use ipasir_spec::notifications::Notification;
use ipasir_spec::satisfiability::Clause;
use sunstone::{
    CallbackResponse, CheckFoundModelOutcome, DecideResponse, ExternalClause, ExternalPropagator,
};
use vstd::prelude::*;

/// A pull-style propagator that collects the variables it wants observed instead of
/// registering them with the SAT solver itself.
pub trait PendingObservedVars {
    /// The variables (positive) asked to be observed since the last call, in order.
    fn take_observed_vars(&mut self) -> Vec<i32>;
}

verus! {

// Verus needs these to accept the bounds of the impl below. They state nothing.
#[allow(dead_code)]
#[verifier::external_trait_specification]
pub trait ExPullPropagator {
    type ExternalTraitSpecificationFor: PullPropagator;
}

#[allow(dead_code)]
#[verifier::external_trait_specification]
pub trait ExPendingObservedVars {
    type ExternalTraitSpecificationFor: PendingObservedVars;
}

/// Sunstone's external propagator, wrapping the pull-style propagator `P`.
///
/// The ghost fields are the spec state of Sunstone's trait; only the trusted postconditions
/// mention them.
#[allow(dead_code)]
pub struct SunstoneAdapter<P> {
    inner: P,
    /// `observed[v]`: variable `v` has been reported to Sunstone as observed.
    observed: Vec<bool>,
    notifications: Ghost<Seq<Notification>>,
    observed_variables: Ghost<ISet<int>>,
    external_clauses_added: Ghost<Seq<(Clause, bool)>>,
    accepted_model: Ghost<Option<Seq<i32>>>,
}

impl<P: PullPropagator + PendingObservedVars> ExternalPropagator for SunstoneAdapter<P> {
    closed spec fn notifications_received(&self) -> Seq<Notification> {
        self.notifications@
    }

    closed spec fn observed_variables(&self) -> ISet<int> {
        self.observed_variables@
    }

    closed spec fn external_clauses_added(&self) -> Seq<(Clause, bool)> {
        self.external_clauses_added@
    }

    closed spec fn accepted_model(&self) -> Option<Seq<i32>> {
        self.accepted_model@
    }

    /// TRUSTED (T-C2): the trait's postconditions.
    #[verifier::external_body]
    fn add_observed_var(&mut self, var: i32) {
        self.mark_observed(var);
    }

    /// TRUSTED (T-C2): the trait's postconditions.
    #[verifier::external_body]
    fn notify_assignment(&mut self, lits: &[i32]) -> (r: CallbackResponse) {
        self.inner.notify_assignment(lits);
        self.respond()
    }

    /// TRUSTED (T-C2): the trait's postconditions.
    #[verifier::external_body]
    fn notify_new_decision_level(&mut self) -> (r: CallbackResponse) {
        self.inner.notify_new_decision_level();
        self.respond()
    }

    /// TRUSTED (T-C2): the trait's postconditions.
    #[verifier::external_body]
    fn notify_backtrack(&mut self, new_level: usize) -> (r: CallbackResponse) {
        self.inner.notify_backtrack(new_level);
        self.respond()
    }

    /// TRUSTED (T-C2): the trait's postconditions.
    #[verifier::external_body]
    fn cb_check_found_model(&mut self, model: &[i32]) -> (r: CheckFoundModelOutcome) {
        self.check_found_model(model)
    }

    /// TRUSTED (T-C2): the trait's postconditions.
    #[verifier::external_body]
    fn cb_decide(&mut self) -> (r: DecideResponse) {
        self.decide()
    }
}

} // verus!

impl<P: PullPropagator + PendingObservedVars> SunstoneAdapter<P> {
    /// An adapter that has observed no variable and returned no clause, as
    /// `connect_external_propagator` requires.
    pub fn new(inner: P) -> Self {
        SunstoneAdapter {
            inner,
            observed: Vec::new(),
            notifications: Ghost::assume_new(),
            observed_variables: Ghost::assume_new(),
            external_clauses_added: Ghost::assume_new(),
            accepted_model: Ghost::assume_new(),
        }
    }

    /// The wrapped propagator, after `disconnect_external_propagator` gave the adapter back.
    pub fn into_inner(self) -> P {
        self.inner
    }

    /// Marks `var` observed. Returns whether it was not observed before.
    fn mark_observed(&mut self, var: i32) -> bool {
        let v = usize::try_from(var).expect("an observed variable is positive");
        if v >= self.observed.len() {
            self.observed
                .resize((v + 1).max(2 * self.observed.len()), false);
        }
        !std::mem::replace(&mut self.observed[v], true)
    }

    fn is_observed(&self, var: i32) -> bool {
        usize::try_from(var)
            .ok()
            .and_then(|v| self.observed.get(v).copied())
            .unwrap_or(false)
    }

    /// Pulls every queued clause from the propagator, in the order CaDiCaL would, and collects
    /// the variables it newly asked to observe.
    fn respond(&mut self) -> CallbackResponse {
        let mut new_external_clauses = Vec::new();
        let mut forgettable = false;
        while self.inner.cb_has_external_clause(&mut forgettable) {
            let mut lits = Vec::new();
            loop {
                let lit = self.inner.cb_add_external_clause_lit();
                if lit == 0 {
                    break;
                }
                lits.push(lit);
            }
            new_external_clauses.push(ExternalClause { lits, forgettable });
        }
        let new_observed_vars = self
            .inner
            .take_observed_vars()
            .into_iter()
            .filter(|&v| self.mark_observed(v))
            .collect();
        CallbackResponse {
            new_external_clauses,
            new_observed_vars,
        }
    }

    fn check_found_model(&mut self, model: &[i32]) -> CheckFoundModelOutcome {
        if self.inner.cb_check_found_model(model) {
            return CheckFoundModelOutcome::Accept;
        }
        let response = self.respond();
        assert!(
            !response.new_external_clauses.is_empty() || !response.new_observed_vars.is_empty(),
            "the propagator rejected a model without giving a clause or a variable to observe"
        );
        CheckFoundModelOutcome::Reject(response)
    }

    /// The propagator's decision, if its variable is observed. Sunstone accepts only a decision
    /// on an observed, unassigned variable; the propagator proposes only unassigned ones.
    fn decide(&mut self) -> DecideResponse {
        let lit = self.inner.cb_decide();
        let lit = (lit != 0 && lit != i32::MIN && self.is_observed(lit.abs())).then_some(lit);
        match lit {
            Some(lit) => debug_println!(7, 0, "SUNSTONE: propagator decision {}", lit),
            None => debug_println!(7, 0, "SUNSTONE: no propagator decision"),
        }
        DecideResponse {
            lit,
            r: self.respond(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A pull-style propagator that hands out the clauses of `queue` from the back, as
    /// Sundance's clause queue does, and proposes `decision` when asked.
    #[derive(Default)]
    struct Toy {
        /// The queued clauses with their forgettable flag; the last one is handed out first.
        queue: Vec<(Vec<i32>, bool)>,
        /// The clause being pulled, and the index of its next literal.
        current: Option<(Vec<i32>, usize)>,
        pending_observed: Vec<i32>,
        decision: i32,
        accept: bool,
        notified: Vec<i32>,
    }

    impl PullPropagator for Toy {
        fn notify_assignment(&mut self, lits: &[i32]) {
            self.notified.extend_from_slice(lits);
        }

        fn notify_new_decision_level(&mut self) {}

        fn notify_backtrack(&mut self, _new_level: usize) {}

        fn cb_check_found_model(&mut self, _model: &[i32]) -> bool {
            self.accept
        }

        fn cb_decide(&mut self) -> i32 {
            self.decision
        }

        fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool {
            let Some((clause, forgettable)) = self.queue.pop() else {
                return false;
            };
            *is_forgettable = forgettable;
            self.current = Some((clause, 0));
            true
        }

        fn cb_add_external_clause_lit(&mut self) -> i32 {
            let (clause, next) = self.current.as_mut().expect("a clause is being pulled");
            let lit = clause.get(*next).copied().unwrap_or(0);
            *next += 1;
            if lit == 0 {
                self.current = None;
            }
            lit
        }
    }

    impl PendingObservedVars for Toy {
        fn take_observed_vars(&mut self) -> Vec<i32> {
            std::mem::take(&mut self.pending_observed)
        }
    }

    fn clauses(r: &CallbackResponse) -> Vec<(Vec<i32>, bool)> {
        r.new_external_clauses
            .iter()
            .map(|c| (c.lits.clone(), c.forgettable))
            .collect()
    }

    #[test]
    fn delivers_whole_clauses_in_pull_order_with_their_flag() {
        let mut adapter = SunstoneAdapter::new(Toy {
            queue: vec![
                (vec![3], false),
                (vec![-1, 2, 4], true),
                (vec![1, -2], false),
            ],
            ..Toy::default()
        });
        let r = adapter.notify_assignment(&[5]);
        assert_eq!(
            clauses(&r),
            [
                (vec![1, -2], false),
                (vec![-1, 2, 4], true),
                (vec![3], false)
            ]
        );
        assert!(r.new_observed_vars.is_empty());
        // The notification reached the propagator, and the queue is drained.
        assert!(clauses(&adapter.notify_new_decision_level()).is_empty());
        assert_eq!(adapter.into_inner().notified, [5]);
    }

    #[test]
    fn every_callback_delivers_the_queue() {
        let mut adapter = SunstoneAdapter::new(Toy::default());
        adapter.inner.queue.push((vec![1], false));
        assert_eq!(
            clauses(&adapter.notify_new_decision_level()),
            [(vec![1], false)]
        );
        adapter.inner.queue.push((vec![2], false));
        assert_eq!(clauses(&adapter.notify_backtrack(0)), [(vec![2], false)]);
        adapter.inner.queue.push((vec![], false));
        assert_eq!(clauses(&adapter.cb_decide().r), [(vec![], false)]);
    }

    #[test]
    fn observed_vars_are_deduplicated() {
        let mut adapter = SunstoneAdapter::new(Toy::default());
        adapter.add_observed_var(1);
        adapter.inner.pending_observed = vec![1, 2, 3, 2];
        assert_eq!(adapter.notify_assignment(&[]).new_observed_vars, [2, 3]);
        adapter.inner.pending_observed = vec![3, 100, 4, 100];
        assert_eq!(
            adapter.notify_new_decision_level().new_observed_vars,
            [100, 4]
        );
        assert!(adapter.notify_backtrack(0).new_observed_vars.is_empty());
    }

    #[test]
    fn decide_drops_an_unobserved_literal() {
        let mut adapter = SunstoneAdapter::new(Toy::default());
        adapter.add_observed_var(2);
        for (decision, expected) in [
            (-2, Some(-2)),
            (2, Some(2)),
            (-5, None),
            (1, None),
            (0, None),
        ] {
            adapter.inner.decision = decision;
            assert_eq!(adapter.cb_decide().lit, expected, "decision {decision}");
        }
        // A variable observed through a response counts too.
        adapter.inner.pending_observed = vec![5];
        assert_eq!(adapter.notify_assignment(&[]).new_observed_vars, [5]);
        adapter.inner.decision = -5;
        assert_eq!(adapter.cb_decide().lit, Some(-5));
    }

    #[test]
    fn accepts_or_rejects_with_the_queued_clauses() {
        let mut adapter = SunstoneAdapter::new(Toy {
            accept: true,
            ..Toy::default()
        });
        assert!(matches!(
            adapter.cb_check_found_model(&[1, -2]),
            CheckFoundModelOutcome::Accept
        ));
        adapter.inner.accept = false;
        adapter.inner.queue.push((vec![-1, 2], false));
        match adapter.cb_check_found_model(&[1, -2]) {
            CheckFoundModelOutcome::Reject(r) => assert_eq!(clauses(&r), [(vec![-1, 2], false)]),
            CheckFoundModelOutcome::Accept => panic!("the model must be rejected"),
        }
        // A variable to observe alone is a non-empty response.
        adapter.inner.pending_observed = vec![7];
        match adapter.cb_check_found_model(&[1, -2]) {
            CheckFoundModelOutcome::Reject(r) => assert_eq!(r.new_observed_vars, [7]),
            CheckFoundModelOutcome::Accept => panic!("the model must be rejected"),
        }
    }

    #[test]
    #[should_panic(expected = "rejected a model without giving a clause")]
    fn an_empty_reject_panics() {
        let mut adapter = SunstoneAdapter::new(Toy::default());
        let _ = adapter.cb_check_found_model(&[1]);
    }
}
