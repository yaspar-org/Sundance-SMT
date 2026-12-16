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
        DecideResponse {
            lit,
            r: self.respond(),
        }
    }
}
