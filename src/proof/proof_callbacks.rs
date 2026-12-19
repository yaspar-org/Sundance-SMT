// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use crate::debug_println;
use crate::proof::{Theory, proof_tracer::SMTProofTracer};
#[cfg(feature = "cadical")]
use cadical_sys::ProofTracer;

/// The SAT solver's proof events, shared by the CaDiCaL `ProofTracer` impl below and by
/// Sunstone's tracer (`sunstone_tracer.rs`).
impl SMTProofTracer {
    /// An original clause: an input clause, or an external clause (theory lemma). `restored`:
    /// a clause the SAT solver restored, already recorded.
    pub(crate) fn on_original_clause(&mut self, id: i64, clause: &[i32], restored: bool) {
        self.record_clause(id, clause, None);
        let registered = self.consume_clause_callback_registration(clause);
        if restored || registered {
            return;
        }

        // Known external-clause producers register callbacks at their source.
        // Preserve Background only as a fallback for untracked provenance.
        self.add_theory_clause(clause, Theory::Background);
    }

    /// A clause the SAT solver derived from `antecedents`.
    pub(crate) fn on_derived_clause(
        &mut self,
        id: i64,
        witness: i32,
        clause: &[i32],
        antecedents: &[i64],
    ) {
        self.record_clause(id, clause, Some(antecedents));
        debug_println!(6, 0, "*** SAT SOLVER CONFLICT CLAUSE LEARNED ***");
        debug_println!(6, 0, "Clause ID: {}", id);
        debug_println!(6, 0, "Conflict clause: {:?}", clause);
        debug_println!(6, 0, "Antecedent clause IDs: {:?}", antecedents);
        debug_println!(6, 0, "RAT witness literal: {}", witness);
        debug_println!(6, 0, "Clause size: {}", clause.len());

        self.add_derived_sat_clause(id, clause);
    }

    /// A deleted clause.
    pub(crate) fn on_delete_clause(&mut self, clause: &[i32]) {
        self.deleted_clauses += 1;
        self.record_deletion(clause);
    }

    /// The refutation: the ids of the clauses that conclude it.
    pub(crate) fn on_conclude_unsat(&mut self, clause_ids: &[i64]) {
        self.record_conclusion(clause_ids);
    }
}

/// An implementation of the cadical-sys `ProofTracer` trait,
/// which uses callback functions to notify the owner of a CaDiCaL
/// instance of important events that occur during SAT solving.
#[cfg(feature = "cadical")]
impl ProofTracer for SMTProofTracer {
    fn add_original_clause(&mut self, id: i64, _redundant: bool, clause: &[i32], restored: bool) {
        self.on_original_clause(id, clause, restored);
    }

    fn add_derived_clause(
        &mut self,
        id: i64,
        _redundant: bool,
        witness: i32,
        clause: &[i32],
        antecedents: &[i64],
    ) {
        self.on_derived_clause(id, witness, clause, antecedents);
    }

    fn delete_clause(&mut self, _id: i64, _redundant: bool, clause: &[i32]) {
        self.on_delete_clause(clause);
    }

    fn weaken_minus(&mut self, _id: i64, _clause: &[i32]) {
        // Optional: track weakened clauses
        panic!("Do not currently support weaken minus")
    }

    fn strengthen(&mut self, _id: i64) {
        // Optional: track strengthened clauses
        // panic!("Do not currently support strengthen")
        // we are allowing this for right now: just clause vivification: https://www.cril.univ-artois.fr/~piette/revival/revival.pdf
        // needed for example by tests/regression/smt_files/skolemization/skolem-negatedforall8.smt2
    }

    fn finalize_clause(&mut self, _id: i64, _clause: &[i32]) {
        // Optional: track finalized clauses
        panic!("Do not currently support finalize clause")
    }

    fn add_assumption(&mut self, _lit: i32) {
        // Optional: SMTleveladding assumptions
        panic!("Do not currently support assumptions")
    }

    fn add_constraint(&mut self, _clause: &[i32]) {
        // This callback reports temporary clauses supplied through CaDiCaL's
        // `constrain` API, not clauses derived by CaDiCaL or a Sundance theory.
        // Sundance does not use that API and cannot soundly tag such a clause.
        panic!("CaDiCaL constraints are not supported in eDRAT proofs");
    }

    fn reset_assumptions(&mut self) {
        // We are still not supporting assumptions, but unlike in add_assumption_clause we do not
        // panic here. CaDiCaL rel 2.1.3 hits this in Solver::call_external_solve_and_check_results
        // https://github.com/arminbiere/cadical/blob/rel-2.1.3/src/solver.cpp#L758-L759
        // Specifically this happens when we get unknown, for example when we run with a timeout.
    }

    fn add_assumption_clause(&mut self, _id: i64, _clause: &[i32], _antecedents: &[i64]) {
        panic!("Do not currently support assumptions")
    }

    fn conclude_sat(&mut self, _conclusion_type: i32, _model: &[i32]) {}

    fn conclude_unsat(&mut self, _conclusion_type: i32, clause_ids: &[i64]) {
        self.on_conclude_unsat(clause_ids);
    }

    fn conclude_unknown(&mut self, _trail: &[i32]) {}
}

// The tests drive the CaDiCaL `ProofTracer` impl.
#[cfg(all(test, feature = "cadical"))]
mod tests {
    use super::*;
    use std::collections::HashMap;

    fn tracer() -> SMTProofTracer {
        SMTProofTracer::new(HashMap::new(), HashMap::new())
    }

    #[test]
    fn classifies_original_clause_callbacks() {
        let mut startup = tracer();
        startup.add_original_clause(&[]);
        startup.register_clause_for_cadical_callback(&[]);
        ProofTracer::add_original_clause(&mut startup, 1, false, &[], false);
        assert_eq!(startup.generate_edrat(), "a 0\n");

        let mut external = tracer();
        ProofTracer::add_original_clause(&mut external, 1, false, &[], false);
        assert_eq!(external.generate_edrat(), "t bg 0\n");
    }

    #[test]
    #[should_panic(expected = "CaDiCaL constraints are not supported in eDRAT proofs")]
    fn rejects_cadical_constraints() {
        ProofTracer::add_constraint(&mut tracer(), &[]);
    }

    #[test]
    fn registered_clause_callbacks_ignore_order_and_count_duplicates() {
        let mut tracer = tracer();
        tracer.register_clause_for_cadical_callback(&[2, -1]);
        assert!(tracer.consume_clause_callback_registration(&[-1, 2]));
        assert!(!tracer.consume_clause_callback_registration(&[2, -1]));

        tracer.register_clause_for_cadical_callback(&[]);
        tracer.register_clause_for_cadical_callback(&[]);
        ProofTracer::add_original_clause(&mut tracer, 1, false, &[], false);
        ProofTracer::add_original_clause(&mut tracer, 2, false, &[], false);
        assert_eq!(tracer.generate_edrat(), "");

        ProofTracer::add_original_clause(&mut tracer, 3, false, &[], false);
        assert_eq!(tracer.generate_edrat(), "t bg 0\n");
    }

    #[test]
    fn restored_callbacks_consume_matching_registrations() {
        let mut tracer = tracer();
        tracer.register_clause_for_cadical_callback(&[1]);
        ProofTracer::add_original_clause(&mut tracer, 1, false, &[1], true);

        assert!(!tracer.consume_clause_callback_registration(&[1]));
        assert_eq!(tracer.generate_edrat(), "");
    }
}
