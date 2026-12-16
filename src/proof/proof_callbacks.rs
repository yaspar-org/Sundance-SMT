// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use crate::debug_println;
use crate::proof::{Theory, proof_tracer::SMTProofTracer};
use cadical_sys::ProofTracer;

/// An implementation of the cadical-sys `ProofTracer` trait,
/// which uses callback functions to notify the owner of a CaDiCaL
/// instance of important events that occur during SAT solving.
impl ProofTracer for SMTProofTracer {
    fn add_original_clause(&mut self, id: i64, _redundant: bool, clause: &[i32], restored: bool) {
        self.record_clause(id, clause, None);
        let registered = self.consume_clause_callback_registration(clause);
        if restored || registered {
            return;
        }

        // Known external-clause producers register callbacks at their source.
        // Preserve Background only as a fallback for untracked provenance.
        self.add_theory_clause(clause, Theory::Background);
    }

    fn add_derived_clause(
        &mut self,
        id: i64,
        _redundant: bool,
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

    fn delete_clause(&mut self, _id: i64, _redundant: bool, clause: &[i32]) {
        self.deleted_clauses += 1;
        self.record_deletion(clause);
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
        self.record_conclusion(clause_ids);
    }

    fn conclude_unknown(&mut self, _trail: &[i32]) {}
}

/// Sunstone's tracer calls are CaDiCaL's, so forward them to the `ProofTracer` implementation.
#[cfg(feature = "sunstone")]
pub struct SunstoneTracer(pub std::rc::Rc<std::cell::RefCell<SMTProofTracer>>);

#[cfg(feature = "sunstone")]
impl sunstone::Tracer for SunstoneTracer {
    fn add_original_clause(&mut self, id: i64, redundant: bool, clause: &[i32], restored: bool) {
        ProofTracer::add_original_clause(&mut *self.0.borrow_mut(), id, redundant, clause, restored)
    }

    fn add_derived_clause(
        &mut self,
        id: i64,
        redundant: bool,
        witness: i32,
        clause: &[i32],
        antecedents: &[i64],
    ) {
        self.0
            .borrow_mut()
            .add_derived_clause(id, redundant, witness, clause, antecedents)
    }

    fn add_equisat_clause(&mut self, _id: i64, _clause: &[i32], _witness: &[i32]) {
        unreachable!("Sunstone does not emit equisatisfiable clauses")
    }

    fn delete_clause(&mut self, id: i64, redundant: bool, clause: &[i32]) {
        self.0.borrow_mut().delete_clause(id, redundant, clause)
    }

    fn weaken_minus(&mut self, id: i64, clause: &[i32]) {
        self.0.borrow_mut().weaken_minus(id, clause)
    }

    fn strengthen(&mut self, id: i64) {
        self.0.borrow_mut().strengthen(id)
    }

    fn finalize_clause(&mut self, id: i64, clause: &[i32]) {
        self.0.borrow_mut().finalize_clause(id, clause)
    }

    fn add_assumption(&mut self, lit: i32) {
        self.0.borrow_mut().add_assumption(lit)
    }

    fn add_constraint(&mut self, clause: &[i32]) {
        self.0.borrow_mut().add_constraint(clause)
    }

    fn reset_assumptions(&mut self) {
        self.0.borrow_mut().reset_assumptions()
    }

    fn add_assumption_clause(&mut self, id: i64, clause: &[i32], antecedents: &[i64]) {
        self.0
            .borrow_mut()
            .add_assumption_clause(id, clause, antecedents)
    }

    fn conclude_sat(&mut self, conclusion_type: i32, model: &[i32]) {
        self.0.borrow_mut().conclude_sat(conclusion_type, model)
    }

    fn conclude_unsat(&mut self, conclusion_type: i32, clause_ids: &[i64]) {
        self.0
            .borrow_mut()
            .conclude_unsat(conclusion_type, clause_ids)
    }

    fn conclude_unknown(&mut self, trail: &[i32]) {
        self.0.borrow_mut().conclude_unknown(trail)
    }
}

#[cfg(test)]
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
