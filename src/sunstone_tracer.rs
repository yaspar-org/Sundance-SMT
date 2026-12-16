// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Sunstone's proof tracer, over Sundance's [`SMTProofTracer`].
//!
//! Sunstone reports its proof to a connected [`sunstone::Tracer`], which has CaDiCaL's method
//! set and signatures. [`SunstoneTracer`] forwards each event to the `cadical_sys::ProofTracer`
//! impl of `SMTProofTracer`, so clause registration, core tracking, trimming and the eDRAT
//! output are the same on both backends.
//!
//! Sunstone's `Tracer` is a Verus trait: each method requires the step to be well formed and
//! ensures that it is appended to `received()`. The impl is verified: each method calls a
//! forwarder that claims nothing, then appends its step to a ghost copy of `received()`. So the
//! impl adds no trusted item. Proof output is not part of the verified claim.

use crate::proof::SMTProofTracer;
use cadical_sys::ProofTracer;
#[cfg(verus_keep_ghost)]
use ipasir_spec::satisfiability::view_clause;
use std::cell::RefCell;
use std::rc::Rc;
use sunstone::Tracer;
use sunstone::proof_log::ProofStep;
use vstd::prelude::*;

/// The proof tracer shared with the propagator. Opaque to Verus.
pub struct ProofHandle(Rc<RefCell<SMTProofTracer>>);

impl ProofHandle {
    pub fn new(tracer: Rc<RefCell<SMTProofTracer>>) -> Self {
        ProofHandle(tracer)
    }

    fn with<R>(&self, f: impl FnOnce(&mut SMTProofTracer) -> R) -> R {
        f(&mut self.0.borrow_mut())
    }
}

verus! {

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExProofHandle(ProofHandle);

// The forwarders. They claim nothing. The `ProofTracer` impl is called by its trait path,
// because `SMTProofTracer` also has an inherent `add_original_clause`.

#[verifier::external_body]
fn forward_original(h: &ProofHandle, id: i64, redundant: bool, clause: &[i32]) {
    h.with(|t| ProofTracer::add_original_clause(t, id, redundant, clause, false));
}

#[verifier::external_body]
fn forward_derived(h: &ProofHandle, id: i64, redundant: bool, witness: i32, clause: &[i32], antecedents: &[i64]) {
    h.with(|t| ProofTracer::add_derived_clause(t, id, redundant, witness, clause, antecedents));
}

#[verifier::external_body]
fn forward_equisat(_h: &ProofHandle) {
    panic!("Sunstone's equisatisfiable clauses are not supported in eDRAT proofs");
}

#[verifier::external_body]
fn forward_delete(h: &ProofHandle, id: i64, redundant: bool, clause: &[i32]) {
    h.with(|t| ProofTracer::delete_clause(t, id, redundant, clause));
}

#[verifier::external_body]
fn forward_conclude_sat(h: &ProofHandle, conclusion_type: i32, model: &[i32]) {
    h.with(|t| ProofTracer::conclude_sat(t, conclusion_type, model));
}

#[verifier::external_body]
fn forward_conclude_unsat(h: &ProofHandle, conclusion_type: i32, clause_ids: &[i64]) {
    h.with(|t| ProofTracer::conclude_unsat(t, conclusion_type, clause_ids));
}

#[verifier::external_body]
fn forward_conclude_unknown(h: &ProofHandle, trail: &[i32]) {
    h.with(|t| ProofTracer::conclude_unknown(t, trail));
}

/// Sunstone's proof tracer, forwarding to the shared [`SMTProofTracer`].
pub struct SunstoneTracer {
    handle: ProofHandle,
    /// The steps Sunstone has sent, the spec state of its `Tracer` trait.
    received: Ghost<Seq<ProofStep>>,
}

impl SunstoneTracer {
    /// A tracer that has been sent nothing, as `connect_proof_tracer` requires.
    pub fn new(handle: ProofHandle) -> (r: Self)
        ensures
            r.received().len() == 0,
    {
        SunstoneTracer { handle, received: Ghost(Seq::empty()) }
    }
}

// The parameter names are the trait's; several methods do not use them.
#[allow(unused_variables)]
impl Tracer for SunstoneTracer {
    closed spec fn received(&self) -> Seq<ProofStep> {
        self.received@
    }

    fn add_original_clause(&mut self, id: i64, redundant: bool, clause: &[i32], restored: bool) {
        forward_original(&self.handle, id, redundant, clause);
        self.received = Ghost(self.received@.push(ProofStep::Original { clause: view_clause(clause@) }));
    }

    fn add_derived_clause(
        &mut self,
        id: i64,
        redundant: bool,
        witness: i32,
        clause: &[i32],
        antecedents: &[i64],
    ) {
        forward_derived(&self.handle, id, redundant, witness, clause, antecedents);
        self.received = Ghost(self.received@.push(
            ProofStep::Add { clause: view_clause(clause@), antecedents: antecedents@ },
        ));
    }

    /// Sunstone records no equisatisfiable clause, and an eDRAT proof has no step for one.
    fn add_equisat_clause(&mut self, id: i64, clause: &[i32], witness: &[i32]) {
        forward_equisat(&self.handle);
        self.received = Ghost(self.received@.push(
            ProofStep::AddEquisat { clause: view_clause(clause@), witness: view_clause(witness@) },
        ));
    }

    fn delete_clause(&mut self, id: i64, redundant: bool, clause: &[i32]) {
        forward_delete(&self.handle, id, redundant, clause);
        self.received = Ghost(self.received@.push(ProofStep::Delete { id }));
    }

    // Sunstone never calls these (`requires false`).

    fn weaken_minus(&mut self, id: i64, clause: &[i32]) {
    }

    fn strengthen(&mut self, id: i64) {
    }

    fn finalize_clause(&mut self, id: i64, clause: &[i32]) {
    }

    fn add_assumption(&mut self, lit: i32) {
    }

    fn add_constraint(&mut self, clause: &[i32]) {
    }

    fn reset_assumptions(&mut self) {
    }

    /// Forwarded as a derived clause. Sundance makes no assumptions, so Sunstone does not call
    /// it.
    fn add_assumption_clause(&mut self, id: i64, clause: &[i32], antecedents: &[i64]) {
        forward_derived(&self.handle, id, false, 0, clause, antecedents);
        self.received = Ghost(self.received@.push(
            ProofStep::Add { clause: view_clause(clause@), antecedents: antecedents@ },
        ));
    }

    fn conclude_sat(&mut self, conclusion_type: i32, model: &[i32]) {
        forward_conclude_sat(&self.handle, conclusion_type, model);
        self.received = Ghost(self.received@.push(ProofStep::ConcludeSat { model: model@ }));
    }

    fn conclude_unsat(&mut self, conclusion_type: i32, clause_ids: &[i64]) {
        forward_conclude_unsat(&self.handle, conclusion_type, clause_ids);
        self.received = Ghost(self.received@.push(
            ProofStep::ConcludeUnsat { conclusion_type, ids: clause_ids@ },
        ));
    }

    fn conclude_unknown(&mut self, trail: &[i32]) {
        forward_conclude_unknown(&self.handle, trail);
        self.received = Ghost(self.received@.push(ProofStep::ConcludeUnknown));
    }
}

} // verus!
