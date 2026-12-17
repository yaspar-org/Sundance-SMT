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

/// The trimming tests of `proof_tracer.rs`, with the SAT solver's events sent through
/// [`SunstoneTracer`] instead of the `cadical_sys::ProofTracer` impl.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::ProofStepType;
    use yaspar_ir::ast::{ACommand, Context, Repr, Term, Typecheck};
    use yaspar_ir::untyped::UntypedAst;

    /// The shared `SMTProofTracer` and the Sunstone tracer that forwards to it.
    struct Fixture {
        shared: Rc<RefCell<SMTProofTracer>>,
        tracer: SunstoneTracer,
        terms: Vec<Term>,
    }

    /// A tracer that tracks a core, with the Boolean constants `p`, `q`, `r` as literals 1, 2, 3.
    fn pqr() -> Fixture {
        let mut context = Context::new();
        let commands = UntypedAst
            .parse_script_str(
                "(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)
                 (assert p) (assert q) (assert r)",
            )
            .unwrap()
            .type_check(&mut context)
            .unwrap();
        let terms: Vec<Term> = commands
            .iter()
            .filter_map(|command| match command.repr() {
                ACommand::Assert(term) => Some(term.clone()),
                _ => None,
            })
            .collect();
        let mut shared = SMTProofTracer::new(
            context
                .expose_sorts()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect(),
            context
                .expose_symbol_table()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect(),
        );
        for (i, term) in terms.iter().enumerate() {
            shared.register_term(i as i32 + 1, term, true);
        }
        shared.track_core();
        let shared = Rc::new(RefCell::new(shared));
        let tracer = SunstoneTracer::new(ProofHandle::new(Rc::clone(&shared)));
        Fixture {
            shared,
            tracer,
            terms,
        }
    }

    impl Fixture {
        /// Records `clause` the way `run_sunstone` does, then reports it to the tracer as
        /// Sunstone would, under clause id `id`.
        fn input(&mut self, id: i64, clause: &[i32]) {
            {
                let mut shared = self.shared.borrow_mut();
                shared.add_original_clause(clause);
                shared.register_clause_for_cadical_callback(clause);
            }
            self.tracer.add_original_clause(id, false, clause, false);
        }

        fn derived(&mut self, id: i64, clause: &[i32], antecedents: &[i64]) {
            self.tracer
                .add_derived_clause(id, false, 0, clause, antecedents);
        }

        fn trimmed(&self) -> String {
            let mut out = Vec::new();
            self.shared.borrow().write_edrat(&mut out, true).unwrap();
            String::from_utf8(out).unwrap()
        }
    }

    #[test]
    fn trims_proof_to_lrat_core() {
        let mut f = pqr();
        f.input(1, &[1]);
        f.input(2, &[-1, 2]);
        f.input(3, &[3]);
        f.input(4, &[-2]);
        f.derived(5, &[], &[1, 2, 4]);
        f.tracer.delete_clause(3, false, &[3]);
        f.tracer.conclude_unsat(0, &[5]);

        let full = f.shared.borrow().generate_edrat();
        assert!(full.contains("a 3 0\n") && full.contains("(declare-fun r () Bool)"));

        assert_eq!(
            f.trimmed(),
            "(declare-fun p () Bool)\n(declare-fun q () Bool)\n\
             (edrat-literal 1 p)\na 1 0\n(edrat-literal 2 q)\na -1 2 0\na -2 0\n0\n"
        );
    }

    #[test]
    fn trimming_keeps_premises_of_derived_instances() {
        let mut f = pqr();
        // 1 => 2 is an instance, 2 <=> 3 its reduction; only 1 => 3 reaches Sunstone
        {
            let mut shared = f.shared.borrow_mut();
            shared.push_skolem_or_instantiation_derivation(
                1,
                2,
                &f.terms[1],
                3,
                &f.terms[2],
                ProofStepType::Instantiation,
            );
            shared.register_clause_for_cadical_callback(&[-1, 3]);
        }
        f.tracer.add_original_clause(1, false, &[-1, 3], false);
        f.input(2, &[1]);
        f.input(3, &[-3]);
        f.derived(4, &[], &[1, 2, 3]);
        f.tracer.conclude_unsat(0, &[4]);

        let proof = f.trimmed();
        for line in [
            "q -1 2 0\n",
            "t b -2 3 0\n",
            "\n-1 3 0\n",
            "a 1 0\n",
            "a -3 0\n",
        ] {
            assert!(proof.contains(line), "missing {line:?} in\n{proof}");
        }
        assert!(!proof.contains("\nd "), "deletions are dropped:\n{proof}");
        assert!(proof.ends_with("\n0\n"));
    }

    #[test]
    fn trimming_keeps_a_rederived_clause_only_under_its_own_id() {
        let mut f = pqr();
        // Sunstone derives `r` from `p` and `-p | r`, deletes both, then derives `r` again from
        // `q` and `-q | r`. Only the second derivation is in the core, and the first one
        // precedes the only kept definition of literal 3.
        f.input(1, &[1]);
        f.input(2, &[-1, 3]);
        f.derived(3, &[3], &[1, 2]);
        f.tracer.delete_clause(3, false, &[3]);
        f.tracer.delete_clause(2, false, &[-1, 3]);
        f.input(4, &[2]);
        f.input(5, &[-2, 3]);
        f.derived(6, &[3], &[4, 5]);
        f.input(7, &[-3]);
        f.derived(8, &[], &[6, 7]);
        f.tracer.conclude_unsat(0, &[8]);

        let proof = f.trimmed();
        assert_eq!(proof.matches("\n3 0\n").count(), 1, "{proof}");
        let definition = proof.find("(edrat-literal 3 ").unwrap();
        let derivation = proof.find("\n3 0\n").unwrap();
        assert!(definition < derivation, "{proof}");
        assert!(!proof.contains("a -1 3 0\n"), "{proof}");
    }

    #[test]
    fn trimming_falls_back_to_full_proof_without_core() {
        let mut f = pqr();
        f.input(1, &[1]);
        // no conclude_unsat: nothing to trim against
        assert_eq!(f.trimmed(), f.shared.borrow().generate_edrat());
    }
}
