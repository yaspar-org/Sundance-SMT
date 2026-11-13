// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Instantiation of quantifiers

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use crate::cnf::{CNFConversion, push_literal_if_not_tautology};
use crate::egraphs::EgraphTrait;
use crate::preprocess::check_for_function_bool;
use crate::proof::{ProofStepType, SMTProofTracer, Theory};
use crate::quantifiers::skolem::skolemize;
use crate::solver_state::SolverState;
use crate::solver_types::Polarity;
use crate::utils::{DeterministicHashMap, DeterministicHashSet};
use crate::verified::clause_buf::ClauseBuf;
use crate::verified::glue::Glue;
use crate::verified::instance::{Instance, instance_clauses, instance_side};

use crate::debug_println;
use yaspar_ir::ast::{ATerm, LetElim, Local, Repr, Sort, Str, Substitution, Term};

pub(crate) enum QuantifierInstance {
    /// The clauses of an instance (verified, `verified/instance.rs`): its Tseitin definitions,
    /// the guarded top clause, and its side constraints.
    Instantiation {
        clauses: ClauseBuf,
    },
    Skolemization {
        clauses: Vec<Vec<i32>>,
    },
}

struct DeferredInstantiation {
    instance: Instance,
    quantifier_id: u64,
}

struct DeferredSkolemization {
    skolem: Term,
    skolem_vars: Vec<(Str, Sort)>,
    is_exists: bool,
    literal: i32,
}

pub(crate) struct PendingInstantiations {
    deferred_instantiations: VecDeque<DeferredInstantiation>,
    deferred_skolemizations: VecDeque<DeferredSkolemization>,
    skolemized_quantifier_idxs: Vec<usize>,
}

impl PendingInstantiations {
    pub(crate) fn is_empty(&self) -> bool {
        self.deferred_instantiations.is_empty() && self.deferred_skolemizations.is_empty()
    }

    pub(crate) fn skolemized_quantifier_idxs(&self) -> &[usize] {
        &self.skolemized_quantifier_idxs
    }
}

/// All locals occurring anywhere in `term`. Over-approximates the free
/// variables (locals bound by nested binders are included), which only makes
/// instantiation de-duplication more conservative.
pub(crate) fn collect_locals(term: &Term) -> DeterministicHashSet<Local> {
    let mut locals = DeterministicHashSet::new();
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![term.clone()];
    while let Some(t) = stack.pop() {
        if !visited.insert(t.uid()) {
            continue;
        }
        if let ATerm::Local(local) = t.repr() {
            locals.insert(local.clone());
        }
        stack.extend(t.repr().sub_terms().cloned());
    }
    locals
}

/// Computes trigger matches and substitutions, returning deferred items
/// that can be materialized one at a time.
pub(crate) fn instantiate_quantifiers(
    solver_state: &mut SolverState,
    assignments: &[i32],
    allow_skolemization: bool,
) -> PendingInstantiations {
    let eager_skolem = solver_state.eager_skolem;
    debug_println!(24, 0, "Starting a matching round");
    let quantifiers = &solver_state.quantifiers.clone();
    let mut skolemized_quantifier_idxs = vec![];
    let mut deferred_skolemizations: VecDeque<DeferredSkolemization> = VecDeque::new();
    let mut deferred_instantiations: VecDeque<DeferredInstantiation> = VecDeque::new();

    // We `enumerate()` so we can update quantifiers[i].skolemized after the loop
    for (i, quantifier) in quantifiers.iter().enumerate() {
        debug_println!(
            19,
            0,
            "We have the quantifier {}",
            solver_state.get_term(quantifier.id)
        );

        // check if the quantifier is assigned
        let quantifier_literal = solver_state.get_lit_from_u64(quantifier.id);
        assert!(quantifier_literal != 0); // todo: note I think this should actually always be positive but not sure
        let quantifier_assignment = assignments
            .get(quantifier_literal.unsigned_abs() as usize)
            .copied()
            .unwrap_or(0);

        // if the quantifier is unassigned, we can skip it
        if quantifier_assignment == 0 {
            continue;
        }

        // if an odd number of these is true (i.e., XOR true) -> skolemize
        // if an even number of these is true (i.e., XOR false) -> instantiate
        let quantifier_is_exists = quantifier.polarity == Polarity::Existential;
        let quantifier_polarity =
            (quantifier_assignment > 0) ^ (quantifier_literal > 0) ^ quantifier_is_exists;

        // if the quantifier has positive polarity or we are doing ddsmt optimizations, and we haven't skolemized it yet, then we skolemize it
        if allow_skolemization && (quantifier_polarity || eager_skolem) && !quantifier.skolemized {
            skolemized_quantifier_idxs.push(i);

            let term = solver_state.get_term(quantifier.id);
            let (skolem, skolem_vars) =
                skolemize(&term, &mut solver_state.context, quantifier_is_exists);

            deferred_skolemizations.push_back(DeferredSkolemization {
                skolem,
                skolem_vars,
                is_exists: quantifier_is_exists,
                literal: quantifier_literal,
            });
        }

        // if this was a skolemization case, we don't want to instantiate
        if quantifier_polarity {
            continue;
        }

        let triggers = &quantifier.triggers;
        if triggers.is_empty() {
            debug_println!(
                "Warning: quantifier {} reached instantiation with no triggers",
                quantifier.id
            );
            continue;
        }
        // note we consider patterns in a multipattern conjunctively and multipatterns in a trigger disjunctively
        for multipattern in triggers {
            let trigger_term_pairs: Vec<(usize, Option<u32>)> =
                multipattern.iter().map(|t| (*t, None)).collect();

            let list_assignments = solver_state.egraph.match_triggers(trigger_term_pairs);

            if list_assignments.is_empty() {
                continue;
            }

            for subs_ids in list_assignments.iter() {
                // Convert the (Local -> egraph id) map into a (Local -> Term) map for substitution.
                // Bound variables that do not occur in the body are dropped, so matches that
                // differ only in them (e.g. every match of a ground body) share one instance.
                let subs: DeterministicHashMap<Local, Term> = subs_ids
                    .iter()
                    .filter(|(k, _)| quantifier.body_locals.contains(*k))
                    .map(|(k, v)| {
                        (
                            k.clone(),
                            solver_state.get_term(solver_state.to_solver_uid(*v)),
                        )
                    })
                    .collect();

                if let Some(set) = solver_state.added_instantiations.get(&quantifier.id)
                    && set.contains(&subs)
                {
                    continue;
                }
                solver_state
                    .added_instantiations
                    .entry(quantifier.id)
                    .or_default()
                    .insert(subs.clone());

                // Verified (`Instance::new`): substitute into the quantifier's body. Its
                // precondition `inst_pre` (the quantifier and the matched terms are
                // well-formed) is an obligation here, unchecked by Verus.
                let quant = solver_state.get_term(quantifier.id);
                let substitution = Substitution::new(subs);
                let instance = Instance::new(&mut solver_state.context, &quant, &substitution);
                deferred_instantiations.push_back(DeferredInstantiation {
                    instance,
                    quantifier_id: quantifier.id,
                });
            }
        }
    }

    PendingInstantiations {
        deferred_instantiations,
        deferred_skolemizations,
        skolemized_quantifier_idxs,
    }
}

/// Materializes the next pending instantiation or skolemization.
/// This does the expensive work: insert_predecessor, cnf_tseitin, proof steps.
/// Returns None if there's nothing left to materialize.
/// `glue` is the solver's glue (`Glue::tracks` the solver state's cache).
pub(crate) fn materialize_next(
    pending: &mut PendingInstantiations,
    solver_state: &mut SolverState,
    proof_tracer: &Rc<RefCell<SMTProofTracer>>,
    glue: &Glue,
) -> Option<Vec<QuantifierInstance>> {
    let ddsmt = solver_state.ddsmt;
    let lazy_dt = solver_state.lazy_dt;

    // Skolemizations first
    if let Some(deferred) = pending.deferred_skolemizations.pop_front() {
        let results = process_deferred_skolemizations(
            vec![deferred],
            solver_state,
            proof_tracer,
            ddsmt,
            lazy_dt,
        );
        return Some(results);
    }

    // Then instantiations
    if let Some(deferred) = pending.deferred_instantiations.pop_front() {
        let results = process_deferred_instantiations(
            vec![deferred],
            solver_state,
            proof_tracer,
            glue,
            ddsmt,
            lazy_dt,
        );
        return Some(results);
    }

    None
}

fn process_deferred_skolemizations(
    deferred_skolemizations: Vec<DeferredSkolemization>,
    solver_state: &mut SolverState,
    proof_tracer: &Rc<RefCell<SMTProofTracer>>,
    ddsmt: bool,
    lazy_dt: bool,
) -> Vec<QuantifierInstance> {
    let mut results = vec![];
    for DeferredSkolemization {
        skolem,
        skolem_vars,
        is_exists,
        literal,
    } in deferred_skolemizations
    {
        let reduced_skolem: Term = skolem.let_elim(&mut solver_state.context);
        let reduced_skolem = reduced_skolem.nnf(solver_state);
        let additional_constraints =
            check_for_function_bool(&reduced_skolem, solver_state, true, ddsmt, lazy_dt);

        solver_state.insert_predecessor(&reduced_skolem, None, None, true);

        // Must do Tseitin *before* allocating the skolem literal — see comment on instantiation path
        let clauses = reduced_skolem.cnf_tseitin(solver_state);

        debug_println!(26, 0, "(assert {})", reduced_skolem);

        let quantifier_dimacs_literal = if is_exists { literal } else { -literal };
        let reduced_skolem_literal = solver_state.get_lit_from_term(&reduced_skolem);
        // Must happen *after* `cnf_tseitin` so Tseitin literals are registered first
        let skolem_literal = if skolem.uid() != reduced_skolem.uid() {
            solver_state.get_or_allocate_lit_for_term(&skolem)
        } else {
            0
        };

        proof_tracer
            .borrow_mut()
            .push_skolem_or_instantiation_derivation(
                quantifier_dimacs_literal,
                skolem_literal,
                &skolem,
                reduced_skolem_literal,
                &reduced_skolem,
                ProofStepType::Skolemization {
                    parent_term: literal,
                    skolem_vars,
                },
            );

        let skolem_imp = vec![-quantifier_dimacs_literal, reduced_skolem_literal];
        let mut skolem_clauses = vec![skolem_imp];

        for clause in clauses {
            let mut c = clause.0;
            if push_literal_if_not_tautology(&mut c, -reduced_skolem_literal) {
                proof_tracer
                    .borrow_mut()
                    .add_theory_clause(&c, Theory::Boolean);
                skolem_clauses.push(c);
            }
        }

        for clause in additional_constraints {
            let mut c = clause;
            if push_literal_if_not_tautology(&mut c, -reduced_skolem_literal) {
                proof_tracer
                    .borrow_mut()
                    .add_theory_clause(&c, Theory::Boolean);
                skolem_clauses.push(c);
            }
        }

        results.push(QuantifierInstance::Skolemization {
            clauses: skolem_clauses,
        });
    }
    results
}

fn process_deferred_instantiations(
    deferred_instantiations: Vec<DeferredInstantiation>,
    solver_state: &mut SolverState,
    proof_tracer: &Rc<RefCell<SMTProofTracer>>,
    glue: &Glue,
    ddsmt: bool,
    lazy_dt: bool,
) -> Vec<QuantifierInstance> {
    let mut results = vec![];
    for DeferredInstantiation {
        instance,
        quantifier_id,
    } in deferred_instantiations
    {
        // Verified (`instance_clauses`): the NNF of the instance (negated for `exists`), its
        // registration, its Tseitin definitions, and the guarded top clause. The top literal is
        // asserted only when the quantifier holds (`quantifier => body`); the Tseitin clauses only
        // define fresh variables and are valid regardless, so they stay ungated. Gating every
        // clause instead (as the skolemization path does) suppresses all propagation of the
        // body's structure until the top literal is decided, which badly hurts search.
        let mut clauses = ClauseBuf::new(&solver_state.cnf_cache);
        let (terms, lits) = instance_clauses(glue, solver_state, &instance, &mut clauses);

        debug_println!(
            22,
            0,
            "We are adding the instantiation {} for quantifier {}",
            terms.t().clone(),
            solver_state.get_term(quantifier_id),
        );
        debug_println!(26, 4, "(assert {})", terms.nnf().clone());

        proof_tracer
            .borrow_mut()
            .push_skolem_or_instantiation_derivation(
                lits.quantifier,
                lits.subst,
                terms.t(),
                lits.nnf,
                terms.nnf(),
                ProofStepType::Instantiation,
            );
        proof_tracer.borrow_mut().push_steps(
            clauses.clauses(),
            ProofStepType::TheoryClause(Theory::Boolean),
        );

        let k = clauses.len();
        if ddsmt {
            // `--ddsmt` is outside the verified configuration.
            let additional =
                check_for_function_bool(terms.nnf(), solver_state, true, ddsmt, lazy_dt);
            clauses.extend_unproved(additional);
        } else {
            instance_side(solver_state, &terms, lazy_dt, &mut clauses);
        }
        proof_tracer.borrow_mut().push_steps(
            &clauses.clauses()[k..],
            ProofStepType::TheoryClause(Theory::Background),
        );

        results.push(QuantifierInstance::Instantiation { clauses });
    }
    results
}
