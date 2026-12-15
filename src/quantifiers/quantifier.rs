// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Instantiation of quantifiers

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use crate::cnf::{CNFConversion, push_literal_if_not_tautology};
use crate::egraphs::PatternId;
use crate::preprocess::check_for_function_bool;
use crate::proof::{ProofStepType, SMTProofTracer, Theory};
use crate::quantifiers::skolem::skolemize;
use crate::solver_state::SolverState;
use crate::solver_types::Polarity;
use crate::utils::{DeterministicHashMap, DeterministicHashSet};

use crate::debug_println;
use yaspar_ir::ast::{
    ATerm, LetElim, Local, Repr, Sort, Str, Substitute, Substitution, Term, TermAllocator,
};

#[derive(Debug, Clone)]
pub(crate) enum QuantifierInstance {
    Instantiation { clauses: Vec<Vec<i32>> },
    Skolemization { clauses: Vec<Vec<i32>> },
}

pub(crate) struct DeferredInstantiation {
    substituted_term: Term,
    is_exists: bool,
    literal: i32,
    quantifier_id: u64,
    /// One more than the largest generation of the terms of the match.
    generation: u32,
}

struct DeferredSkolemization {
    quantifier_id: u64,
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
    // Nothing below adds quantifiers: take the list for the round instead of cloning it.
    let quantifiers = std::mem::take(&mut solver_state.quantifiers);

    // The assigned quantifiers: (index, literal, polarity).
    // If an odd number of these is true (i.e., XOR true) -> skolemize;
    // if an even number of these is true (i.e., XOR false) -> instantiate.
    let assigned: Vec<(usize, i32, bool)> = quantifiers
        .iter()
        .enumerate()
        .filter_map(|(i, quantifier)| {
            let literal = solver_state.get_lit_from_u64(quantifier.id);
            assert!(literal != 0); // todo: note I think this should actually always be positive but not sure
            let assignment = assignments
                .get(literal.unsigned_abs() as usize)
                .copied()
                .unwrap_or(0);
            let is_exists = quantifier.polarity == Polarity::Existential;
            (assignment != 0).then_some((i, literal, (assignment > 0) ^ (literal > 0) ^ is_exists))
        })
        .collect();

    // With relevancy, only relevant terms are matched: bring the marks up to date.
    solver_state.egraph.propagate_relevancy();
    // Match the multi-patterns of all quantifiers to instantiate in one batched pass; the loop
    // below takes the matches in the same order.
    let multipatterns: Vec<&[PatternId]> = assigned
        .iter()
        .filter(|&&(_, _, polarity)| !polarity)
        .flat_map(|&(i, _, _)| quantifiers[i].triggers.iter().map(Vec::as_slice))
        .collect();
    let mut round_matches = solver_state
        .egraph
        .match_multipatterns(&multipatterns)
        .into_iter();

    let mut skolemized_quantifier_idxs = vec![];
    let mut deferred_skolemizations: VecDeque<DeferredSkolemization> = VecDeque::new();
    let mut deferred_instantiations: VecDeque<DeferredInstantiation> = VecDeque::new();

    // `i` indexes `quantifiers`, so we can update quantifiers[i].skolemized after the loop
    for &(i, quantifier_literal, quantifier_polarity) in &assigned {
        let quantifier = &quantifiers[i];
        debug_println!(
            19,
            0,
            "We have the quantifier {}",
            solver_state.get_term(quantifier.id)
        );
        let quantifier_is_exists = quantifier.polarity == Polarity::Existential;

        // if the quantifier has positive polarity or we are doing ddsmt optimizations, and we haven't skolemized it yet, then we skolemize it
        if allow_skolemization && (quantifier_polarity || eager_skolem) && !quantifier.skolemized {
            skolemized_quantifier_idxs.push(i);

            let term = solver_state.get_term(quantifier.id);
            let (skolem, skolem_vars) =
                skolemize(&term, &mut solver_state.context, quantifier_is_exists);

            deferred_skolemizations.push_back(DeferredSkolemization {
                quantifier_id: quantifier.id,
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
        for matches in round_matches.by_ref().take(triggers.len()) {
            // The positions of the body variables in the match rows. Bound variables that do not
            // occur in the body are dropped, so matches that differ only in them (e.g. every
            // match of a ground body) share one instance.
            let body_vars: Vec<(usize, &Local)> = matches
                .variables
                .iter()
                .enumerate()
                .filter(|(_, var)| quantifier.body_locals.contains(*var))
                .collect();
            for row in matches.rows() {
                // Convert the match into a (Local -> Term) map for substitution.
                let subs: DeterministicHashMap<Local, Term> = body_vars
                    .iter()
                    .map(|&(position, var)| {
                        (
                            var.clone(),
                            solver_state.get_term(solver_state.to_solver_uid(row[position])),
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

                let generation = if solver_state.max_generation > 0 {
                    1 + subs
                        .values()
                        .map(|t| {
                            solver_state
                                .term_generation
                                .get(&t.uid())
                                .copied()
                                .unwrap_or(0)
                        })
                        .max()
                        .unwrap_or(0)
                } else {
                    0
                };
                let term = solver_state.get_term(quantifier.body);
                let substitution = Substitution::new(subs);
                let substituted_term = term.subst(&substitution, &mut solver_state.context);
                let deferred = DeferredInstantiation {
                    substituted_term,
                    is_exists: quantifier_is_exists,
                    literal: quantifier_literal,
                    quantifier_id: quantifier.id,
                    generation,
                };
                if solver_state.max_generation > 0 && generation > solver_state.generation_limit {
                    solver_state.lazy_instantiations.push(deferred);
                } else {
                    deferred_instantiations.push_back(deferred);
                }
            }
        }
    }

    solver_state.quantifiers = quantifiers;
    if solver_state.max_generation > 0 {
        // shallow instances first (a stable sort keeps the match order otherwise)
        deferred_instantiations
            .make_contiguous()
            .sort_by_key(|d| d.generation);
    }
    PendingInstantiations {
        deferred_instantiations,
        deferred_skolemizations,
        skolemized_quantifier_idxs,
    }
}

/// Raise the generation limit to admit the shallowest delayed instances, and return them.
/// Returns `None` if no instance is delayed.
pub(crate) fn release_lazy_instantiations(
    solver_state: &mut SolverState,
) -> Option<PendingInstantiations> {
    let lowest = solver_state
        .lazy_instantiations
        .iter()
        .map(|d| d.generation)
        .min()?;
    let step = (solver_state.max_generation / 2).max(1);
    let limit = (solver_state.generation_limit + step).max(lowest);
    solver_state.generation_limit = limit;
    let (mut released, delayed): (Vec<_>, Vec<_>) =
        std::mem::take(&mut solver_state.lazy_instantiations)
            .into_iter()
            .partition(|d| d.generation <= limit);
    solver_state.lazy_instantiations = delayed;
    released.sort_by_key(|d| d.generation);
    Some(PendingInstantiations {
        deferred_instantiations: released.into(),
        deferred_skolemizations: VecDeque::new(),
        skolemized_quantifier_idxs: Vec::new(),
    })
}

/// Give the terms of `term` that are not in the e-graph yet the generation `generation`.
fn record_generation(solver_state: &mut SolverState, term: &Term, generation: u32) {
    let mut stack = vec![term.clone()];
    while let Some(t) = stack.pop() {
        let uid = t.uid();
        if solver_state.is_registered(uid) || solver_state.term_generation.contains_key(&uid) {
            continue;
        }
        solver_state.term_generation.insert(uid, generation);
        if matches!(t.repr(), ATerm::Forall(..) | ATerm::Exists(..)) {
            continue;
        }
        stack.extend(t.repr().sub_terms().cloned());
    }
}

/// Materializes the next pending instantiation or skolemization.
/// This does the expensive work: insert_predecessor, cnf_tseitin, proof steps.
/// Returns None if there's nothing left to materialize.
pub(crate) fn materialize_next(
    pending: &mut PendingInstantiations,
    solver_state: &mut SolverState,
    proof_tracer: &Rc<RefCell<SMTProofTracer>>,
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
        quantifier_id,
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
        solver_state.relevancy.add_axioms(&additional_constraints);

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

        add_relevancy_body(
            solver_state,
            quantifier_id,
            quantifier_dimacs_literal,
            &reduced_skolem,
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
    ddsmt: bool,
    lazy_dt: bool,
) -> Vec<QuantifierInstance> {
    let mut results = vec![];
    for DeferredInstantiation {
        substituted_term,
        is_exists,
        literal,
        quantifier_id,
        generation,
    } in deferred_instantiations
    {
        let t = if is_exists {
            solver_state.context.not(substituted_term)
        } else {
            substituted_term
        };

        debug_println!(
            22,
            0,
            "We are adding the instantiation {} for quantifier {}",
            t.clone(),
            solver_state.get_term(quantifier_id),
        );

        let let_elim_term = t.let_elim(&mut solver_state.context);

        let nnf_term = let_elim_term.nnf(solver_state);

        debug_println!(26, 4, "(assert {})", nnf_term.clone());

        if solver_state.max_generation > 0 {
            record_generation(solver_state, &nnf_term, generation);
        }
        solver_state.insert_predecessor(&nnf_term, None, None, true);

        let cnf_term = nnf_term.cnf_tseitin(solver_state);

        let mut raw_clauses: Vec<Vec<i32>> = cnf_term
            .into_iter()
            .map(|x| x.into_iter().collect::<Vec<_>>())
            .collect();

        let quantifier_dimacs_literal = if is_exists { -literal } else { literal };
        add_relevancy_body(
            solver_state,
            quantifier_id,
            quantifier_dimacs_literal,
            &nnf_term,
        );
        let nnf_term_literal = solver_state.get_lit_from_term(&nnf_term);
        // Must happen *after* `cnf_tseitin` so Tseitin literals are registered first
        let subst_literal = if t.uid() != nnf_term.uid() {
            solver_state.get_or_allocate_lit_for_term(&t)
        } else {
            0
        };

        proof_tracer
            .borrow_mut()
            .push_skolem_or_instantiation_derivation(
                quantifier_dimacs_literal,
                subst_literal,
                &t,
                nnf_term_literal,
                &nnf_term,
                ProofStepType::Instantiation,
            );

        // Assert the body only when the quantifier holds (`quantifier => body`).
        // `cnf_tseitin` appends, as its final clause, a unit clause asserting the
        // top literal unconditionally; guarding just that clause (turning it into
        // the implication `-quantifier \/ top`) is enough for soundness. The
        // remaining clauses only define fresh Tseitin variables and are valid
        // regardless of the quantifier, so they stay ungated. Gating every clause
        // instead (as the skolemization path does) suppresses all propagation of
        // the body's structure until the top literal is decided, which badly
        // hurts search.
        let top = raw_clauses
            .pop()
            .expect("cnf_tseitin always emits the top-level clause");
        debug_assert_eq!(top, vec![nnf_term_literal]);
        raw_clauses.push(vec![-quantifier_dimacs_literal, nnf_term_literal]);

        proof_tracer
            .borrow_mut()
            .push_steps(&raw_clauses, ProofStepType::TheoryClause(Theory::Boolean));

        let additional_constraints =
            check_for_function_bool(&nnf_term, solver_state, true, ddsmt, lazy_dt);
        solver_state.relevancy.add_axioms(&additional_constraints);
        proof_tracer.borrow_mut().push_steps(
            &additional_constraints,
            ProofStepType::TheoryClause(Theory::Background),
        );

        let mut clauses = raw_clauses;
        clauses.extend(additional_constraints);

        results.push(QuantifierInstance::Instantiation { clauses });
    }
    results
}

/// Record `body`, the body of an instance or skolemization of `quantifier` that holds when `gate`
/// is true, for relevancy.
fn add_relevancy_body(solver_state: &mut SolverState, quantifier: u64, gate: i32, body: &Term) {
    if !solver_state.relevancy.enabled {
        return;
    }
    solver_state.relevancy.add_body(quantifier, gate, body);
    if let Some(&id) = solver_state.id_map.get_by_left(&body.uid()) {
        solver_state.egraph.add_relevant_when_true(id);
    }
}
