// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Z3-style relevancy for problems with quantifiers (`--relevancy`).
//!
//! Relevancy restricts the search to the part of the formula the current assignment needs. Every
//! assigned literal still reaches the theories; relevancy decides what to split on next and which
//! terms e-matching sees.
//!
//! - Boolean relevancy (this module). The Boolean structure of the input assertions and of every
//!   instance and skolemization body is *gated*. Relevancy flows down from the input assertions
//!   through the current assignment: a relevant true `or` (false `and`) makes one true (false)
//!   child relevant, otherwise all of its children; `not` and `=>` pass it on to their children;
//!   a relevant assigned quantifier makes the body of each of its instances relevant once the
//!   instance's gate, the quantifier literal, is true. A mark is made at the current decision
//!   level and undone on backtracking past it. Instance bodies, whose cause (the instance clause)
//!   is permanent, are marked again after a backtrack if their quantifier is still relevant.
//! - Term relevancy in the e-graph (`egraphs::basic::egraph::relevancy`): e-matching only uses
//!   relevant terms.
//!
//! The decisions are Z3's relevancy case splits: an unassigned relevant atom, or a child that
//! justifies a relevant true `or` (false `and`) that has none. Relevant terms of the input come
//! first, then those of instance bodies (Z3's two case-split queues). Then each clause outside the
//! gated structure (datatype and `ite` axioms, theory lemmas) must get a true literal, and the
//! relevant e-graph terms with an unassigned literal are split on. When nothing relevant is left,
//! the assignment so far is checked as a model (theories and an instantiation round), as cvc5
//! does with its justification heuristic. If the check adds nothing, the search is done: later
//! assignments are only recorded, and given to the theories after a backtrack or at a complete
//! model. Every `DECISIONS_PER_ROUND` relevancy decisions an instantiation round also runs on the
//! partial assignment, as Z3 instantiates during the search.

use crate::cadical_propagator::CustomExternalPropagator;
use crate::utils::{FastDeterministicHashMap, FastDeterministicHashSet};
use cadical_sys::ExternalPropagator;
use yaspar_ir::ast::alg::CheckIdentifier;
use yaspar_ir::ast::{ATerm, IdentifierKind, Repr, Term};

/// Relevancy decisions between two instantiation rounds on the partial assignment.
const DECISIONS_PER_ROUND: u64 = 1000;

/// Relevant terms in marking order, scanned for case splits from `head`.
#[derive(Default)]
struct DecisionQueue {
    terms: Vec<u64>,
    head: usize,
}

/// The decision state when a decision level was entered.
struct Scope {
    /// Length and head of the input queue.
    input: (usize, usize),
    /// Length and head of the search queue.
    search: (usize, usize),
    axiom_head: usize,
}

/// The state of Boolean relevancy.
#[derive(Default)]
pub struct Relevancy {
    /// Whether relevancy is on: `--relevancy` was given and the problem has quantifiers.
    pub(crate) enabled: bool,
    /// Term uids inside gated Boolean structure: connectives, atoms and quantifiers.
    gated: FastDeterministicHashSet<u64>,
    /// The input assertions, marked relevant at level 0 when the search starts.
    pub(crate) input_roots: Vec<u64>,
    /// Whether the input assertions have been marked.
    started: bool,
    /// The relevant terms.
    relevant: FastDeterministicHashSet<u64>,
    /// (level, term) of each relevancy mark.
    trail: Vec<(usize, u64)>,
    /// Relevant terms whose variable existed when the search started.
    input_queue: DecisionQueue,
    /// Relevant terms whose variable was created during the search (instance and skolem
    /// bodies): split on only when the input queue has nothing to split on.
    search_queue: DecisionQueue,
    /// The first variable created during the search, or 0 before the first decision.
    first_search_var: i32,
    /// The decision state when each decision level was entered (index = level - 1).
    scopes: Vec<Scope>,
    /// Clauses outside the gated structure (datatype and `ite` axioms, theory lemmas): the
    /// relevant part of an assignment is justified only once each of them has a true literal.
    axioms: Vec<Vec<i32>>,
    /// Theory lemmas learnt since the axioms were last scanned, appended to `axioms` then.
    new_theory_lemmas: Vec<Vec<i32>>,
    /// The axioms before this index had a true literal when it was advanced.
    axiom_head: usize,
    /// Axioms (by index) with an unassigned datatype tester. They are split on only after a
    /// partial-model check that added nothing, as Z3 splits datatypes in its final check.
    deferred_splits: Vec<usize>,
    /// The axioms in `deferred_splits`.
    deferred_split_set: FastDeterministicHashSet<usize>,
    /// The deferred splits before this index are satisfied (until the next backtrack).
    deferred_split_head: usize,
    /// Whether the decisions complete the deferred splits after a partial-model check.
    splitting_deferred: bool,
    /// Per variable: whether it is a datatype tester, once computed.
    is_tester: Vec<Option<bool>>,
    /// Per variable: its last value (phase saving for relevancy decisions).
    saved_phase: Vec<Option<bool>>,
    /// Per variable: relevant true `or`s (false `and`s) without a justifying child, waiting for a
    /// child with this variable to get a value.
    watches: FastDeterministicHashMap<u32, Vec<u64>>,
    /// Per quantifier uid: (gate literal, body uid) of each of its instances and skolemizations.
    bodies: FastDeterministicHashMap<u64, Vec<(i32, u64)>>,
    /// Bodies recorded since the propagator last marked them: (quantifier, gate, body).
    new_bodies: Vec<(u64, i32, u64)>,
    /// (level, quantifier) of each instance body marked relevant.
    body_marks: Vec<(usize, u64)>,
    /// Per variable: whether its assignment has been given to the theories.
    processed: Vec<bool>,
    /// (level, variable) of each assignment given to the theories.
    processed_trail: Vec<(usize, u32)>,
    /// Whether the relevant part of the current partial assignment passed the model check, so
    /// the search is done (cvc5's `d_found_solution`).
    partial_model_found: bool,
    /// Literals assigned while `partial_model_found` was set, not yet given to the theories.
    skipped: Vec<i32>,
    /// Relevancy decisions since the last instantiation round on the partial assignment.
    decisions_since_round: u64,
}

impl Relevancy {
    /// Turn relevancy on with the input assertions `roots`.
    pub fn enable(&mut self, roots: &[Term]) {
        self.enabled = true;
        for root in roots {
            self.gate(root);
            self.input_roots.push(root.uid());
        }
    }

    fn is_relevant(&self, uid: u64) -> bool {
        self.relevant.contains(&uid)
    }

    /// Mark the Boolean structure of `term` as gated.
    fn gate(&mut self, term: &Term) {
        let mut stack = vec![term.clone()];
        while let Some(t) = stack.pop() {
            if !self.gated.insert(t.uid()) {
                continue;
            }
            match t.repr() {
                ATerm::And(xs) | ATerm::Or(xs) => stack.extend(xs.iter().cloned()),
                ATerm::Not(x) | ATerm::Annotated(x, _) => stack.push(x.clone()),
                ATerm::Implies(xs, y) => {
                    stack.extend(xs.iter().cloned());
                    stack.push(y.clone());
                }
                _ => {}
            }
        }
    }

    /// Record clauses that are not Tseitin clauses of gated structure.
    pub fn add_axioms(&mut self, clauses: &[Vec<i32>]) {
        if self.enabled {
            self.axioms.extend(clauses.iter().cloned());
        }
    }

    /// Record a theory lemma.
    pub(crate) fn add_theory_lemma(&mut self, clause: &[i32]) {
        if self.enabled {
            self.new_theory_lemmas.push(clause.to_vec());
        }
    }

    /// Record the body of a new instance or skolemization of `quantifier`, gated by `gate`.
    pub(crate) fn add_body(&mut self, quantifier: u64, gate: i32, body: &Term) {
        if !self.enabled {
            return;
        }
        self.gate(body);
        self.bodies
            .entry(quantifier)
            .or_default()
            .push((gate, body.uid()));
        self.new_bodies.push((quantifier, gate, body.uid()));
    }

    fn set_processed(&mut self, var: u32, level: usize) {
        let i = var as usize;
        if self.processed.len() <= i {
            self.processed.resize(i * 2 + 16, false);
        }
        self.processed[i] = true;
        self.processed_trail.push((level, var));
    }

    fn save_phase(&mut self, lit: i32) {
        let i = lit.unsigned_abs() as usize;
        if self.saved_phase.len() <= i {
            self.saved_phase.resize(i * 2 + 16, None);
        }
        self.saved_phase[i] = Some(lit > 0);
    }

    fn queue(&mut self, search: bool) -> &mut DecisionQueue {
        if search {
            &mut self.search_queue
        } else {
            &mut self.input_queue
        }
    }
}

impl CustomExternalPropagator {
    /// The value of `lit` in the current assignment.
    fn lit_value(&self, lit: i32) -> Option<bool> {
        match *self.assignments.get(lit.unsigned_abs() as usize)? {
            0 => None,
            a => Some((a > 0) == (lit > 0)),
        }
    }

    /// The literal of the term with uid `uid`.
    fn term_lit(&self, uid: u64) -> Option<i32> {
        self.solver_state.get_lit_from_u64_safe(uid)
    }

    /// The value of the term with uid `uid` in the current assignment.
    fn term_value(&self, uid: u64) -> Option<bool> {
        self.term_lit(uid).and_then(|l| self.lit_value(l))
    }

    /// The literal of `lit`'s variable with its saved phase (positive if none is saved).
    fn with_saved_phase(&self, lit: i32) -> i32 {
        let var = lit.abs();
        let phase = self.solver_state.relevancy.saved_phase.get(var as usize);
        if phase.copied().flatten().unwrap_or(true) {
            var
        } else {
            -var
        }
    }

    /// Give the assignment of `var` to the e-graph if that has not been done (it was skipped after
    /// a partial model was found). The arithmetic solver gets it with the skipped assignments.
    fn process_var(&mut self, var: u32) {
        let relevancy = &self.solver_state.relevancy;
        if relevancy
            .processed
            .get(var as usize)
            .copied()
            .unwrap_or(false)
        {
            return;
        }
        let Some(value) = self.lit_value(var as i32) else {
            return;
        };
        let lit = if value { var as i32 } else { -(var as i32) };
        let level = self.decision_level;
        self.solver_state.relevancy.set_processed(var, level);
        self.theory_process(lit, false);
    }

    /// Mark the input assertions relevant at level 0, once.
    fn mark_input_roots(&mut self) {
        if self.solver_state.relevancy.started {
            return;
        }
        self.solver_state.relevancy.started = true;
        let roots = std::mem::take(&mut self.solver_state.relevancy.input_roots);
        for &root in &roots {
            let relevancy = &mut self.solver_state.relevancy;
            if relevancy.gated.contains(&root) && relevancy.relevant.insert(root) {
                relevancy.trail.push((0, root));
                if self.term_value(root).is_some() {
                    self.apply_rules(vec![root]);
                }
            }
        }
        self.solver_state.relevancy.input_roots = roots;
    }

    /// Mark the terms `uids` relevant at the current level, and what that makes relevant.
    fn mark_relevant(&mut self, uids: Vec<u64>) {
        let mut stack = uids;
        while let Some(uid) = stack.pop() {
            let relevancy = &mut self.solver_state.relevancy;
            if !relevancy.gated.contains(&uid) || !relevancy.relevant.insert(uid) {
                continue;
            }
            relevancy.trail.push((self.decision_level, uid));
            let lit = self.term_lit(uid);
            let first_search_var = self.solver_state.relevancy.first_search_var;
            let search = first_search_var > 0 && lit.is_some_and(|l| l.abs() >= first_search_var);
            self.solver_state.relevancy.queue(search).terms.push(uid);
            if let Some(lit) = lit
                && self.lit_value(lit).is_some()
            {
                self.process_var(lit.unsigned_abs());
                self.apply_rule(uid, &mut stack);
            }
        }
    }

    /// Apply the relevancy rule of each of `uids` (relevant and assigned terms).
    fn apply_rules(&mut self, uids: Vec<u64>) {
        let mut stack = Vec::new();
        for uid in uids {
            self.apply_rule(uid, &mut stack);
        }
        self.mark_relevant(stack);
    }

    /// The term `uid` is relevant and assigned: push the children it makes relevant onto
    /// `stack`.
    fn apply_rule(&mut self, uid: u64, stack: &mut Vec<u64>) {
        let Some(value) = self.term_value(uid) else {
            return;
        };
        let term = self.solver_state.get_term(uid);
        match term.repr() {
            ATerm::Not(x) | ATerm::Annotated(x, _) => stack.push(x.uid()),
            ATerm::Or(xs) | ATerm::And(xs) => {
                let is_or = matches!(term.repr(), ATerm::Or(_));
                // a false `or` (true `and`) needs every child
                if value != is_or {
                    stack.extend(xs.iter().map(|x| x.uid()));
                    return;
                }
                // a true `or` (false `and`) needs one child with that value
                let relevancy = &self.solver_state.relevancy;
                if xs.iter().any(|x| {
                    relevancy.is_relevant(x.uid()) && self.term_value(x.uid()) == Some(value)
                }) {
                    return;
                }
                if let Some(x) = xs.iter().find(|x| self.term_value(x.uid()) == Some(value)) {
                    stack.push(x.uid());
                    return;
                }
                for x in xs.iter() {
                    if let Some(lit) = self.term_lit(x.uid()) {
                        let watches = &mut self.solver_state.relevancy.watches;
                        let watching = watches.entry(lit.unsigned_abs()).or_default();
                        if !watching.contains(&uid) {
                            watching.push(uid);
                        }
                    }
                }
            }
            ATerm::Implies(xs, y) => {
                stack.extend(xs.iter().map(|x| x.uid()));
                stack.push(y.uid());
            }
            ATerm::Forall(..) | ATerm::Exists(..) => {
                let bodies = self
                    .solver_state
                    .relevancy
                    .bodies
                    .get(&uid)
                    .cloned()
                    .unwrap_or_default();
                for (gate, body) in bodies {
                    if self.lit_value(gate) == Some(true)
                        && !self.solver_state.relevancy.is_relevant(body)
                    {
                        let level = self.decision_level;
                        self.solver_state.relevancy.body_marks.push((level, uid));
                        stack.push(body);
                    }
                }
            }
            _ => {}
        }
    }

    /// Give an assigned literal to the theories, then propagate relevancy from it.
    pub(crate) fn relevancy_on_assignment(&mut self, lit: i32) {
        self.mark_input_roots();
        let var = lit.unsigned_abs();
        self.solver_state.relevancy.save_phase(lit);
        let reverse = &self.solver_state.cnf_cache.var_map_reverse;
        let mut assigned: Vec<u64> = [reverse.get(&(var as i32)), reverse.get(&-(var as i32))]
            .into_iter()
            .flatten()
            .copied()
            .filter(|&uid| self.solver_state.relevancy.is_relevant(uid))
            .collect();
        let level = self.decision_level;
        self.solver_state.relevancy.set_processed(var, level);
        self.theory_process(lit, true);
        let relevancy = &mut self.solver_state.relevancy;
        if let Some(watching) = relevancy.watches.get_mut(&var) {
            watching.retain(|uid| relevancy.relevant.contains(uid));
            assigned.extend(watching.iter().copied());
        }
        self.apply_rules(assigned);
    }

    /// Record an assignment made after the partial model was found; true if it was recorded
    /// (and must not be given to the theories now).
    pub(crate) fn relevancy_skip_assignment(&mut self, lit: i32) -> bool {
        let relevancy = &mut self.solver_state.relevancy;
        if relevancy.partial_model_found {
            relevancy.skipped.push(lit);
        }
        relevancy.partial_model_found
    }

    /// Give the skipped assignments that still hold to the theories.
    fn process_skipped(&mut self) {
        let relevancy = &mut self.solver_state.relevancy;
        if !relevancy.partial_model_found {
            return;
        }
        relevancy.partial_model_found = false;
        for lit in std::mem::take(&mut relevancy.skipped) {
            if self.lit_value(lit) == Some(true) {
                self.add_lit_to_proof_tracer(lit);
                self.relevancy_on_assignment(lit);
            }
        }
    }

    /// Before a model is checked: give the skipped assignments to the theories, so that accepting
    /// a complete model never relies on relevancy.
    pub(crate) fn relevancy_before_model_check(&mut self) {
        if self.solver_state.relevancy.enabled {
            self.process_skipped();
        }
    }

    /// An instantiation round that matches all terms, not only the relevant ones, for when a
    /// round found nothing to instantiate (cvc5's relevant-all-delay). Returns whether it did.
    pub(crate) fn instantiation_round_over_all_terms(&mut self) -> bool {
        if !self.solver_state.egraph.relevancy_enabled() {
            return false;
        }
        self.solver_state.egraph.match_all_terms(true);
        let started = self.start_quantifier_instantiation_round(true);
        self.solver_state.egraph.match_all_terms(false);
        started
    }

    /// Record the decision state for the decision level just entered.
    pub(crate) fn relevancy_on_new_decision_level(&mut self) {
        let relevancy = &mut self.solver_state.relevancy;
        if !relevancy.enabled {
            return;
        }
        let scope = Scope {
            input: (
                relevancy.input_queue.terms.len(),
                relevancy.input_queue.head,
            ),
            search: (
                relevancy.search_queue.terms.len(),
                relevancy.search_queue.head,
            ),
            axiom_head: relevancy.axiom_head,
        };
        relevancy.scopes.push(scope);
    }

    /// Undo relevancy above `level`, mark again the instance bodies of quantifiers that are
    /// still relevant and assigned, and give the skipped assignments to the theories.
    pub(crate) fn relevancy_on_backtrack(&mut self, level: usize) {
        let relevancy = &mut self.solver_state.relevancy;
        if !relevancy.enabled {
            return;
        }
        relevancy.deferred_split_head = 0;
        relevancy.splitting_deferred = false;
        if let Some(scope) = relevancy.scopes.get(level) {
            for (queue, (len, head)) in [
                (&mut relevancy.input_queue, scope.input),
                (&mut relevancy.search_queue, scope.search),
            ] {
                queue.terms.truncate(len);
                queue.head = head.min(len);
            }
            relevancy.axiom_head = scope.axiom_head;
            relevancy.scopes.truncate(level);
        }
        while let Some(&(l, uid)) = relevancy.trail.last()
            && l > level
        {
            relevancy.trail.pop();
            relevancy.relevant.remove(&uid);
        }
        while let Some(&(l, var)) = relevancy.processed_trail.last()
            && l > level
        {
            relevancy.processed_trail.pop();
            relevancy.processed[var as usize] = false;
        }
        let mut quantifiers = Vec::new();
        while let Some(&(l, quantifier)) = relevancy.body_marks.last()
            && l > level
        {
            relevancy.body_marks.pop();
            quantifiers.push(quantifier);
        }
        quantifiers.retain(|&q| {
            self.solver_state.relevancy.is_relevant(q) && self.term_value(q).is_some()
        });
        quantifiers.sort_unstable();
        quantifiers.dedup();
        // the quantifier rule marks (and records) the bodies again
        self.apply_rules(quantifiers);
        self.process_skipped();
    }

    /// Mark the bodies of new instances whose quantifier is relevant and whose gate is true.
    pub(crate) fn relevancy_on_new_instances(&mut self) {
        if !self.solver_state.relevancy.enabled {
            return;
        }
        let new_bodies = std::mem::take(&mut self.solver_state.relevancy.new_bodies);
        let level = self.decision_level;
        let mut stack = Vec::new();
        for (quantifier, gate, body) in new_bodies {
            let relevancy = &self.solver_state.relevancy;
            if relevancy.is_relevant(quantifier)
                && self.term_value(quantifier).is_some()
                && self.lit_value(gate) == Some(true)
                && !relevancy.is_relevant(body)
            {
                self.solver_state
                    .relevancy
                    .body_marks
                    .push((level, quantifier));
                stack.push(body);
            }
        }
        self.mark_relevant(stack);
    }

    /// The case split the relevant term `uid` needs, if any: itself if it is an unassigned atom
    /// or connective, or a child that justifies it if it is a true `or` (false `and`) without one.
    fn case_split(&self, uid: u64) -> Option<i32> {
        let term = self.solver_state.get_term(uid);
        match term.repr() {
            ATerm::Or(xs) | ATerm::And(xs) => {
                let is_or = matches!(term.repr(), ATerm::Or(_));
                match self.term_value(uid) {
                    None => self.term_lit(uid).map(|l| self.with_saved_phase(l)),
                    Some(value) if value == is_or => {
                        if xs.iter().any(|x| self.term_value(x.uid()) == Some(is_or)) {
                            return None;
                        }
                        // An `or` takes its first unassigned child that is not a negation (the
                        // conclusion of an implication rather than a false guard), a false `and`
                        // its first unassigned negated child (so the atom under it becomes true);
                        // else the first unassigned child.
                        let unassigned =
                            || xs.iter().filter(|x| self.term_value(x.uid()).is_none());
                        let lit = unassigned()
                            .filter(|x| matches!(x.repr(), ATerm::Not(_)) != is_or)
                            .find_map(|x| self.term_lit(x.uid()))
                            .or_else(|| unassigned().find_map(|x| self.term_lit(x.uid())))?;
                        Some(if is_or { lit } else { -lit })
                    }
                    Some(_) => None,
                }
            }
            ATerm::Not(_) | ATerm::Annotated(..) | ATerm::Implies(..) => None,
            _ if self.term_value(uid).is_none() => {
                self.term_lit(uid).map(|l| self.with_saved_phase(l))
            }
            _ => None,
        }
    }

    /// The first case split in the input queue (or the search queue) from its head.
    fn queue_case_split(&mut self, search: bool) -> Option<i32> {
        loop {
            let queue = self.solver_state.relevancy.queue(search);
            let &uid = queue.terms.get(queue.head)?;
            if self.solver_state.relevancy.is_relevant(uid)
                && let Some(lit) = self.case_split(uid)
            {
                return Some(lit);
            }
            self.solver_state.relevancy.queue(search).head += 1;
        }
    }

    /// The first unassigned literal of an axiom without a true literal. Axioms with an unassigned
    /// datatype tester are deferred.
    fn axiom_case_split(&mut self) -> Option<i32> {
        let relevancy = &mut self.solver_state.relevancy;
        relevancy.axioms.append(&mut relevancy.new_theory_lemmas);
        loop {
            let relevancy = &self.solver_state.relevancy;
            let index = relevancy.axiom_head;
            let axiom = relevancy.axioms.get(index)?;
            if !axiom.iter().any(|&l| self.lit_value(l) == Some(true)) {
                let unassigned: Vec<i32> = axiom
                    .iter()
                    .copied()
                    .filter(|&l| self.lit_value(l).is_none())
                    .collect();
                if unassigned.iter().any(|&l| self.is_tester(l)) {
                    let relevancy = &mut self.solver_state.relevancy;
                    if relevancy.deferred_split_set.insert(index) {
                        relevancy.deferred_splits.push(index);
                    }
                } else if let Some(&lit) = unassigned.first() {
                    return Some(lit);
                }
                // with all literals false, CaDiCaL finds the conflict
            }
            self.solver_state.relevancy.axiom_head += 1;
        }
    }

    /// The first unassigned literal of a relevant e-graph term, in marking order.
    fn term_case_split(&mut self) -> Option<i32> {
        while let Some(term) = self.solver_state.egraph.relevant_term_at_cursor() {
            let uid = self.solver_state.to_solver_uid(term);
            if let Some(&lit) = self.solver_state.cnf_cache.var_map.get(&uid)
                && lit < self.last_observed_var
                && self.lit_value(lit).is_none()
            {
                return Some(self.with_saved_phase(lit));
            }
            self.solver_state.egraph.advance_relevant_cursor();
        }
        None
    }

    /// Whether `lit` is a datatype tester `(_ is C t)` or its negation.
    fn is_tester(&mut self, lit: i32) -> bool {
        let var = lit.unsigned_abs() as usize;
        if let Some(&Some(is_tester)) = self.solver_state.relevancy.is_tester.get(var) {
            return is_tester;
        }
        let is_tester = self
            .solver_state
            .get_term_from_lit_safe(var as i32)
            .is_some_and(|t| match t.repr() {
                ATerm::App(f, args, _) => {
                    args.len() == 1 && matches!(f.get_kind(), Some(IdentifierKind::Is(_)))
                }
                _ => false,
            });
        let cache = &mut self.solver_state.relevancy.is_tester;
        if cache.len() <= var {
            cache.resize(var * 2 + 16, None);
        }
        cache[var] = Some(is_tester);
        is_tester
    }

    /// The first unassigned literal of a deferred split that is not satisfied. The satisfied
    /// splits at the front are passed until the next backtrack.
    fn deferred_case_split(&mut self) -> Option<i32> {
        let relevancy = &self.solver_state.relevancy;
        let mut head = relevancy.deferred_split_head;
        let mut at_front = true;
        let mut decision = None;
        for i in relevancy.deferred_split_head..relevancy.deferred_splits.len() {
            let axiom = &relevancy.axioms[relevancy.deferred_splits[i]];
            if !axiom.iter().any(|&l| self.lit_value(l) == Some(true)) {
                decision = axiom.iter().copied().find(|&l| self.lit_value(l).is_none());
                if decision.is_some() {
                    break;
                }
                // with all literals false, CaDiCaL finds the conflict
                at_front = false;
            }
            if at_front {
                head = i + 1;
            }
        }
        self.solver_state.relevancy.deferred_split_head = head;
        decision
    }

    /// The next relevancy decision, or 0 to leave the decision to the SAT solver.
    pub(crate) fn relevancy_decide(&mut self) -> i32 {
        if !self.solver_state.relevancy.enabled {
            return 0;
        }
        self.mark_input_roots();
        if self.solver_state.relevancy.first_search_var == 0 {
            self.solver_state.relevancy.first_search_var = self.last_observed_var.max(1);
        }
        if self.solver_state.relevancy.decisions_since_round >= DECISIONS_PER_ROUND
            && !self.materializing_quantifiers
            && self.disequalities.borrow().is_empty()
            && self.pending.is_none()
        {
            self.solver_state.relevancy.decisions_since_round = 0;
            if self.start_quantifier_instantiation_round(false) {
                self.materialize_pending(0);
            }
        }
        self.solver_state.relevancy.decisions_since_round += 1;
        if let Some(lit) = self
            .queue_case_split(false)
            .or_else(|| self.queue_case_split(true))
            .or_else(|| self.axiom_case_split())
            .or_else(|| self.term_case_split())
        {
            return lit;
        }
        // Nothing relevant is left to decide. After a partial-model check that added nothing,
        // the deferred datatype splits are completed without another check in between.
        if self.solver_state.relevancy.splitting_deferred {
            if let Some(lit) = self.deferred_case_split() {
                return lit;
            }
            self.solver_state.relevancy.splitting_deferred = false;
        }
        if !self.solver_state.relevancy.partial_model_found && !self.materializing_quantifiers {
            let partial_model: Vec<i32> = (1..self.assignments.len())
                .filter_map(|var| {
                    let value = self.assignments[var];
                    (value != 0).then_some(if value > 0 { var as i32 } else { -(var as i32) })
                })
                .collect();
            if ExternalPropagator::cb_check_found_model(self, &partial_model) {
                if let Some(lit) = self.deferred_case_split() {
                    self.solver_state.relevancy.splitting_deferred = true;
                    return lit;
                }
                self.solver_state.relevancy.partial_model_found = true;
            }
        }
        0
    }
}
