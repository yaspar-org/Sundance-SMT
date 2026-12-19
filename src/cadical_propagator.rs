// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use crate::arithmetic::incremental_solver::PartialCheckResult;
use crate::arithmetic::incremental_solver::translation::{
    ArithTranslator, CheckOutcome, PartialOutcome,
};
use crate::arithmetic::lia::config::SolverConfig;
use crate::arithmetic::lp::{ArithResult, ArithSolver, check_integer_constraints_satisfiable};
use crate::arithmetic::nelsonoppen::nelson_oppen_trichotomy;
use crate::debug_println;
use crate::egraphs::EgraphTrait;
use crate::egraphs::traits::Conflict;
use crate::log::is_important;
use crate::proof::{SMTProofTracer, Theory};
use crate::quantifiers::quantifier::QuantifierInstance::{Instantiation, Skolemization};
use crate::quantifiers::quantifier::{
    PendingInstantiations, instantiate_quantifiers, materialize_next,
};
use crate::solver_state::{AssignmentLemmas, SolverState, process_assignment};
use crate::stats::SolverStats;
use crate::utils::{DeterministicHashMap, DeterministicHashSet};
use crate::verified::clause_buf::ClauseBuf;
use crate::verified::cnf_cache::CNFCache;
use crate::verified::euf::dedup_proved;
use crate::verified::glue::Glue;
use crate::verified::sunstone_shell::Req;
#[cfg(feature = "cadical")]
use cadical_sys::CaDiCal;
use dashu::integer::IBig;
use std::cell::RefCell;
use std::path::PathBuf;
use std::rc::Rc;
use sunstone::ExternalClause;

#[derive(Clone, Copy)]
pub(crate) enum EagerQiMode {
    Disabled,
    Bounded { limit: usize, remaining: usize },
    FullRound { started: bool },
}

enum EagerQiAction {
    Bounded(usize),
    FullRound,
}

impl EagerQiMode {
    pub(crate) fn new(value: i32) -> Self {
        if value < 0 {
            Self::FullRound { started: false }
        } else if value == 0 {
            Self::Disabled
        } else {
            let limit = usize::try_from(value).expect("positive i32 must fit in usize");
            Self::Bounded {
                limit,
                remaining: limit,
            }
        }
    }

    fn next_action(&mut self) -> Option<EagerQiAction> {
        match self {
            Self::Disabled | Self::Bounded { remaining: 0, .. } => None,
            Self::Bounded { remaining, .. } => Some(EagerQiAction::Bounded(*remaining)),
            Self::FullRound { started: true } => None,
            Self::FullRound { started } => {
                *started = true;
                Some(EagerQiAction::FullRound)
            }
        }
    }

    fn consume(&mut self, count: usize) {
        if let Self::Bounded { remaining, .. } = self {
            *remaining -= count;
        }
    }

    fn reset(&mut self) {
        match self {
            Self::Disabled => {}
            Self::Bounded { limit, remaining } => *remaining = *limit,
            Self::FullRound { started } => *started = false,
        }
    }
}

/// Where the propagator registers newly observed variables, from inside a
/// callback while the solver itself is borrowed by the search loop.
pub enum ObservedSink {
    #[cfg(feature = "cadical")]
    Cadical(*mut CaDiCal),
    #[cfg(feature = "minisat")]
    Minisat(*mut sat_interface::minisat::MiniSat),
    /// Collected for a response-style solver (Sunstone), which takes them after each callback
    /// (`CustomExternalPropagator::take_observed_vars`).
    Pending(Vec<i32>),
}

/// Where the callback code puts the clauses it produces. The callback code reads the glue only
/// through [`ClauseSink::glue`].
pub(crate) trait ClauseSink {
    /// The solver's glue, for the clause producers (which use it in their specifications only).
    fn glue(&self) -> &Glue;
    /// Whether no external clause is waiting: none queued in the glue and none requested.
    fn is_empty(&self) -> bool;
    /// Queue (or request) the clauses of `req`. `cache` is the solver state's cache.
    fn push(&mut self, cache: &CNFCache, req: Req);
}

/// CaDiCaL and MiniSat: the glue itself, which queues each request right away, for the SAT
/// solver to pull.
impl ClauseSink for Glue {
    fn glue(&self) -> &Glue {
        self
    }

    fn is_empty(&self) -> bool {
        Glue::is_empty(self)
    }

    fn push(&mut self, cache: &CNFCache, req: Req) {
        match req {
            // Every clause of the buffer is proved (S12 for an instance).
            Req::Buffer(b) => {
                for j in 0..b.len() {
                    self.push_proved(cache, &b, j);
                }
            }
            Req::Skolem(batch) => self.push_skolem_batch(cache, &batch),
            Req::Unverified(c) => self.push_unverified(cache, c),
        }
    }
}

/// Sunstone: the requests of one callback, which the verified shell checks and pushes after
/// the callback returns, in order.
pub(crate) struct Deferred<'g> {
    glue: &'g Glue,
    reqs: Vec<Req>,
}

impl<'g> Deferred<'g> {
    fn new(glue: &'g Glue) -> Self {
        Deferred {
            glue,
            reqs: Vec::new(),
        }
    }
}

impl ClauseSink for Deferred<'_> {
    fn glue(&self) -> &Glue {
        self.glue
    }

    fn is_empty(&self) -> bool {
        self.glue.is_empty() && self.reqs.is_empty()
    }

    fn push(&mut self, _cache: &CNFCache, req: Req) {
        self.reqs.push(req);
    }
}

/// Everything the callback code needs besides the solver state.
pub struct PropagatorSetup {
    pub proof_tracer: Rc<RefCell<SMTProofTracer>>,
    pub observed_sink: ObservedSink,
    pub arithmetic: ArithSolver,
    pub stats: SolverStats,
    pub eager_qi: i32,
    pub max_arith_conflicts_per_round: usize,
    pub batch_cap: usize,
    pub arith: Option<ArithTranslator>,
    pub lia_config: SolverConfig,
    pub trail_file: Option<PathBuf>,
}

impl PropagatorSetup {
    /// Record buffered clause `j` (`side`: a side constraint, else a clause of the input CNF)
    /// with the proof tracer, before the SAT solver can simplify or delete it.
    pub(crate) fn record_buffered(&self, clause: &[i32], side: bool, j: usize) {
        record_buffered_clause(&self.proof_tracer, clause, side, j);
    }
}

/// Record buffered clause `j` with the proof tracer: an original clause of the input CNF, or a
/// side constraint (`side`), which goes in as a theory lemma so that it appears as such in the
/// proof.
pub(crate) fn record_buffered_clause(
    proof_tracer: &RefCell<SMTProofTracer>,
    clause: &[i32],
    side: bool,
    j: usize,
) {
    debug_println!(11, 2, "Adding clause #{}: {:?}", j + 1, clause);
    let mut proof_tracer = proof_tracer.borrow_mut();
    if side {
        proof_tracer.add_theory_clause(clause, Theory::Datatypes);
    } else {
        proof_tracer.add_original_clause(clause);
    }
    proof_tracer.register_clause_for_cadical_callback(clause);
}

/// Debug output at the start of the search on Sunstone.
pub(crate) fn report_sunstone_start(clauses: usize) {
    debug_println!(2, 0, "CDCL: Starting CDCL solver (Sunstone)");
    debug_println!(1, 1, "Adding {} clauses to solver", clauses);
}

/// The theory side of the CDCL(T) loop: the callback code. It reads the glue only through a
/// [`ClauseSink`] and the assignment through a slice (`(level + 1) * sign` per variable, `0` if
/// unassigned), so that the same code runs behind CaDiCaL (`CadicalPropagator`) and behind
/// Sunstone's verified shell (`verified::sunstone_shell`).
pub struct CustomExternalPropagator<'a> {
    pub decision_level: usize,
    pub solver_state: &'a mut SolverState,
    pub fixed_literals: DeterministicHashSet<i32>,
    pub proof_tracer: Rc<RefCell<SMTProofTracer>>,
    pub observed_sink: ObservedSink,
    pub arithmetic: ArithSolver, // whether we are doing arithmetic solving or not
    pub stats: SolverStats,
    pub pending: Option<PendingInstantiations>,
    pub(crate) eager_qi: EagerQiMode,
    /// Prevent nested QI while observing variables created by materialization.
    pub materializing_quantifiers: bool,
    /// Max number of arithmetic-model conflicts to collect per cb_check_found_model call.
    pub max_arith_conflicts_per_round: usize,
    pub last_observed_var: i32,
    /// Max instantiations to materialize per complete-model check. 0 = unbounded.
    pub batch_cap: usize,
    /// Incremental arithmetic translator+solver. None when using eager mode.
    pub arith: Option<ArithTranslator>,
    /// Configuration of the eager internal arithmetic solver (`ArithSolver::Internal`).
    pub lia_config: SolverConfig,
    /// Set when an arithmetic check gave up (e.g. branch-and-bound hit the deadline). A model
    /// accepted after that is not known to be a model, so a `sat` result must be reported as
    /// unknown.
    pub arith_incomplete: bool,
    // --trail-out logging (inert unless the writer is Some). Trails stream to
    // disk as they are refuted; the small |lit| -> atom map is held and flushed
    // at the end (only complete then, as new literals appear during the search).
    pub trail_writer: Option<std::io::BufWriter<std::fs::File>>,
    pub trail_atoms: std::collections::HashMap<i32, String>,
}

impl<'a> CustomExternalPropagator<'a> {
    pub fn new(solver_state: &'a mut SolverState, setup: PropagatorSetup) -> Self {
        CustomExternalPropagator {
            decision_level: 0,
            solver_state,
            fixed_literals: DeterministicHashSet::default(),
            proof_tracer: setup.proof_tracer,
            observed_sink: setup.observed_sink,
            arithmetic: setup.arithmetic,
            stats: setup.stats,
            pending: None,
            eager_qi: EagerQiMode::new(setup.eager_qi),
            materializing_quantifiers: false,
            max_arith_conflicts_per_round: setup.max_arith_conflicts_per_round,
            last_observed_var: 1,
            batch_cap: setup.batch_cap,
            arith: setup.arith,
            lia_config: setup.lia_config,
            arith_incomplete: false,
            trail_writer: setup
                .trail_file
                .as_ref()
                .and_then(|p| match std::fs::File::create(p) {
                    Ok(f) => Some(std::io::BufWriter::new(f)),
                    Err(e) => {
                        debug_println!(2, 0, "Failed to open trail log {}: {}", p.display(), e);
                        None
                    }
                }),
            trail_atoms: std::collections::HashMap::new(),
        }
    }

    fn check_partial_arithmetic_trail(&mut self, sink: &mut dyn ClauseSink) {
        let Some(arith) = self.arith.as_mut() else {
            return;
        };
        match arith.check_partial_trail(self.solver_state) {
            PartialOutcome::Result(PartialCheckResult::Unchanged) => {}
            PartialOutcome::Result(PartialCheckResult::Sat) => {
                self.stats.arith_checks += 1;
            }
            // A conflict of the verified incremental backend, proved valid.
            PartialOutcome::Proved(clause) => {
                self.stats.arith_checks += 1;
                debug_println!(
                    21,
                    0,
                    "PROPAGATOR: Partial arithmetic inconsistency detected: {:?}",
                    clause.get(0)
                );
                self.queue_proved_clause(sink, clause, Theory::QfLia);
                self.stats.conflicts += 1;
            }
            // Another backend's conflict (outside the verified configuration).
            PartialOutcome::Result(PartialCheckResult::Unsat(clause)) => {
                self.stats.arith_checks += 1;
                debug_println!(
                    21,
                    0,
                    "PROPAGATOR: Partial arithmetic inconsistency detected: {:?}",
                    clause
                );
                self.queue_unverified_clause(sink, clause, Theory::QfLia);
                self.stats.conflicts += 1;
            }
        }
    }

    /// Stream one refuted model as a `t <signed lits>` line. A write error is
    /// reported once then the writer is dropped; it must never abort the solve.
    fn write_trail_line(&mut self, model: &[i32]) {
        use std::io::Write;
        let Some(w) = self.trail_writer.as_mut() else {
            return;
        };
        let mut line = String::with_capacity(model.len() * 5 + 2);
        line.push('t');
        for lit in model {
            use std::fmt::Write as _;
            let _ = write!(line, " {lit}");
        }
        if let Err(e) = writeln!(w, "{line}") {
            debug_println!(2, 0, "Failed to stream trail line: {}", e);
            self.trail_writer = None; // stop trying after the first failure
        }
    }

    /// Append the `m <id> <atom>` map (sorted by id) and close the trail log.
    /// Called once after the solve, when the literal set is finally complete.
    pub fn finish_trail_log(&mut self) {
        use std::io::Write;
        let Some(mut w) = self.trail_writer.take() else {
            return;
        };
        let mut ids: Vec<&i32> = self.trail_atoms.keys().collect();
        ids.sort();
        let res = (|| -> std::io::Result<()> {
            for id in ids {
                writeln!(w, "m {} {}", id, self.trail_atoms[id])?;
            }
            w.flush()
        })();
        if let Err(e) = res {
            debug_println!(2, 0, "Failed to write trail atom map: {}", e);
        }
    }

    /// Register any new CNF variables created since the last sync.
    pub fn sync_new_vars(&mut self) {
        let next = self.solver_state.cnf_cache.next_var();
        if next <= self.last_observed_var {
            return;
        }
        let start = self.last_observed_var;
        self.last_observed_var = next;
        for var in start..next {
            if let Some(&uid) = self.solver_state.cnf_cache.reverse(var).as_ref() {
                // Only observe vars whose term has an egraph node: `process_assignment`
                // maps every observed assignment into the egraph. A term can sit in
                // the terms list without one, e.g. a ground quantifier body stored as
                // `Uninitialized` that an instantiation returns unchanged.
                if self.solver_state.egraph_id(uid).is_none() {
                    continue;
                }
                self.add_observed_variable(var);
                self.add_lit_to_proof_tracer(var);
            }
        }
    }

    pub fn add_lit_to_proof_tracer(&mut self, lit: i32) {
        let lit = lit.abs(); // only add the positive version
        if self.proof_tracer.borrow().is_lit_registered(lit) {
            debug_println!(
                19,
                0,
                "We have already added literal {lit} to the proof tracker"
            );
            return;
        }
        debug_println!(
            19,
            0,
            "Adding literal {lit} i.e. {} to proof tracker with uid {}",
            self.solver_state.get_term_from_lit(lit),
            self.solver_state.get_term_from_lit(lit).uid()
        );

        if let Some(id) = self.solver_state.cnf_cache.reverse(lit).as_ref() {
            if self.solver_state.get_term_safe(*id).is_none() {
                return;
            }
            let term = self.solver_state.get_term(*id);
            self.proof_tracer
                .borrow_mut()
                .register_term(lit, &term, true);
        } else if let Some(id) = self.solver_state.cnf_cache.reverse(-lit).as_ref() {
            if self.solver_state.get_term_safe(*id).is_none() {
                return;
            }
            let term = self.solver_state.get_term(*id);
            self.proof_tracer
                .borrow_mut()
                .register_term(-lit, &term, false);
        }
    }

    /// Add a literal as an observed variable to the solver
    fn add_observed_variable(&mut self, lit: i32) {
        let abs_lit = lit.abs();
        debug_println!(
            7,
            0,
            "Adding literal {} as observed variable to solver",
            abs_lit
        );
        match &mut self.observed_sink {
            #[cfg(feature = "cadical")]
            ObservedSink::Cadical(solver) => unsafe { (**solver).add_observed_var(abs_lit) },
            #[cfg(feature = "minisat")]
            ObservedSink::Minisat(solver) => unsafe { (**solver).add_observed_var(abs_lit) },
            ObservedSink::Pending(vars) => vars.push(abs_lit),
        }
    }

    /// Whether the unions made since `union_mark` (a Nelson-Oppen probe merge and
    /// the congruences it caused) joined two classes that the arithmetic model gives
    /// different values. Every class that took part in such a union is checked: its
    /// pre-probe root is either among the absorbed roots or is the surviving root.
    fn probe_breaks_arithmetic_model(
        &self,
        union_mark: usize,
        value_of_root: &DeterministicHashMap<u32, &IBig>,
    ) -> bool {
        let egraph = &self.solver_state.egraph;
        let mut class_value: DeterministicHashMap<u32, &IBig> = DeterministicHashMap::new();
        for absorbed in egraph.roots_absorbed_since(union_mark) {
            let root = egraph.find(absorbed);
            for member in [absorbed, root] {
                if let Some(&value) = value_of_root.get(&member) {
                    match class_value.get(&root) {
                        Some(&other) if other != value => return true,
                        Some(_) => {}
                        None => {
                            class_value.insert(root, value);
                        }
                    }
                }
            }
        }
        false
    }

    /// Emit `(x<y ∨ x>y ∨ x=y)` as a raw 3-literal clause (no Tseitin gate).
    /// No-op if this pair's trichotomy has already been emitted. The atoms are
    /// registered as dynamic terms — they may exist elsewhere in the egraph and
    /// we want congruence to find them. Proved valid (`trichotomy::trichotomy_clause`),
    /// so it is queued without an admit.
    fn emit_trichotomy_for_pair(&mut self, sink: &mut dyn ClauseSink, x: u64, y: u64) {
        if let Some(clause) = nelson_oppen_trichotomy(x, y, self.solver_state) {
            self.sync_new_vars();
            self.queue_proved_clause(sink, clause, Theory::QfLia);
        }
    }

    /// Queue an arithmetic conflict of a backend outside the verified configuration (the Z3
    /// backends, the from-scratch `Internal` backend), with its proof step. `Glue::push_unverified`
    /// requires `false`: this is never reached with the default `--arithmetic`, whose conflicts
    /// are proved (`queue_proved_clause`).
    fn queue_unverified_clause(
        &mut self,
        sink: &mut dyn ClauseSink,
        clause: Vec<i32>,
        theory: Theory,
    ) {
        let mut proof_tracer = self.proof_tracer.borrow_mut();
        proof_tracer.add_theory_clause(&clause, theory);
        proof_tracer.register_clause_for_cadical_callback(&clause);
        drop(proof_tracer);
        sink.push(&self.solver_state.cnf_cache, Req::Unverified(clause));
    }

    /// Queue the proved clause of a one-clause buffer (an e-graph conflict, a trichotomy, a
    /// datatype lemma), with its proof step (no admit: `Glue::push_proved`).
    fn queue_proved_clause(
        &mut self,
        sink: &mut dyn ClauseSink,
        clause: ClauseBuf,
        theory: Theory,
    ) {
        debug_assert_eq!(clause.len(), 1, "a one-clause buffer");
        self.queue_proved_buffer(sink, clause, theory);
    }

    /// Queue every proved clause of `clauses`, with their proof steps (no admit:
    /// `Glue::push_proved`).
    fn queue_proved_buffer(
        &mut self,
        sink: &mut dyn ClauseSink,
        clauses: ClauseBuf,
        theory: Theory,
    ) {
        let mut proof_tracer = self.proof_tracer.borrow_mut();
        for j in 0..clauses.len() {
            proof_tracer.add_theory_clause(clauses.get(j), theory);
            proof_tracer.register_clause_for_cadical_callback(clauses.get(j));
        }
        drop(proof_tracer);
        sink.push(&self.solver_state.cnf_cache, Req::Buffer(clauses));
    }

    pub fn sync_external_stats(&mut self) {
        self.stats.egraph_merges = self.solver_state.egraph.stats.merges;
        self.stats.bool_vars = (self.solver_state.cnf_cache.next_var() - 1) as u64;
        self.stats.deleted_clauses = self.proof_tracer.borrow().deleted_clauses;
        self.stats.dt_accessor_ax = self.solver_state.stat_dt_accessor_ax;
        self.stats.dt_constructor_ax = self.solver_state.stat_dt_constructor_ax;
        self.stats.dt_splits = self.solver_state.stat_dt_splits;
    }

    fn apply_instances(
        &mut self,
        sink: &mut dyn ClauseSink,
        instances: Vec<crate::quantifiers::quantifier::QuantifierInstance>,
    ) {
        // The proof steps of instance clauses were recorded by `materialize_next`.
        for inst in instances {
            match inst {
                Instantiation { clauses } => {
                    self.stats.instantiations += 1;
                    for j in 0..clauses.len() {
                        self.proof_tracer
                            .borrow_mut()
                            .register_clause_for_cadical_callback(clauses.get(j));
                    }
                    // Every clause of an instance buffer is proved (S12).
                    sink.push(&self.solver_state.cnf_cache, Req::Buffer(clauses));
                }
                Skolemization { batch } => {
                    self.proof_tracer
                        .borrow_mut()
                        .register_clause_for_cadical_callback(&batch.top());
                    for j in 0..batch.rest_len() {
                        self.proof_tracer
                            .borrow_mut()
                            .register_clause_for_cadical_callback(batch.rest_ref(j));
                    }
                    sink.push(&self.solver_state.cnf_cache, Req::Skolem(batch));
                }
            }
        }
        // Materializing an instance can enqueue arithmetic merges (via
        // `insert_predecessor`'s congruence closure). Drain them so the queue is
        // empty before control returns to the SAT solver, as `notify_new_decision_level`
        // requires.
        if let Some(arith) = self.arith.as_mut() {
            arith.drain_merges(self.solver_state);
        }
        self.sync_new_vars();
    }

    /// Materialize up to `cap` items from the current matching round.
    /// A zero cap is unbounded.
    fn materialize_pending(&mut self, sink: &mut dyn ClauseSink, cap: usize) -> usize {
        let Some(mut pending) = self.pending.take() else {
            return 0;
        };
        debug_assert!(!self.materializing_quantifiers);
        self.materializing_quantifiers = true;

        let mut count = 0;
        while (cap == 0 || count < cap)
            && let Some(instances) = materialize_next(
                &mut pending,
                self.solver_state,
                &self.proof_tracer,
                sink.glue(),
            )
        {
            self.apply_instances(sink, instances);
            count += 1;
        }

        self.materializing_quantifiers = false;
        if pending.is_empty() {
            for i in pending.skolemized_quantifier_idxs() {
                self.solver_state.quantifiers[*i].skolemized = true;
            }
        } else {
            self.pending = Some(pending);
        }

        count
    }

    /// Refresh trigger matches only after every item from the previous matching
    /// round has been materialized.
    fn start_quantifier_instantiation_round(
        &mut self,
        assignments: &[i32],
        allow_skolemization: bool,
    ) -> bool {
        debug_assert!(self.pending.is_none());
        let pending = instantiate_quantifiers(self.solver_state, assignments, allow_skolemization);
        if pending.is_empty() {
            return false;
        }

        self.sync_external_stats();
        self.stats.begin_round();
        self.stats.instantiation_rounds += 1;
        self.pending = Some(pending);
        true
    }

    fn reset_eager_qi_for_level(&mut self) {
        self.eager_qi.reset();
    }

    /// Add instances from the current partial assignment according to the
    /// configured per-level eager mode. Skolemization remains a complete-model
    /// operation.
    fn eagerly_instantiate_quantifiers(&mut self, sink: &mut dyn ClauseSink, assignments: &[i32]) {
        if self.materializing_quantifiers || !sink.is_empty() {
            return;
        }

        match self.eager_qi.next_action() {
            None => {}
            Some(EagerQiAction::FullRound) => {
                // Work from an earlier matching round must not be discarded or
                // mixed with the one fresh round for this level.
                self.materialize_pending(sink, 0);
                if self.start_quantifier_instantiation_round(assignments, false) {
                    self.materialize_pending(sink, 0);
                }
            }
            Some(EagerQiAction::Bounded(budget)) => {
                if self.pending.is_none()
                    && !self.start_quantifier_instantiation_round(assignments, false)
                {
                    return;
                }
                let materialized = self.materialize_pending(sink, budget);
                self.eager_qi.consume(materialized);
            }
        }
    }
}

/// The callbacks, with the clause sink and the assignment they read.
impl<'a> CustomExternalPropagator<'a> {
    /// `assignments` already records `lits`.
    pub(crate) fn notify_assignment(
        &mut self,
        sink: &mut dyn ClauseSink,
        assignments: &[i32],
        lits: &[i32],
    ) {
        debug_println!(
            22,
            0,
            "PROPAGATOR: Processing assignments (level {}): {:?}",
            self.decision_level,
            lits
        );
        debug_println!(16, 0, "{}", self.solver_state.egraph);
        for lit in lits {
            debug_println!(
                7,
                0,
                "Assigning the literal {:?} (level {}) which is {}",
                lit,
                self.decision_level,
                self.solver_state.get_term_from_lit(*lit)
            );

            if self.fixed_literals.contains(lit) {
                debug_println!(6, 0, "Skipping literal {lit} because it is fixed");
                continue;
            }

            self.add_lit_to_proof_tracer(*lit);

            let negated_model_or_datatype_constraints_opt =
                process_assignment(*lit, self.solver_state, self.decision_level, sink.glue());

            // Drain merges triggered by this assignment, then push the lit
            // itself if it's arithmetic.
            if let Some(arith) = self.arith.as_mut() {
                let new_merge_lits = arith.drain_merges(self.solver_state);
                arith.on_literal(*lit, self.solver_state);
                for new_lit in new_merge_lits {
                    self.add_observed_variable(new_lit);
                    self.add_lit_to_proof_tracer(new_lit);
                }
            }
            self.sync_new_vars();

            if let Some(AssignmentLemmas::Conflict(conflict)) =
                negated_model_or_datatype_constraints_opt
            {
                // An e-graph conflict: proved valid, repeated literals already dropped
                // (`euf::conflict_clause`).
                debug_println!(
                    16,
                    0,
                    "[in notify_assignment] We have the e-graph conflict: {:?}",
                    conflict.get(0)
                );
                debug_println!(11, 1, "This corresponds to ");
                for lit in conflict.get(0).iter() {
                    debug_println!(11, 1, "  {}", self.solver_state.get_term_from_lit(*lit));
                }
                self.sync_new_vars();
                self.queue_proved_clause(sink, conflict, Theory::QfUf);
            } else if let Some(AssignmentLemmas::Lemmas(lemmas)) =
                negated_model_or_datatype_constraints_opt
            {
                // Datatype lemmas: proved valid (`dt_lazy`), each queued without repeated
                // literals (`euf::dedup_proved`).
                for j in 0..lemmas.len() {
                    let constraint = lemmas.get(j);
                    // todo: deleting this ordering thing -> just for debugging
                    let mut constraint_ordered = constraint.clone();
                    constraint_ordered.sort();
                    debug_println!(
                        16,
                        0,
                        "[in notify_assignment] We have the following constraint: {:?}",
                        constraint_ordered
                    );
                    if is_important(12) {
                        for lit in constraint.clone() {
                            debug_println!(12, 4, "{}", self.solver_state.get_term_from_lit(lit));
                        }
                    }
                    let shrunk = dedup_proved(&self.solver_state.cnf_cache, &lemmas, j);
                    // todo: deleting this ordering thing -> just for debugging
                    let mut shrunk_constraint_ordered = shrunk.get(0).clone();
                    shrunk_constraint_ordered.sort();
                    debug_println!(
                        16,
                        1,
                        "After shrinking [ in notify_assignment]: {:?}",
                        shrunk_constraint_ordered
                    );
                    debug_println!(11, 1, "This corresponds to ");
                    for lit in shrunk.get(0).iter() {
                        debug_println!(11, 1, "  {}", self.solver_state.get_term_from_lit(*lit));
                    }
                    self.sync_new_vars();

                    debug_println!(
                        14 - 3,
                        0,
                        "In case 1 currently queued clauses: {:?}",
                        sink.glue()
                    );

                    self.queue_proved_clause(sink, shrunk, Theory::Datatypes);
                    debug_println!(
                        14 - 3,
                        0,
                        "We have the following queued clauses: {:?}",
                        sink.glue()
                    );
                }
            }
        }

        // Trigger matching, like incremental arithmetic above, can use a
        // partial assignment. Existing pending work is always consumed before
        // another matching round is created.
        self.eagerly_instantiate_quantifiers(sink, assignments);
        self.check_partial_arithmetic_trail(sink);
    }

    pub(crate) fn notify_new_decision_level(&mut self) {
        self.stats.decisions += 1;
        debug_println!(
            11,
            0,
            "PROPAGATOR: New decision level {} -> {}",
            self.decision_level,
            self.decision_level + 1
        );
        self.decision_level += 1;
        self.reset_eager_qi_for_level();
        // Record solver hash at new level
        while self.decision_level >= self.solver_state.hash_at_level.len() {
            self.solver_state
                .hash_at_level
                .resize(self.solver_state.hash_at_level.len() * 2, 0);
        }
        self.solver_state.hash_at_level[self.decision_level] = self.solver_state.current_hash;

        self.solver_state.egraph.notify_new_decision_level();

        if let Some(arith) = self.arith.as_mut() {
            arith.notify_new_decision_level();
        }
    }

    /// The assignment has already been reset to `level`.
    pub(crate) fn notify_backtrack(&mut self, level: usize) {
        self.stats.backtracks += 1;
        debug_println!(
            23,
            0,
            "PROPAGATOR: Backtracking from level {} to level {}",
            self.decision_level,
            level
        );

        // Bump solver hash on backtrack and invalidate higher levels
        self.solver_state.current_hash += 1;
        for i in level + 1..self.decision_level + 1 {
            if i < self.solver_state.hash_at_level.len() {
                self.solver_state.hash_at_level[i] = self.solver_state.current_hash;
            }
        }

        self.decision_level = level;
        self.reset_eager_qi_for_level();

        // `backtrack_to` clears the arithmetic queue at entry then re-fires
        // any congruence merges from `union_to_eclass` replay, so the queue
        // on return holds exactly the merges that survive at `level`.
        self.solver_state.egraph.backtrack_to(level);

        if let Some(arith) = self.arith.as_mut() {
            arith.notify_backtrack(level);
            let new_merge_lits = arith.drain_merges(self.solver_state);
            for new_lit in new_merge_lits {
                self.add_observed_variable(new_lit);
                self.add_lit_to_proof_tracer(new_lit);
            }
        }
        self.sync_new_vars();

        debug_println!(16, 0, "Ending backtracking at level {}", level);
        debug_println!(11, 0, "{}", self.solver_state.egraph);
    }

    pub(crate) fn cb_check_found_model(
        &mut self,
        sink: &mut dyn ClauseSink,
        assignments: &[i32],
        model: &[i32],
    ) -> bool {
        // --trail-out: every model seen here in a non-SAT run is refuted;
        // note any new literals in the atom map and stream the trail line.
        if self.trail_writer.is_some() {
            for &l in model {
                let id = l.unsigned_abs() as i32;
                if !self.trail_atoms.contains_key(&id) {
                    let atom = format!("{}", self.solver_state.get_term_from_lit(id));
                    self.trail_atoms.insert(id, atom);
                }
            }
            self.write_trail_line(model);
        }

        debug_println!(
            24,
            0,
            "PROPAGATOR: Checking model: {:?} [{:?}]",
            model,
            model
                .iter()
                .map(|x| self.solver_state.get_term_from_lit(*x))
                .collect::<Vec<_>>(),
        );

        if !sink.is_empty() {
            debug_println!(
                24,
                0,
                "Trying to check model when the clause queue is not empty"
            );
            self.stats.conflicts += 1;
            return false;
        }

        // If we have pending instantiations from a previous round, materialize one
        // immediately without redoing arithmetic or datatype checks.
        if self.pending.is_some() && self.materialize_pending(sink, 1) > 0 {
            self.stats.conflicts += 1;
            return false;
        }

        for term in model {
            let (u64_val, polarity) = self.solver_state.get_u64_from_lit_with_polarity(*term);
            debug_println!(
                24,
                4,
                "{} [lit: {}] [u64: {} with polarity {}]",
                self.solver_state.get_term_from_lit(*term),
                term,
                u64_val,
                polarity
            );
        }
        debug_println!(24, 0, "{}", self.solver_state.egraph);

        // Check arithmetic consistency
        debug_println!(21, 0, "Starting arithmetic check",);
        self.stats.arith_checks += 1;

        // The incremental backend already saw every atom via notify_assignment
        // — just flush any post-hoc merges and call check(). Otherwise use the
        // eager entry point.
        let arith_result = if self.arith.is_some() {
            let mut arith = self.arith.take().unwrap();
            let new_lits = arith.drain_merges(self.solver_state);
            for new_lit in new_lits {
                self.add_observed_variable(new_lit);
                self.add_lit_to_proof_tracer(new_lit);
            }
            let result = arith.check(self.solver_state);
            self.arith = Some(arith);
            result
        } else {
            CheckOutcome::Result(check_integer_constraints_satisfiable(
                &self.arithmetic,
                model,
                self.solver_state,
                &self.lia_config,
            ))
        };
        self.sync_new_vars();
        let arith_result = match arith_result {
            // A conflict of the verified incremental backend, proved valid.
            CheckOutcome::Proved(clause) => {
                debug_println!(
                    21,
                    0,
                    "PROPAGATOR: Arithmetic inconsistency detected: {:?}",
                    clause.get(0)
                );
                self.queue_proved_clause(sink, clause, Theory::QfLia);
                self.stats.conflicts += 1;
                return false;
            }
            CheckOutcome::Result(result) => result,
        };

        match arith_result {
            ArithResult::Unsat(arithmetic_literals, arith_stats) => {
                self.stats.arith.accumulate(&arith_stats);
                {
                    // Another backend's conflict (outside the verified configuration).
                    debug_println!(
                        21,
                        0,
                        "PROPAGATOR: Arithmetic inconsistency detected: {:?}",
                        arithmetic_literals
                    );
                    self.queue_unverified_clause(sink, arithmetic_literals, Theory::QfLia);
                    self.stats.conflicts += 1;
                    return false;
                }
            }
            ArithResult::Sat(literals, arith_stats) => {
                self.stats.arith.accumulate(&arith_stats);
                debug_assert!(
                    self.max_arith_conflicts_per_round > 0,
                    "max_arith_conflicts_per_round must be > 0"
                );
                // Nelson-Oppen probe: try to merge every pair of terms Z3
                // gave the same model value. Each merge gets its own probe
                // level so a conflict can be undone without losing earlier
                // successful merges. Collect all conflicts, then backtrack
                // the whole probe stack.
                let base_level = self.decision_level;
                let mut probe_level = base_level;
                let mut conflicts: Vec<Conflict> = Vec::new();
                // Probed pairs, keyed by canonical (egraph_root, egraph_root).
                let mut probe_pair_uids: DeterministicHashMap<(u32, u32), (u64, u64)> =
                    DeterministicHashMap::default();
                // Model value of each class root the arithmetic model reports.
                let value_of_root: DeterministicHashMap<u32, &IBig> = literals
                    .iter()
                    .flat_map(|(value, set)| set.iter().map(move |uid| (*uid, value)))
                    .map(|(uid, value)| (self.solver_state.to_egraph_id(uid), value))
                    .collect();
                // Probed pairs whose merge, without an E-graph conflict, still implied
                // (by congruence) an equality the arithmetic model violates.
                let mut arith_violations: Vec<(u64, u64)> = Vec::new();

                'outer: for set in literals.values() {
                    let mut t = set.iter();
                    let first = t.next().unwrap();
                    for term in t {
                        let (x, y) = if first < term {
                            (*first, *term)
                        } else {
                            (*term, *first)
                        };
                        let x_root = self.solver_state.to_egraph_id(x);
                        let y_root = self.solver_state.to_egraph_id(y);
                        if self.solver_state.egraph.find(x_root)
                            == self.solver_state.egraph.find(y_root)
                        {
                            continue;
                        }
                        let (lo_root, hi_root) = if x_root < y_root {
                            (x_root, y_root)
                        } else {
                            (y_root, x_root)
                        };
                        probe_pair_uids.insert((lo_root, hi_root), (x, y));
                        // Bump the egraph's decision level so this speculative
                        // merge can be undone individually if it conflicts.
                        self.solver_state.egraph.notify_new_decision_level();
                        probe_level += 1;
                        let union_mark = self.solver_state.egraph.union_mark();
                        let result = self.solver_state.egraph.assert_equal(x_root, y_root);
                        // Probe merges are speculative — discard queue entries
                        // so they don't leak into the incremental arithmetic backend.
                        let _ = self.solver_state.egraph.drain_arithmetic_equalities();
                        if let Some(c) = result.conflict {
                            self.solver_state.egraph.backtrack_to(probe_level - 1);
                            probe_level -= 1;
                            conflicts.push(c);
                        } else if self.probe_breaks_arithmetic_model(union_mark, &value_of_root) {
                            // The merge is consistent in the E-graph, but by congruence
                            // it equates classes the model keeps apart (x = 0+x forces
                            // g(x) = g(0+x) while the model has g(x) > g(0+x)), so the
                            // model is not a model of the combination. Undo the merge
                            // and split on the pair below, as for a conflict.
                            self.solver_state.egraph.backtrack_to(probe_level - 1);
                            probe_level -= 1;
                            arith_violations.push((x, y));
                        }
                        if conflicts.len() + arith_violations.len()
                            >= self.max_arith_conflicts_per_round
                        {
                            break 'outer;
                        }
                    }
                }

                for &(x_uid, y_uid) in &arith_violations {
                    // A pair whose trichotomy is already in the clause set is never
                    // probed: the SAT solver has decided `x = y` (so x and y share a
                    // class) or `x < y` / `x > y` (so their values differ).
                    debug_assert!(
                        !self
                            .solver_state
                            .nelson_oppen_ineq_literals
                            .contains(&(x_uid, y_uid)),
                        "re-probed a pair whose trichotomy was already emitted"
                    );
                    self.emit_trichotomy_for_pair(sink, x_uid, y_uid);
                }

                for conflict in &conflicts {
                    // Walk the proof path backward, pick the last probe-merged
                    // pair whose trichotomy hasn't been emitted yet. Emit at
                    // most one trichotomy per conflict; other probed pairs
                    // fall back on `make_eq` allocating a bare eq lit.
                    let fresh_probe_pair =
                        conflict.equalities().iter().rev().find_map(|&(a, b)| {
                            let (lo_root, hi_root) = if a < b { (a, b) } else { (b, a) };
                            let (x_uid, y_uid) = *probe_pair_uids.get(&(lo_root, hi_root))?;
                            if self
                                .solver_state
                                .nelson_oppen_ineq_literals
                                .contains(&(x_uid, y_uid))
                            {
                                None
                            } else {
                                Some((x_uid, y_uid))
                            }
                        });
                    if let Some((x_uid, y_uid)) = fresh_probe_pair {
                        self.emit_trichotomy_for_pair(sink, x_uid, y_uid);
                    }

                    // Proved valid (`euf::conflict_clause`): the probe merge is an
                    // `Equality` edge, so if the explanation uses it, its equation is
                    // among the negated hypotheses of the clause.
                    let clause = self.solver_state.conflict_clause(conflict);
                    self.queue_proved_clause(sink, clause, Theory::Background);
                }
                self.sync_new_vars();

                // Undo remaining probe merges. `backtrack_to` may repopulate
                // the queue via `union_to_eclass` re-firing (e.g. from the
                // trichotomy terms just registered); drain those re-fired
                // congruence merges.
                self.solver_state.egraph.backtrack_to(base_level);
                if let Some(arith) = self.arith.as_mut() {
                    let new_merge_lits = arith.drain_merges(self.solver_state);
                    for new_lit in new_merge_lits {
                        self.add_observed_variable(new_lit);
                        self.add_lit_to_proof_tracer(new_lit);
                    }
                } else {
                    self.solver_state.egraph.drain_arithmetic_equalities();
                }
                self.sync_new_vars();
            }
            ArithResult::None => {}
            ArithResult::Unknown => self.arith_incomplete = true,
        }

        if !sink.is_empty() {
            self.stats.conflicts += 1;
            return false;
        }

        // Occurs check for recursive datatypes (well-foundedness). The conflict is proved
        // valid (`dt_occurs::occurs_clause`), so it is queued without an admit.
        if self.solver_state.datatype_info.has_recursive_datatype() {
            if let Some(conflict_clause) = crate::datatypes::occurs_check::datatype_occurs_check(
                self.solver_state,
                sink.glue(),
            ) {
                self.sync_new_vars();
                self.queue_proved_clause(sink, conflict_clause, Theory::Datatypes);
                self.stats.conflicts += 1;
                return false;
            }

            // Lazy case split: add tester clauses for uninitialized datatype terms (proved
            // valid, `dt_lazy::deferred_split`)
            let new_clauses = crate::datatypes::occurs_check::generate_deferred_tester_clauses(
                self.solver_state,
                sink.glue(),
            );
            if new_clauses.len() > 0 {
                self.queue_proved_buffer(sink, new_clauses, Theory::Datatypes);
                self.sync_new_vars();
                self.stats.conflicts += 1;
                return false;
            }
        }

        debug_println!(11, 0, "Starting quantifier instantiations");
        if !self.start_quantifier_instantiation_round(assignments, true) {
            debug_println!(10, 0, "{}", self.solver_state.egraph);
            assert!(sink.is_empty());
            return true;
        }

        // Materialize up to `batch_cap` pending instances in this single check.
        // batch_cap == 0 means unbounded (materialize all).
        let materialized = self.materialize_pending(sink, self.batch_cap);
        assert!(
            materialized > 0,
            "a new quantifier instantiation round materialized nothing"
        );

        debug_println!(4, 0, "Returning false in cb_check_found_model");
        self.stats.conflicts += 1;
        false
    }

    pub(crate) fn cb_decide(&mut self, assignments: &[i32]) -> i32 {
        debug_println!(7, 0, "PROPAGATOR: Decision callback invoked");

        // For recursive datatypes, prefer base-case constructors to avoid infinite expansion
        if self.solver_state.datatype_info.has_recursive_datatype() {
            for &lit in &self.solver_state.base_case_tester_lits {
                let idx = lit.unsigned_abs() as usize;
                if assignments.get(idx).copied().unwrap_or(0) == 0 {
                    return lit;
                }
            }
        }

        0
    }

    /// The variables (positive) asked to be observed since the last call, in order, for a
    /// response-style solver (Sunstone).
    pub(crate) fn take_observed_vars(&mut self) -> Vec<i32> {
        match &mut self.observed_sink {
            ObservedSink::Pending(vars) => std::mem::take(vars),
            #[allow(unreachable_patterns)]
            _ => Vec::new(),
        }
    }

    // ---------------------------------------------------------------------------------------------
    // The hooks of Sunstone's verified shell (`verified::sunstone_shell`). Each returns the
    // requests of the callback and the variables to observe.
    // ---------------------------------------------------------------------------------------------

    pub(crate) fn sunstone_assignment(
        &mut self,
        glue: &Glue,
        assignments: &[i32],
        lits: &[i32],
    ) -> (Vec<Req>, Vec<i32>) {
        let mut sink = Deferred::new(glue);
        self.notify_assignment(&mut sink, assignments, lits);
        (sink.reqs, self.take_observed_vars())
    }

    pub(crate) fn sunstone_new_level(&mut self, glue: &Glue) -> (Vec<Req>, Vec<i32>) {
        let sink = Deferred::new(glue);
        self.notify_new_decision_level();
        (sink.reqs, self.take_observed_vars())
    }

    pub(crate) fn sunstone_backtrack(&mut self, glue: &Glue, level: usize) -> (Vec<Req>, Vec<i32>) {
        let sink = Deferred::new(glue);
        self.notify_backtrack(level);
        (sink.reqs, self.take_observed_vars())
    }

    pub(crate) fn sunstone_check_model(
        &mut self,
        glue: &Glue,
        assignments: &[i32],
        model: &[i32],
    ) -> (bool, Vec<Req>, Vec<i32>) {
        let mut sink = Deferred::new(glue);
        let accept = self.cb_check_found_model(&mut sink, assignments, model);
        let reqs = sink.reqs;
        // An accepted model carries no response: the variables to observe wait for the next
        // callback, as they do on CaDiCaL.
        let vars = if accept && reqs.is_empty() {
            Vec::new()
        } else {
            self.take_observed_vars()
        };
        (accept, reqs, vars)
    }

    pub(crate) fn sunstone_decide(&mut self, assignments: &[i32]) -> (i32, Vec<i32>) {
        let lit = self.cb_decide(assignments);
        (lit, self.take_observed_vars())
    }

    /// The decision the shell passed on (debug output).
    pub(crate) fn sunstone_decided(&self, lit: Option<i32>) {
        match lit {
            Some(lit) => debug_println!(7, 0, "SUNSTONE: propagator decision {}", lit),
            None => debug_println!(7, 0, "SUNSTONE: no propagator decision"),
        }
    }

    /// The clauses the shell delivers, as CaDiCaL pulls them: each is counted, and each literal
    /// is registered with the proof tracer.
    pub(crate) fn sunstone_delivered(&mut self, clauses: &[ExternalClause]) {
        for c in clauses {
            self.count_external_clause(c.lits.len());
            debug_println!(
                4,
                0,
                "SUNSTONE: delivering the external clause {:?}",
                c.lits
            );
            for &lit in &c.lits {
                self.add_lit_to_proof_tracer(lit);
            }
        }
    }

    /// The variables to observe at the start, registered with the proof tracer.
    pub(crate) fn sunstone_initial_vars(&mut self) -> Vec<i32> {
        self.sync_new_vars();
        debug_println!(2, 1, "All clauses added, starting solver");
        self.take_observed_vars()
    }

    /// Count an external clause of `len` literals (unit and empty clauses are not counted).
    fn count_external_clause(&mut self, len: usize) {
        match len {
            0 | 1 => {}
            2 => self.stats.binary_clauses += 1,
            _ => self.stats.clauses += 1,
        }
    }
}

/// The propagator behind CaDiCaL and MiniSat: the callback code, the glue it queues clauses in
/// right away, and the assignment it reads. The SAT solver pulls the queued clauses one literal
/// at a time.
#[cfg(any(feature = "cadical", feature = "minisat"))]
pub struct CadicalPropagator<'a> {
    pub callbacks: CustomExternalPropagator<'a>,
    /// External clauses waiting for the SAT solver, with the ghost state of the soundness proof
    /// (verified, `src/verified/glue.rs`). Every external clause is queued through it.
    pub glue: Glue,
    /// Maps abs(literal) -> (decision level assigned + 1) * sgn(literal), `0` if unassigned.
    assignments: Vec<i32>,
}

#[cfg(any(feature = "cadical", feature = "minisat"))]
impl<'a> CadicalPropagator<'a> {
    pub fn new(callbacks: CustomExternalPropagator<'a>, glue: Glue) -> Self {
        CadicalPropagator {
            callbacks,
            glue,
            assignments: vec![0, 0],
        }
    }
}

/// The IPASIR-UP callbacks, shared by the CaDiCaL and MiniSat trait impls.
#[cfg(any(feature = "cadical", feature = "minisat"))]
impl<'a> CadicalPropagator<'a> {
    pub(crate) fn notify_assignment(&mut self, lits: &[i32]) {
        // Add each literal to the assignment, with its level (negatively if its negation is
        // learnt).
        let level = (self.callbacks.decision_level + 1) as i32;
        for lit in lits {
            while self.assignments.len() <= lit.unsigned_abs() as usize {
                self.assignments.resize(2 * self.assignments.len(), 0);
            }
            let lit_sign = if *lit > 0 { 1 } else { -1 };
            self.assignments[lit.unsigned_abs() as usize] = level * lit_sign;
        }
        self.callbacks
            .notify_assignment(&mut self.glue, &self.assignments, lits);
    }

    pub(crate) fn notify_new_decision_level(&mut self) {
        self.callbacks.notify_new_decision_level();
    }

    pub(crate) fn notify_backtrack(&mut self, level: usize) {
        // Reset solver-level assignments
        for i in 1..self.assignments.len() {
            if self.assignments[i].abs() > (level + 1) as i32 {
                self.assignments[i] = 0;
            }
        }
        self.callbacks.notify_backtrack(level);
    }

    pub(crate) fn cb_check_found_model(&mut self, model: &[i32]) -> bool {
        self.callbacks
            .cb_check_found_model(&mut self.glue, &self.assignments, model)
    }

    pub(crate) fn cb_decide(&mut self) -> i32 {
        self.callbacks.cb_decide(&self.assignments)
    }

    pub(crate) fn cb_propagate(&mut self) -> i32 {
        debug_println!(7, 0, "PROPAGATOR: Propagation callback invoked");
        // For now, no propagation
        // This could deduce new assignments
        0
    }

    pub(crate) fn cb_add_reason_clause_lit(&mut self, _propagated_lit: i32) -> i32 {
        debug_println!(
            7,
            0,
            "PROPAGATOR: Adding reason clause for literal {}",
            _propagated_lit
        );
        // For now, no reason clauses
        // This could explain propagations
        0
    }

    pub(crate) fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool {
        debug_println!(
            7,
            0,
            "PROPAGATOR: Checking for external clauses (forgettable: {})",
            is_forgettable
        );
        // For now, no external clauses
        if self.glue.is_empty() {
            false
        } else {
            // this is basically saying that the clause is not forgettable; cvc5 also does false
            *is_forgettable = false;
            self.callbacks.count_external_clause(self.glue.next_len());
            debug_println!(
                4,
                0,
                "In cb_has_external_clause: the next clause is {:?}",
                self.glue.pending().last()
            );
            true
        }
    }

    pub(crate) fn cb_add_external_clause_lit(&mut self) -> i32 {
        debug_println!(4, 0, "Queued external clauses: {:?}", self.glue);
        // Verified: the literals returned, split at `0`, are the queued clauses (reversed).
        let literal = self.glue.next_lit();
        if literal != 0 {
            self.callbacks.add_lit_to_proof_tracer(literal);
        }
        if let Some(term) = self.callbacks.solver_state.get_term_from_lit_safe(literal) {
            debug_println!(
                11,
                0,
                "PROPAGATOR: Adding external clause literal (might be negated) {} which is term {}",
                literal,
                term
            );
        } else {
            debug_println!(11, 0, "END OF CLAUSE");
            assert!(literal == 0);
        }
        debug_println!(4, 0, "{}", self.callbacks.solver_state.egraph);
        literal
    }
}

#[cfg(feature = "cadical")]
impl<'a> cadical_sys::ExternalPropagator for CadicalPropagator<'a> {
    fn notify_assignment(&mut self, lits: &[i32]) {
        CadicalPropagator::notify_assignment(self, lits)
    }

    fn notify_new_decision_level(&mut self) {
        CadicalPropagator::notify_new_decision_level(self)
    }

    fn notify_backtrack(&mut self, level: usize) {
        CadicalPropagator::notify_backtrack(self, level)
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> bool {
        CadicalPropagator::cb_check_found_model(self, model)
    }

    fn cb_decide(&mut self) -> i32 {
        CadicalPropagator::cb_decide(self)
    }

    fn cb_propagate(&mut self) -> i32 {
        CadicalPropagator::cb_propagate(self)
    }

    fn cb_add_reason_clause_lit(&mut self, propagated_lit: i32) -> i32 {
        CadicalPropagator::cb_add_reason_clause_lit(self, propagated_lit)
    }

    fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool {
        CadicalPropagator::cb_has_external_clause(self, is_forgettable)
    }

    fn cb_add_external_clause_lit(&mut self) -> i32 {
        CadicalPropagator::cb_add_external_clause_lit(self)
    }
}

/// The MiniSat feature uses the IPASIR-UP trait defined in `sat_interface`
#[cfg(feature = "minisat")]
impl<'a> sat_interface::ExternalPropagator for CadicalPropagator<'a> {
    fn is_lazy(&mut self) -> bool {
        false
    }

    fn are_reasons_forgettable(&mut self) -> bool {
        false
    }

    fn notify_assignment(&mut self, lits: &[i32]) {
        CadicalPropagator::notify_assignment(self, lits)
    }

    fn notify_new_decision_level(&mut self) {
        CadicalPropagator::notify_new_decision_level(self)
    }

    fn notify_backtrack(&mut self, level: usize) {
        CadicalPropagator::notify_backtrack(self, level)
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> bool {
        CadicalPropagator::cb_check_found_model(self, model)
    }

    fn cb_decide(&mut self) -> i32 {
        CadicalPropagator::cb_decide(self)
    }

    fn cb_propagate(&mut self) -> i32 {
        CadicalPropagator::cb_propagate(self)
    }

    fn cb_add_reason_clause_lit(&mut self, propagated_lit: i32) -> i32 {
        CadicalPropagator::cb_add_reason_clause_lit(self, propagated_lit)
    }

    fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool {
        CadicalPropagator::cb_has_external_clause(self, is_forgettable)
    }

    fn cb_add_external_clause_lit(&mut self) -> i32 {
        CadicalPropagator::cb_add_external_clause_lit(self)
    }
}
