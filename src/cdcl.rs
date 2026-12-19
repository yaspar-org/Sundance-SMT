// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Main CDCL decision loop
#[cfg(feature = "z3-solver")]
use crate::arithmetic::incremental_solver::IncrementalArithSolver;
use crate::arithmetic::incremental_solver::translation::ArithTranslator;
use crate::arithmetic::lia::config::SolverConfig;
use crate::arithmetic::lp::ArithSolver;
#[cfg(any(feature = "cadical", feature = "minisat"))]
use crate::cadical_propagator::{
    CadicalPropagator, CustomExternalPropagator, record_buffered_clause,
};
use crate::cadical_propagator::{ObservedSink, PropagatorSetup};
use crate::config::SatBackend;
use crate::debug_println;
use crate::egraphs::EgraphTrait;
use crate::proof::SMTProofTracer;
use crate::solver_state::SolverState;
use crate::stats::SolverStats;
use crate::sunstone_tracer::{ProofHandle, SunstoneTracer};
#[cfg(feature = "cadical")]
use crate::verified::cadical_spec;
#[cfg(any(feature = "cadical", feature = "minisat"))]
use crate::verified::cnf_cache::CNFCache;
use crate::verified::glue::Glue;
use crate::verified::sunstone_driver::{Verdict, solve_sunstone};
#[cfg(feature = "cadical")]
use cadical_sys::CaDiCal;
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::Write;
use std::path::PathBuf;
use std::rc::Rc;
use std::time::Instant;
use yaspar_ir::ast::{FunctionMeta, Sig, SortDef, Str};

/// The answer of the search.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolveStatus {
    Sat,
    Unsat,
    Unknown,
}

struct DeadlineTerminator {
    deadline: Instant,
}

impl DeadlineTerminator {
    fn expired(&self) -> bool {
        Instant::now() >= self.deadline
    }
}

#[cfg(feature = "cadical")]
impl cadical_sys::Terminator for DeadlineTerminator {
    fn terminated(&mut self) -> bool {
        self.expired()
    }
}

#[cfg(feature = "minisat")]
impl sat_interface::Terminator for DeadlineTerminator {
    fn terminated(&mut self) -> bool {
        self.expired()
    }
}

impl sunstone::Terminator for DeadlineTerminator {
    fn terminated(&mut self) -> bool {
        self.expired()
    }
}

/// The propositional search engine selected by `--sat-backend`
enum Backend {
    #[cfg(feature = "cadical")]
    Cadical(Box<CaDiCal>),
    #[cfg(feature = "minisat")]
    Minisat(Box<sat_interface::minisat::MiniSat>),
    /// The Sunstone solver owns its propagator, so it is built after the propagator, just before
    /// the verified driver `solve_sunstone` runs.
    Sunstone,
}

/// Main CDCL decision loop
///
/// `glue` is the verified glue built by `main` (`Glue::new`) over the input assertions (after
/// let-elimination and `define-fun` inlining). It holds the input CNF and the side constraints.
/// With the Sunstone backend (the default), an `Unsat` result is produced only by the verified
/// driver `solve_sunstone`, whose `Verdict::Unsat` means that the assertions are unsatisfiable
/// (`VERIFICATION_PLAN.md`). With the CaDiCaL backend (the `cadical` feature), it is produced
/// only by the verified exit `Glue::unsat_cadical`, which has the same postcondition.
///
/// todo: reduce the number of arguments
#[allow(clippy::too_many_arguments)]
pub fn cdcl_decision_procedure(
    solver_state: &mut SolverState,
    glue: Glue,
    proof_file: Option<PathBuf>,
    partial_proof_file: Option<PathBuf>,
    trail_file: Option<PathBuf>,
    sorts: HashMap<Str, SortDef>,
    symbol_table: HashMap<Str, Vec<(Sig, FunctionMeta)>>,
    arithmetic: ArithSolver,
    timeout: u64,
    sat_backend: SatBackend,
    #[cfg(feature = "cadical")] elevate: i32,
    max_arith_conflicts_per_round: usize,
    batch_cap: usize,
    eager_qi: i32,
) -> (SolveStatus, SolverStats) {
    // Create proof tracker for real-time proof tracking wrapped in Rc<RefCell<>>
    // todo: for right now always have hid_quantifiers to be true, need to change this
    let proof_tracer = Rc::new(RefCell::new(SMTProofTracer::new(sorts, symbol_table)));

    // A requested proof is trimmed to the clauses the refutation uses, which needs the SAT
    // solver's clause ids and antecedents
    if proof_file.is_some() {
        proof_tracer.borrow_mut().track_core();
    }

    let mut solver = match sat_backend {
        #[cfg(feature = "cadical")]
        SatBackend::Cadical => {
            // Boxed so the propagator's pointer stays valid when `solver` moves.
            let mut cadical = Box::new(cadical_spec::new());
            assert!(
                cadical.set("elevate".to_string(), elevate),
                "CaDiCaL option 'elevate' is unavailable; Sundance requires CaDiCaL >= 3.0.1 for lazy quantifier instantiation"
            );
            // Connect the proof tracer (must be done in CONFIGURING state)
            cadical.connect_proof_tracer1(&mut *proof_tracer.borrow_mut(), true); // true for antecedents
            Backend::Cadical(cadical)
        }
        SatBackend::Minisat => {
            assert!(
                proof_file.is_none() && partial_proof_file.is_none(),
                "MiniSat currently has no proof tracer; --proof/--partial-proof require --sat-backend sunstone or cadical"
            );
            #[cfg(feature = "minisat")]
            {
                let mut minisat = Box::new(sat_interface::minisat::MiniSat::new());
                assert!(
                    minisat.set("phase", 1),
                    "MiniSat option 'phase' is unavailable"
                );
                Backend::Minisat(minisat)
            }
            #[cfg(not(feature = "minisat"))]
            {
                panic!("--sat-backend minisat requires building with `--features minisat`")
            }
        }
        // The proof tracer is connected in `solve_sunstone`, once the solver exists.
        SatBackend::Sunstone => {
            // The shell checks each clause buffer's literal descriptions.
            solver_state.cnf_cache.set_describing(true);
            Backend::Sunstone
        }
    };

    let deadline = (timeout > 0).then(|| Instant::now() + std::time::Duration::from_secs(timeout));
    let mut terminator = deadline.map(|deadline| DeadlineTerminator { deadline });
    #[cfg(any(feature = "cadical", feature = "minisat"))]
    if let Some(t) = terminator.as_mut() {
        match &mut solver {
            #[cfg(feature = "cadical")]
            Backend::Cadical(cadical) => cadical.connect_terminator(t),
            #[cfg(feature = "minisat")]
            Backend::Minisat(minisat) => minisat.connect_terminator(t),
            // Connected below, once the solver exists.
            Backend::Sunstone => {}
        }
    }
    let observed_sink = match &mut solver {
        #[cfg(feature = "cadical")]
        Backend::Cadical(cadical) => ObservedSink::Cadical(&mut **cadical as *mut CaDiCal),
        #[cfg(feature = "minisat")]
        Backend::Minisat(minisat) => {
            ObservedSink::Minisat(&mut **minisat as *mut sat_interface::minisat::MiniSat)
        }
        Backend::Sunstone => ObservedSink::Pending(Vec::new()),
    };

    // The internal solvers' branch-and-bound runs inside a SAT solver callback, where the
    // terminator is not polled, so it checks the deadline itself.
    let lia_config = SolverConfig {
        deadline,
        ..SolverConfig::default()
    };
    // The default backend, the incremental LIRA one, is driven by the translator directly
    // (its conflicts are proved); another one goes behind the trait.
    let incremental = match arithmetic {
        ArithSolver::InternalIncremental => true,
        #[cfg(feature = "z3-solver")]
        ArithSolver::Z3Incremental => true,
        _ => false,
    };
    solver_state.egraph.incremental_arithmetic(incremental);
    let arith_translator = match arithmetic {
        ArithSolver::InternalIncremental => {
            Some(ArithTranslator::with_lira(lia_config.clone(), solver_state))
        }
        #[cfg(feature = "z3-solver")]
        ArithSolver::Z3Incremental => {
            let backend: Box<dyn IncrementalArithSolver> =
                Box::new(crate::arithmetic::incremental_solver::z3::Z3IncrementalState::new());
            Some(ArithTranslator::with_backend(backend, solver_state))
        }
        _ => None,
    };

    let mut stats = SolverStats::new();
    // The side constraints are counted as clauses, as the external clauses are
    for j in 0..glue.buffered_len(true) {
        match glue.buffered(true, j).len() {
            0 | 1 => {}
            2 => stats.binary_clauses += 1,
            _ => stats.clauses += 1,
        }
    }
    // On Sunstone, the arithmetic conflicts of a backend outside the verified configuration are
    // delivered, outside the verified claim; with the verified one, there are none.
    let allow_unverified = !matches!(arithmetic, ArithSolver::InternalIncremental);
    let setup = PropagatorSetup {
        proof_tracer: Rc::clone(&proof_tracer),
        observed_sink,
        arithmetic,
        stats,
        eager_qi,
        max_arith_conflicts_per_round,
        batch_cap,
        arith: arith_translator,
        lia_config,
        trail_file: trail_file.clone(),
    };

    let (result, mut propagator) = match solver {
        Backend::Sunstone => {
            // Built here because the `connect_*` methods take a `dyn` of a Sunstone trait, which
            // Verus rejects in this crate. Declared before the solver, which borrows them.
            let mut tracer = SunstoneTracer::new(ProofHandle::new(Rc::clone(&proof_tracer)));
            let mut sunstone_solver = sunstone::Solver::new(&[]);
            // Before any clause: Sunstone accepts a tracer only while its proof is empty.
            sunstone_solver.connect_proof_tracer(&mut tracer);
            if let Some(t) = terminator.as_mut() {
                sunstone_solver.connect_terminator(t);
            }
            let (verdict, propagator) =
                solve_sunstone(sunstone_solver, glue, solver_state, setup, allow_unverified);
            let status = match verdict {
                Verdict::Sat => SolveStatus::Sat,
                Verdict::Unsat | Verdict::UnsatUnverified => SolveStatus::Unsat,
                Verdict::Unknown => SolveStatus::Unknown,
            };
            let propagator =
                propagator.expect("the Sunstone shell gave up (a decision level overflowed i32)");
            (status, propagator)
        }
        #[cfg(any(feature = "cadical", feature = "minisat"))]
        mut solver => solve_pull(&mut solver, glue, solver_state, setup, &proof_tracer),
    };

    // An accepted model is not known to be a model of the input if an arithmetic check gave up
    // on it, or if the arithmetic solver is inexact (an opaque term).
    let result = if result == SolveStatus::Sat
        && (propagator.arith_incomplete || propagator.arith.as_ref().is_some_and(|a| !a.is_exact()))
    {
        SolveStatus::Unknown
    } else {
        result
    };

    // Write the proof after all borrows are released. `--proof` writes it on unsat only, trimmed
    // to the refutation; `--partial-proof` writes everything recorded, for any result.
    if let Some(p) = proof_file
        && result == SolveStatus::Unsat
    {
        if let Err(e) = write_proof_file(&p, |w| proof_tracer.borrow().write_edrat(w, true)) {
            debug_println!(
                2,
                0,
                "Failed to write eDRAT proof to {}: {}",
                p.display(),
                e
            );
        } else {
            debug_println!(2, 0, "eDRAT proof written to: {}", p.display());
        }
    }

    if let Some(p) = partial_proof_file {
        write_partial_proof(&p, result, &proof_tracer.borrow());
    }

    // Trails were streamed during the solve; append the now-complete atom map.
    if trail_file.is_some() {
        propagator.finish_trail_log();
        debug_println!(2, 0, "trail log written");
    }

    // Harvest stats from solver_state, egraph, and proof tracer
    propagator.sync_external_stats();
    propagator.stats.finish();
    (result, propagator.stats)
}

/// Creates `path` and streams the proof into it through `write`.
fn write_proof_file(
    path: &std::path::Path,
    write: impl FnOnce(&mut std::io::BufWriter<std::fs::File>) -> std::io::Result<()>,
) -> std::io::Result<()> {
    let mut out = std::io::BufWriter::new(std::fs::File::create(path)?);
    write(&mut out)?;
    out.flush()
}

/// Dump the eDRAT proof forest for any result: complete on unsat, else a prefix
/// with no final empty clause. A leading `;` comment records which case it is.
/// Header status: unsat -> unsat, sat -> unknown, unknown -> timeout/interrupt.
fn write_partial_proof(path: &std::path::Path, result: SolveStatus, proof_tracer: &SMTProofTracer) {
    let complete = result == SolveStatus::Unsat;
    let status = match result {
        SolveStatus::Unsat => "unsat",
        SolveStatus::Sat => "unknown",
        SolveStatus::Unknown => "timeout/interrupt",
    };
    let header = if complete {
        "; COMPLETE eDRAT proof (result: unsat): a checkable refutation.\n".to_string()
    } else {
        format!(
            "; PARTIAL eDRAT proof (result: {status}): every step derived so far,\n\
             ; but NO final empty clause -- a prefix, not a checkable refutation.\n"
        )
    };
    if let Err(e) = write_proof_file(path, |w| {
        w.write_all(header.as_bytes())?;
        proof_tracer.write_edrat(w, false)
    }) {
        debug_println!(
            2,
            0,
            "Failed to write partial proof to {}: {}",
            path.display(),
            e
        );
    } else {
        debug_println!(
            2,
            0,
            "{} proof forest written to: {}",
            if complete { "Complete" } else { "Partial" },
            path.display()
        );
    }
}

/// Records buffered clause `j` (`side`: side constraint `j`, else input clause `j`) before the
/// SAT solver can synchronously simplify or delete it, then adds it.
#[cfg(any(feature = "cadical", feature = "minisat"))]
fn add_clause_to_proof_and_solver(
    solver: &mut Backend,
    glue: &mut Glue,
    cache: &CNFCache,
    proof_tracer: &RefCell<SMTProofTracer>,
    side: bool,
    j: usize,
) {
    record_buffered_clause(proof_tracer, glue.buffered(side, j), side, j);

    match solver {
        // TODO `clause1()`, `clause2()`, etc. might be more efficient
        #[cfg(feature = "cadical")]
        Backend::Cadical(cadical) => glue.add_buffered_cadical(cadical, cache, side, j),
        #[cfg(feature = "minisat")]
        Backend::Minisat(minisat) => {
            let _ = cache;
            minisat.add_clause(glue.buffered(side, j))
        }
        Backend::Sunstone => unreachable!("solve_sunstone adds the clauses itself"),
    }
}

/// The pull-style backends (CaDiCaL and MiniSat): connect the propagator that owns the glue, give
/// the solver the buffered clauses, and solve. On CaDiCaL, `Unsat` comes only from the verified
/// exit `Glue::unsat_cadical`.
#[cfg(any(feature = "cadical", feature = "minisat"))]
fn solve_pull<'a>(
    solver: &mut Backend,
    glue: Glue,
    solver_state: &'a mut SolverState,
    setup: PropagatorSetup,
    proof_tracer: &Rc<RefCell<SMTProofTracer>>,
) -> (SolveStatus, CustomExternalPropagator<'a>) {
    let mut propagator =
        CadicalPropagator::new(CustomExternalPropagator::new(solver_state, setup), glue);
    match solver {
        #[cfg(feature = "cadical")]
        Backend::Cadical(cadical) => cadical.connect_external_propagator(&mut propagator),
        #[cfg(feature = "minisat")]
        Backend::Minisat(minisat) => minisat.connect_external_propagator(&mut propagator),
        Backend::Sunstone => unreachable!("solve_sunstone drives Sunstone"),
    }
    // note: not using a fixed listener anymore
    // solver.connect_fixed_listener(&mut propagator);

    debug_println!(2, 0, "CDCL: Starting CDCL solver");
    debug_println!(
        1,
        1,
        "Adding {} clauses to solver",
        propagator.glue.buffered_len(false)
    );

    // Add all clauses to the solver: the input CNF, then the side constraints (added as theory
    // lemmas so that they appear as such in the proof)
    for side in [false, true] {
        for j in 0..propagator.glue.buffered_len(side) {
            add_clause_to_proof_and_solver(
                solver,
                &mut propagator.glue,
                &propagator.callbacks.solver_state.cnf_cache,
                proof_tracer,
                side,
                j,
            );
        }
    }

    // Observe all known CNF variables at startup
    propagator.callbacks.sync_new_vars();

    debug_println!(2, 1, "All clauses added, starting solver");

    let result = match solver {
        #[cfg(feature = "cadical")]
        Backend::Cadical(cadical) => {
            use cadical_sys::Status;
            let status = cadical_spec::solve(cadical);
            // The verified `unsat` exit: `unsat` is answered only if `Glue::unsat_cadical`
            // proves it.
            let result = if propagator.glue.unsat_cadical(cadical) {
                SolveStatus::Unsat
            } else {
                match status {
                    Status::SATISFIABLE => SolveStatus::Sat,
                    Status::UNKNOWN => SolveStatus::Unknown,
                    Status::UNSATISFIABLE => {
                        unreachable!("CaDiCaL's status() disagrees with solve()")
                    }
                }
            };
            // Disconnect the proof tracer before dropping the propagator
            cadical.disconnect_proof_tracer1();
            result
        }
        #[cfg(feature = "minisat")]
        Backend::Minisat(minisat) => {
            use sat_interface::minisat::Status as MiniSatStatus;
            let result = match minisat.solve() {
                MiniSatStatus::Satisfiable => SolveStatus::Sat,
                MiniSatStatus::Unsatisfiable => SolveStatus::Unsat,
                MiniSatStatus::Unknown => SolveStatus::Unknown,
            };
            minisat.disconnect_external_propagator();
            minisat.disconnect_terminator();
            result
        }
        Backend::Sunstone => unreachable!("solve_sunstone drives Sunstone"),
    };
    (result, propagator.callbacks)
}
