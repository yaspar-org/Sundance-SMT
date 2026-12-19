// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use clap::Parser;
use std::fs;
use sundance_smt::cdcl::{SolveStatus, cdcl_decision_procedure};
use sundance_smt::cnf::CNFConversion;
use sundance_smt::config::Args;
use sundance_smt::solver_state::SolverState;
use sundance_smt::theory_check::{
    NonlinearityCheck, reject_incremental_commands, reject_outside_verified_fragment,
    reject_recursive_definitions, reject_reserved_names, reject_unsupported_theories,
};
use sundance_smt::verified::glue::Glue;
use sundance_smt::{debug_println, log};
use yaspar_ir::ast::alg::{self};
use yaspar_ir::ast::{Context, LetElim, ObjectAllocatorExt, Repr, Term, Typecheck};
use yaspar_ir::ast::{GlobalSubst, TermAllocator};
use yaspar_ir::untyped::UntypedAst;

fn main() -> Result<(), String> {
    let args = Args::parse();

    // `--verified-fragment` runs only the configuration the soundness proof covers: any search
    // option other than its default is an error, before the input is read.
    args.reject_outside_verified_configuration()?;

    // --proof and --partial-proof both write an eDRAT dump; using them together
    // is ambiguous (and with the same path the second write silently truncates
    // the first, replacing a checkable refutation with a header-prefixed
    // prefix, or vice versa). Reject the combination outright.
    assert!(
        !(args.proof.is_some() && args.partial_proof.is_some()),
        "--proof and --partial-proof are mutually exclusive: both write an eDRAT \
         dump, and pointing them at the same file would overwrite one with the \
         other. Pass only one (--proof for a checkable refutation on unsat, \
         --partial-proof for a dump on any result)."
    );

    // Parse debug flag and level
    if args.debug > 0 {
        log::set_debug_level(args.debug);
        debug_println!(
            2,
            0,
            "Debug mode enabled (level {})",
            log::get_debug_level()
        );
    }
    // else the default is set in `crate::log`

    // Enable debug output for proof tracking if proof file is specified
    if args.proof.is_some() {
        debug_println!(2, 0, "Proof tracking enabled - will generate eDRAT proof");
    }

    // Read the SMT file
    let input = fs::read_to_string(&args.smt_file)
        .map_err(|e| format!("Error reading file {}: {}", args.smt_file.display(), e))?;

    let commands = UntypedAst
        .parse_script_str(&input)
        .map_err(|e| format!("Error parsing SMT file: {e}"))?;

    let mut context = Context::new();

    let typed_commands = commands
        .type_check(&mut context)
        .map_err(|e| format!("Error checking typed commands: {e}"))?;

    // In a logic without the Ints theory, `Int` and its operators' names are free to declare,
    // but Sundance would still read them as integer arithmetic.
    reject_reserved_names(&typed_commands)?;

    // The answer is about every `assert` of the script at once, which is its meaning only if
    // the script is one non-incremental query (no `push`, `pop`, `reset`, `check-sat-assuming`,
    // or `assert` after `check-sat`).
    reject_incremental_commands(&typed_commands)?;

    // `define-fun-rec` bodies cannot be inlined like `define-fun`'s, and the solver has no other
    // way to use them: their functions would be uninterpreted.
    reject_recursive_definitions(&typed_commands)?;

    if args.verified_fragment {
        reject_outside_verified_fragment(&typed_commands)?;
    }

    let mut assertions: Vec<Term> = typed_commands
        .iter()
        .filter_map(|c| {
            if let alg::Command::Assert(t) = c.repr() {
                Some(t.clone())
            } else {
                None
            }
        })
        .collect::<Vec<_>>();

    // Bail out before the assertions reach the egraph when operators from theories we do not
    // implement would silently become uninterpreted functions and could yield `sat` on an `unsat`
    // problem.
    reject_unsupported_theories(&assertions, &mut context)?;

    // `SolverState::new` adds true and false to the egraph
    let false_term: Term = context.get_false();
    let not_false_term = context.not(false_term.clone());

    let true_term: Term = context.get_true();

    // these are necessary because you want to include true and not false in var_map
    assertions.push(true_term.clone());
    assertions.push(not_false_term);

    let mut solver_state = SolverState::new(
        context,
        args.lazy_dt,
        args.ddsmt,
        args.eager_skolem,
        args.infer_triggers,
    );

    // Non-linear multiplication is the other input the solver cannot handle, and the arithmetic
    // frontend reports it by panicking from inside a SAT-solver callback. Inside a CaDiCaL
    // callback, cxx turns the panic into `abort()`; on Sunstone it unwinds and the process exits
    // with status 101. Catching it here instead keeps it a clean error. The check has to see the
    // let-eliminated, globally substituted term, so it runs inside the loop below rather than
    // alongside `reject_unsupported_theories`.
    let mut nonlinearity = NonlinearityCheck::default();
    // Inline the let bindings, then the global definitions. `gsubst_all` runs once over the whole
    // batch so the defined symbols are collected once rather than per assertion.
    let let_free: Vec<Term> = assertions
        .iter()
        .map(|a| a.let_elim(&mut solver_state.context))
        .collect();
    let expanded_terms = let_free.gsubst_all(&mut solver_state.context);
    // Inlining brings in `define-fun` bodies, which neither the `let` elimination nor the theory
    // check above has seen: eliminate their `let`s (on a let-free term this returns the term
    // itself) and check them, so that what reaches the solver is in the supported fragment.
    let expanded_terms: Vec<Term> = expanded_terms
        .iter()
        .map(|t| t.let_elim(&mut solver_state.context))
        .collect();
    reject_unsupported_theories(&expanded_terms, &mut solver_state.context)?;
    // The verified entry point: it fixes the assertions the soundness theorem is about,
    // and holds the input CNF, the side constraints and the ghost state of the proof.
    let mut glue = Glue::new(
        &solver_state.context,
        &solver_state.cnf_cache,
        expanded_terms.clone(),
    );
    for (i, (assert, expanded_term)) in assertions
        .iter()
        .zip(expanded_terms.iter().cloned())
        .enumerate()
    {
        debug_println!(22, 0, "We have the assertion {} [{}]", assert, assert.uid());
        debug_println!(10, 0, "Expanded form: {}", expanded_term);

        nonlinearity.check(&expanded_term)?;

        let skolemized_term = expanded_term;

        let nnf_term = skolemized_term.nnf(&mut solver_state);
        debug_println!(12, 0, "NNF form: {}", nnf_term,);

        solver_state.insert_predecessor(&nnf_term, None, None, false);

        debug_println!(4, 0, "We have the nnf term {}", nnf_term);

        // Convert to CNF (Conjunctive Normal Form) using the verified Tseitin transformation
        // (bidirectional, because if we have (and true b), we want (and true b) <-> true \land b,
        // not just the forwards direction). The glue keeps the clauses.
        let first = glue.buffered_len(false);
        glue.encode_input(&mut solver_state.context, &mut solver_state.cnf_cache, i);

        debug_println!(
            4,
            0,
            "CNF formula: {:?}",
            &glue.buffered_all(false)[first..]
        );
    }

    // save the sorts and symbol table for the proof file
    let sorts = solver_state
        .context
        .expose_sorts()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let symbol_table = solver_state
        .context
        .expose_symbol_table()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();

    debug_println!(
        6,
        0,
        "before BOOL: We have the var_map {:?}",
        solver_state.cnf_cache.var_map()
    );

    // The side constraints (`ite`/`abs` axioms, Tseitin definitions of Boolean subterms,
    // datatype axioms) of each assertion's NNF, computed by the verified traversal into the
    // glue. This is a separate loop so that the side constraints come after all input clauses.
    // `args.lazy_dt` is always true (S11).
    for i in 0..glue.num_inputs() {
        glue.side_constraints(&mut solver_state, i, args.ddsmt, args.lazy_dt);
    }

    let prop_skeleton = glue.buffered_all(false);
    debug_println!(22, 0, "We have the prop_skeleton {:?}", prop_skeleton);

    debug_println!(
        24,
        0,
        "We have the prop_skeleton in terms: {:?}",
        prop_skeleton
            .iter()
            .map(|x| x
                .iter()
                .map(|y| solver_state.get_term_from_lit(*y))
                .collect::<Vec<_>>())
            .collect::<Vec<_>>()
    );

    let quantifiers = !solver_state.quantifiers.is_empty();

    let (return_value, stats) = cdcl_decision_procedure(
        &mut solver_state,
        glue,
        args.proof,
        args.partial_proof,
        args.trail_out,
        sorts,
        symbol_table,
        args.arithmetic,
        args.timeout,
        args.sat_backend,
        #[cfg(feature = "cadical")]
        args.elevate,
        args.max_arith_conflicts_per_round,
        args.batch_cap,
        args.eager_qi,
    );

    match return_value {
        SolveStatus::Sat => {
            if quantifiers {
                println!("unknown")
            } else {
                println!("sat")
            }
        }
        SolveStatus::Unsat => println!("unsat"),
        SolveStatus::Unknown => println!("unknown"),
    }

    if args.stats {
        eprintln!("{stats}");
    }

    Ok(())
}
