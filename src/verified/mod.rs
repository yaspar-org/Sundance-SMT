// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Code verified in place with Verus (see `VERIFICATION_PLAN.md`).
//!
//! `cargo verus verify` checks everything inside `verus! {}` blocks in this crate.
//! Code outside them is ignored by Verus and is trusted. Plain `cargo build`
//! erases all ghost code, so this module has no run-time cost.
//!
//! The top-level specification lives in the `sundance-spec` crate
//! (`verification/spec`).

// Verified code is written in the subset of Rust that Verus supports and reasons about well
// (explicit loops and matches, `x = x + 1`, `&Vec`), which these lints would rewrite.
#![allow(
    clippy::assign_op_pattern,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::len_without_is_empty,
    clippy::len_zero,
    clippy::manual_map,
    clippy::manual_unwrap_or_default,
    clippy::match_like_matches_macro,
    clippy::new_without_default,
    clippy::ptr_arg,
    clippy::question_mark,
    clippy::single_match,
    clippy::vec_init_then_push
)]

// The semantic view is spec-only (erased by `cargo build`), so it is compiled only under Verus.
#[cfg(verus_only)]
pub mod view;
// The CaDiCaL trust layer (the `cadical` feature). `cdcl.rs` creates the solver and solves
// through it; clauses and the UNSAT certificate go through `glue`.
#[cfg(feature = "cadical")]
#[allow(dead_code)]
pub mod cadical_spec;
// The signature anchor: the Skolem constants as exec data, determining a ghost signature.
pub mod sig_anchor;
// The verified CNF cache: SAT literal <-> term, with the ghost literal map.
pub mod cnf_cache;
// The verified negation normal form, the Tseitin encoding, and the buffer of
// proved clauses they write to.
pub mod clause_buf;
#[allow(non_snake_case)]
pub mod nnf;
#[allow(non_snake_case)]
pub mod tseitin;
// The verified input side constraints, and the `SolverState` trust layer they use.
#[allow(non_snake_case)]
pub mod side;
// The verified eager datatype axioms (tester splits, testers and selectors of constructor
// applications), part of the side constraints.
#[allow(non_snake_case)]
pub mod dt_axioms;
// The verified lazy datatype lemmas of the search (tester exclusion, the constructor-selector
// axiom, the deferred tester splits).
#[allow(non_snake_case)]
pub mod dt_lazy;
// The verified occurs-check conflict: a cycle in the constructor graph has no model.
#[allow(dead_code, non_snake_case)]
pub mod dt_occurs;
#[allow(dead_code)]
pub mod solver_state_spec;
// Verified quantifier instantiation: substitution, and the instance clauses.
#[allow(non_snake_case)]
pub mod instance;
pub mod skolem;
// The verified term table (term uid -> term, uid <-> e-graph id).
// `unused_braces`: Verus's `global size_of` expands to a braced constant in plain builds.
#[allow(dead_code, unused_braces)]
pub mod term_table;
// The verified proof forest of the e-graph, its explanations and conflicts.
#[allow(dead_code)]
pub mod conflict;
#[allow(dead_code)]
pub(crate) mod euf;
pub(crate) mod explain;
#[allow(dead_code)]
pub(crate) mod proof_forest;
// The verified translation from terms to the arithmetic solver's linear constraints.
#[allow(dead_code, non_snake_case)]
pub mod translation;
// The verified `make_eq` and literal -> term lookup.
pub mod term_lits;
// The verified glue to CaDiCaL: the clause choke points, the global ghost invariant and the
// `unsat` exit.
pub mod glue;
// The verified external-clause queue, used by the propagator.
pub mod clause_queue;
// The verified propagator shell of the Sunstone backend, and the driver that runs Sunstone with
// it and gives its verified `unsat`.
// The ghost arguments are erased by `cargo build`, and `verus!` expands field patterns.
#[allow(dead_code, non_shorthand_field_patterns)]
pub(crate) mod sunstone_driver;
#[allow(dead_code, unused_variables, non_shorthand_field_patterns)]
pub(crate) mod sunstone_shell;
// Specs for the collections verified code uses, and verified smoke tests for them.
#[cfg(verus_only)]
mod collections_check;
#[allow(dead_code)]
pub mod collections_spec;
// The dashu trust layer (big integers and rationals), and the verified `Q_δ` numbers of the
// simplex.
#[allow(dead_code)]
pub mod dashu_spec;
#[allow(dead_code)]
pub mod qdelta;
// The verified normalization and tightening of the simplex front end's linear relations.
#[allow(dead_code)]
pub mod linear_rel;
// The verified sparse matrix of the simplex tableau.
#[allow(dead_code)]
pub mod sparse;
// The verified basis of the simplex: the tableau rows are identities implied by the definitions.
#[allow(dead_code)]
pub mod basis;
// The meaning of branch-and-bound conflicts, and the soundness of combining them.
#[cfg(verus_only)]
pub mod branch;
// The valuation of the simplex's variables that satisfies its definitions.
#[cfg(verus_only)]
pub mod valuation;
// The internal variables of the incremental backend, and their values in an interpretation.
#[allow(dead_code, non_snake_case)]
pub mod lira_vars;
// The affine forms of the incremental backend's `VarId`s, and the relation of each pushed
// constraint, which holds whenever the constraint does.
#[allow(dead_code, non_snake_case)]
pub mod lira_forms;
// The trust layer of the incremental backend's simplex solver.
#[allow(dead_code)]
pub mod lira_solver_spec;
// The incremental arithmetic backend: every conflict it reports is one whose claims are those of
// its forms.
#[allow(dead_code)]
pub mod lira_state;
// The Nelson–Oppen trichotomy clause.
pub mod trichotomy;
// The yaspar-ir trust layer.
#[allow(dead_code)]
pub mod yaspar_spec;

// Verus requires `vstd::prelude` to be imported by the crate it verifies.
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// Link check: the solver crate can state and use the top-level theorem from
/// `sundance-spec` (the `unsat` exits themselves are `solve_sunstone` and `Glue::unsat_cadical`).
proof fn spec_link_check(
    sig0: sundance_spec::syntax::Sig,
    F: Seq<sundance_spec::syntax::Term>,
    g: sundance_spec::top::SolverGhost,
)
    requires
        sundance_spec::top::solver_inv(sig0, F, g),
        sundance_spec::clauses::prop_unsat(g.db),
    ensures
        sundance_spec::top::unsat_sound(sig0, F, sundance_spec::top::SolveResult::Unsat),
{
    sundance_spec::top::theorem_top_level_unsat(sig0, F, g);
}

} // verus!
