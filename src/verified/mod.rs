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

// The semantic view is spec-only (erased by `cargo build`), so it is compiled only under Verus.
#[cfg(verus_only)]
pub mod view;
// The CaDiCaL trust layer (P1.4). `cdcl.rs` creates the solver and solves through it; clauses
// and the UNSAT certificate go through `glue` (P1.8).
#[allow(dead_code)]
pub mod cadical_spec;
// The verified CNF cache: SAT literal <-> term, with the ghost literal map (P1.6).
pub mod cnf_cache;
// The verified glue to CaDiCaL: the clause choke points, the global ghost invariant and the
// `unsat` exit (P1.6-P1.8).
pub mod glue;
// The verified external-clause queue (P1.4), used by the propagator.
pub mod clause_queue;
// Specs for the collections verified code uses (P1.5), and verified smoke tests for them.
#[cfg(verus_only)]
mod collections_check;
#[allow(dead_code)]
pub mod collections_spec;
// The trust layer is not used by the solver yet (it is wired in from P1.6 on).
#[allow(dead_code)]
pub mod yaspar_spec;

// Verus requires `vstd::prelude` to be imported by the crate it verifies.
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// Link check: the solver crate can state and use the top-level theorem from
/// `sundance-spec`. This becomes the `unsat` exit of `cdcl_decision_procedure`
/// in P1.8.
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
