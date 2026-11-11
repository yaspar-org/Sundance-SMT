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
