// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Scratch prototype: can a Verus type invariant carry a propagator's invariant through
//! Sunstone's `solve()`?
//!
//! Sunstone owns its propagator during `solve()` and calls it only through the
//! `ExternalPropagator` trait, which has no invariant. [`proto::Shell`] is a propagator with a
//! `#[verifier::type_invariant]`. Every trait method swaps the whole shell out for a
//! placeholder, works on the owned parts, and writes a new shell back, so no field of a
//! type-invariant value is ever borrowed mutably across a call that may unwind.
//! [`proto::solve_with_shell`] drives the real `sunstone::Solver` and reads the invariant back
//! from the shell that `disconnect_external_propagator` returns.
//!
//! The glue is a toy ([`proto::ToyGlue`]) around Sundance's real, verified `ClauseQueue`. Its
//! clause semantics (`toy_valid`) is a stand-in for `valid_clause`: monotone in the literal map
//! and the signature, and local to the clause's variables. The theory ([`theory`]) is
//! unverified, gets the glue and the mirror by shared reference only, and returns push
//! requests.

#![allow(dead_code, unused_imports, clippy::all)]

pub mod proto;
pub mod real;
pub mod real_theory;
pub mod theory;
