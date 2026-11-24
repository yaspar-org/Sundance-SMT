// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Top-level Verus specification of the Sundance SMT solver.
//! See `VERIFICATION_PLAN.md` at the repository root.
#![allow(non_snake_case)]
// Plain `cargo build` erases all spec and proof code, so the imports look unused.
#![cfg_attr(not(verus_only), allow(unused_imports))]

pub mod clauses;
pub mod denote;
pub mod farkas;
pub mod instance;
pub mod lin;
pub mod occurs;
pub mod qdelta;
pub mod rat;
pub mod rel;
pub mod sanity;
pub mod semantics;
pub mod skolem;
pub mod soundness;
pub mod subst;
pub mod syntax;
pub mod tableau;
pub mod top;
pub mod tseitin;
pub mod typing;
