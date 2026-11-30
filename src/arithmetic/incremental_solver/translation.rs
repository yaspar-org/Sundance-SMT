// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Translation layer between the egraph/solver-state world and the abstract
//! `IncrementalArithSolver` trait. Owns the bidirectional mapping between
//! egraph ids and solver VarIds.
//!
//! The translator is verified: it lives in [`crate::verified::translation`].

pub use crate::verified::translation::{ArithTranslator, CheckOutcome, PartialOutcome};
