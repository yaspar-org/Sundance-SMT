// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Egraph-internal datastructures (use u32 egraph IDs, no yaspar dependency).

use std::fmt;

/// Keeps track of disequalities used between multiple terms
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct DisequalTerm {
    pub(super) term: u32,
    pub(super) level: usize,
    pub(super) diseq_lit: i32,
    pub(super) hash: u32,
    pub(super) original_disequality: (u32, u32),
}

impl fmt::Display for DisequalTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "DisequalTerm(term: {}, level: {}, hash: {}, original_disequality: {:?})",
            self.term, self.level, self.hash, self.original_disequality
        )
    }
}

/// Identifies the "operator" of a canonical term form for the purposes of
/// congruence-closure lookup.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum CanonicalOp {
    App(String),
    Eq,
    Ite,
}
