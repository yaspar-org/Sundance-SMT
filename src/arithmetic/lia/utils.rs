// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Utility functions
use dashu::Integer;

/// Compute the least common multiple of two positive integers (verified:
/// `src/verified/linear_rel.rs`).
pub fn lcm(x: &Integer, y: &Integer) -> Integer {
    crate::verified::linear_rel::lcm(x, y)
}
