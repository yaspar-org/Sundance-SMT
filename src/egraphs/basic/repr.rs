// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Internal term representation for the Sundance egraph.
//! These types are specific to our egraph implementation, not part of the generic trait.

use yaspar_ir::ast::Local;

/// Egraph-internal term ID. Uses u32 so the type checker catches accidental
/// mixing with solver-level u64 UIDs.
pub type EgraphId = u32;

/// Operator type for congruence closure.
/// Two terms are congruent iff they have the same Op and pairwise-equal children.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Op {
    /// Uninterpreted function application
    App(String),
    /// Equality (=)
    Eq,
    /// If-then-else
    Ite,
    /// Negation
    Not,
    /// Conjunction
    And,
    /// Disjunction
    Or,
    /// Implication
    Implies,
    /// Distinct
    Distinct,
    /// Pattern variable (only used in e-matching, never registered)
    Local(Local),
    /// Global constant (variable name)
    Constant(String),
}

impl Op {
    /// Convert to the string key used in function_maps.
    pub fn to_function_map_key(&self) -> String {
        match self {
            Op::App(s) => s.clone(),
            Op::Eq => "=".to_string(),
            Op::Ite => "ite".to_string(),
            Op::Not => "not".to_string(),
            Op::And => "and".to_string(),
            Op::Or => "or".to_string(),
            Op::Implies => "=>".to_string(),
            Op::Distinct => "distinct".to_string(),
            Op::Local(_) => String::new(),
            Op::Constant(s) => s.clone(),
        }
    }
}

/// Children of a term, stored inline for common arities to avoid heap allocation.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Children {
    Arity0,
    Arity1([EgraphId; 1]),
    Arity2([EgraphId; 2]),
    Arity3([EgraphId; 3]),
    Arity4([EgraphId; 4]),
    Arity5([EgraphId; 5]),
    Arity6([EgraphId; 6]),
    ArityN(Vec<EgraphId>),
}

impl Children {
    pub fn from_slice(children: &[EgraphId]) -> Self {
        match children.len() {
            0 => Children::Arity0,
            1 => Children::Arity1([children[0]]),
            2 => Children::Arity2([children[0], children[1]]),
            3 => Children::Arity3([children[0], children[1], children[2]]),
            4 => Children::Arity4([children[0], children[1], children[2], children[3]]),
            5 => Children::Arity5([
                children[0],
                children[1],
                children[2],
                children[3],
                children[4],
            ]),
            6 => Children::Arity6([
                children[0],
                children[1],
                children[2],
                children[3],
                children[4],
                children[5],
            ]),
            _ => Children::ArityN(children.to_vec()),
        }
    }

    /// The children with `f` applied to each.
    pub fn map(&self, f: impl Fn(EgraphId) -> EgraphId) -> Self {
        match self {
            Children::Arity0 => Children::Arity0,
            Children::Arity1(a) => Children::Arity1(a.map(&f)),
            Children::Arity2(a) => Children::Arity2(a.map(&f)),
            Children::Arity3(a) => Children::Arity3(a.map(&f)),
            Children::Arity4(a) => Children::Arity4(a.map(&f)),
            Children::Arity5(a) => Children::Arity5(a.map(&f)),
            Children::Arity6(a) => Children::Arity6(a.map(&f)),
            Children::ArityN(v) => Children::ArityN(v.iter().map(|&c| f(c)).collect()),
        }
    }

    pub fn as_slice(&self) -> &[EgraphId] {
        match self {
            Children::Arity0 => &[],
            Children::Arity1(a) => a,
            Children::Arity2(a) => a,
            Children::Arity3(a) => a,
            Children::Arity4(a) => a,
            Children::Arity5(a) => a,
            Children::Arity6(a) => a,
            Children::ArityN(v) => v,
        }
    }

    pub fn len(&self) -> usize {
        match self {
            Children::Arity0 => 0,
            Children::Arity1(_) => 1,
            Children::Arity2(_) => 2,
            Children::Arity3(_) => 3,
            Children::Arity4(_) => 4,
            Children::Arity5(_) => 5,
            Children::Arity6(_) => 6,
            Children::ArityN(v) => v.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        matches!(self, Children::Arity0)
    }
}

/// Internal representation of a term stored in the egraph.
#[derive(Debug, Clone)]
pub struct TermEntry {
    pub op: Op,
    pub children: Children,
}

/// A slot in the egraph's term vector.
#[derive(Debug, Clone)]
pub enum TermSlot {
    /// Not allocated
    Empty,
    /// A fully registered term with op and children
    Term(TermEntry),
    /// An opaque term — participates in union-find and congruence propagation
    /// upward, but has no internal structure visible to the egraph.
    Opaque,
}

/// A pattern for e-matching. Recursive tree structure, never stored in the egraph.
#[derive(Debug, Clone)]
pub enum Pattern<T = EgraphId> {
    /// A variable to be bound during matching
    Var(Local),
    /// A ground term already in the egraph — match by equivalence class
    Ground(T),
    /// A function application with sub-patterns
    App(Op, Vec<Pattern<T>>),
}

pub type PatternId = usize;
