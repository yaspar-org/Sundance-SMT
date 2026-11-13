// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use sat_interface::{Clause, Formula};
use yaspar_ir::ast::{ATerm, Context, Term};
use yaspar_ir::traits::Repr;

/// Extended CNF conversion trait that provides our own implementations
/// while being compatible with yaspar-ir's CNFConversion trait
pub trait CNFConversion<Env> {
    /// Convert to CNF using Tseitin transformation (bidirectional encoding)
    fn cnf_tseitin(&self, env: &mut Env) -> Formula;

    /// Convert to Negative Normal Form (NNF)
    fn nnf(&self, env: &mut Env) -> Self;
}

use crate::verified::clause_buf::ClauseBuf;
/// Cache structure for CNF and NNF transformations (verified, `src/verified/cnf_cache.rs`).
pub use crate::verified::cnf_cache::CNFCache;

pub(crate) struct CNFEnv<'a> {
    pub(crate) context: &'a mut Context,
    pub(crate) cache: &'a mut CNFCache,
}

impl CNFEnv<'_> {
    /// If the term has not yet received a literal in the `CNFCache`,
    /// allocates a fresh variable for it and stores it in the cache.
    /// The fresh variable is always positive, even if the term itself has a leading `Not`.
    ///
    /// Note: Only for use by the eDRAT proof system.
    /// Consider simplifying your terms with `nnf()` or `cnf_tseitin()` instead.
    pub fn new_var_for_term(&mut self, term: &Term) -> i32 {
        self.cache.new_var_for_term(term)
    }
}

/// The verified Tseitin encoding of `t` (`src/verified/tseitin.rs`): its definitional
/// clauses, then the top-level unit clause asserting it.
fn tseitin_formula(t: &Term, env: &mut CNFEnv) -> Formula {
    let mut buf = ClauseBuf::new(env.cache);
    let v = crate::verified::tseitin::tseitin(env.context, env.cache, t, &mut buf);
    let mut formula = Formula::new(buf.into_vec().into_iter().map(Clause::new).collect());
    formula.add(Clause::single(v));
    formula
}

impl CNFConversion<CNFEnv<'_>> for Term {
    fn cnf_tseitin(&self, env: &mut CNFEnv) -> Formula {
        // CNF conversion using Tseitin transformation
        let nnf = self.nnf(env);
        tseitin_formula(&nnf, env)
    }

    /// The verified NNF (`src/verified/nnf.rs`).
    fn nnf(&self, env: &mut CNFEnv) -> Self {
        crate::verified::nnf::nnf(env.context, env.cache, self, true)
    }
}

impl CNFConversion<CNFEnv<'_>> for Vec<Term> {
    fn cnf_tseitin(&self, env: &mut CNFEnv) -> Formula {
        let mut formula = Formula::empty();
        let nnfs = self.nnf(env);
        let mut buf = ClauseBuf::new(env.cache);
        let lits = nnfs
            .iter()
            .map(|t| crate::verified::tseitin::tseitin(env.context, env.cache, t, &mut buf))
            .collect::<Vec<_>>();
        for c in buf.into_vec() {
            formula.add(Clause::new(c));
        }
        for l in lits {
            formula.add(Clause::single(l));
        }
        formula
    }

    fn nnf(&self, env: &mut CNFEnv) -> Self {
        self.iter()
            .flat_map(|t| {
                let t = crate::verified::nnf::nnf(env.context, env.cache, t, true);
                match t.repr() {
                    ATerm::And(ts) => ts.clone(),
                    _ => vec![t],
                }
            })
            .collect()
    }
}

/// Utility function to check if a term has no disjunctions
fn has_no_disjunction(t: &Term) -> bool {
    match t.repr() {
        ATerm::And(ts) => ts.iter().all(has_no_disjunction),
        ATerm::Or(_) => false,
        _ => true,
    }
}

/// Partition NNF terms into (those that have no disjunction, those that have disjunctions)
pub fn partition_nnfs(ts: Vec<Term>) -> (Vec<Term>, Vec<Term>) {
    ts.into_iter().partition(has_no_disjunction)
}

/// Inserts the literal, if valid, and returns `true` if the literal was inserted.
/// Otherwise, returns `false`.
///
/// The literal is not inserted if it is already in the clause
/// or if adding it would cause the clause to become a tautology.
pub fn push_literal(clause: &mut Vec<i32>, literal: i32) -> bool {
    assert!(literal != 0);
    if clause.contains(&-literal) || clause.contains(&literal) {
        false
    } else {
        clause.push(literal);
        true
    }
}

/// Inserts the literal only if it isn't already present in the clause
/// and if inserting it would not cause tautology.
///
/// Returns `true` if literal is in the clause after the function returns.
/// In other words, returns `true` if it was added or if it was already present.
pub fn push_literal_if_not_tautology(clause: &mut Vec<i32>, literal: i32) -> bool {
    assert!(literal != 0);
    if clause.contains(&-literal) {
        return false;
    } else if !clause.contains(&literal) {
        clause.push(literal);
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use yaspar_ir::ast::{Context, ObjectAllocatorExt, TermAllocator};

    #[test]
    fn test_sundance_nnf_false() {
        let mut context = Context::default();
        let mut cache = CNFCache::new();
        let mut env = CNFEnv {
            context: &mut context,
            cache: &mut cache,
        };
        let terms = vec![env.context.get_false()];
        let nnf = terms.nnf(&mut env);
        assert_eq!(nnf, terms);
    }

    #[test]
    fn test_sundance_cnf_tseitin_conjunction() {
        let mut context = Context::default();
        let mut cache = CNFCache::new();
        let mut env = CNFEnv {
            context: &mut context,
            cache: &mut cache,
        };

        // Test: Simple conjunction (a ∧ b)
        let a = env.context.simple_symbol("a");
        let b = env.context.simple_symbol("b");
        let and_term = env.context.and(vec![a.clone(), b.clone()]);

        let formula = and_term.cnf_tseitin(&mut env);

        // Should have exactly 4 clauses for Tseitin transformation of (a ∧ b)
        assert_eq!(formula.0.len(), 4);

        // Verify variables exist in cache
        assert!(env.cache.var_map().contains_key(&a.uid()));
        assert!(env.cache.var_map().contains_key(&b.uid()));
        assert!(env.cache.var_map().contains_key(&and_term.uid()));
    }
}
