// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use crate::solver_state::SolverState;
use crate::verified::clause_buf::ClauseBuf;
use crate::verified::trichotomy::trichotomy_clause;

/// The trichotomy clause `(< x y) ∨ (> x y) ∨ (= x y)` of the terms with uids `x` and `y`, in a
/// buffer of one proved clause (verified, `trichotomy::trichotomy_clause`: the clause is valid,
/// and there is none unless both terms are `Int`s). Returns `None` if the trichotomy has
/// already been emitted for this pair; marks the pair as emitted on the first call.
///
/// Call-site obligation of the verified builder (`tri_ok`): both uids are registered terms,
/// which are closed terms of the fragment. The propagator passes the uids of two terms of the
/// arithmetic model (`ArithTranslator::check` registers `solver_state.arithmetic_terms`).
pub fn nelson_oppen_trichotomy(
    x: u64,
    y: u64,
    solver_state: &mut SolverState,
) -> Option<ClauseBuf> {
    if solver_state.nelson_oppen_ineq_literals.contains(&(x, y)) {
        return None;
    }
    solver_state.nelson_oppen_ineq_literals.insert((x, y));
    trichotomy_clause(solver_state, x, y)
}

#[cfg(test)]
mod tests {
    use super::*;
    use yaspar_ir::ast::{Context, Repr, Typecheck, alg};
    use yaspar_ir::untyped::UntypedAst;

    /// A solver state with the (registered) assertions of `input`.
    fn state_of(input: &str) -> (SolverState, Vec<yaspar_ir::ast::Term>) {
        let commands = UntypedAst.parse_script_str(input).expect("parse failed");
        let mut context = Context::new();
        let typed = commands.type_check(&mut context).expect("typecheck failed");
        let assertions: Vec<_> = typed
            .iter()
            .filter_map(|c| match c.repr() {
                alg::Command::Assert(t) => Some(t.clone()),
                _ => None,
            })
            .collect();
        let mut ss = SolverState::new(context, true, false, false, false);
        for a in &assertions {
            ss.insert_predecessor(a, None, None, false);
        }
        (ss, assertions)
    }

    /// The uids of the two arguments of an application or equation.
    fn arg_uids(t: &yaspar_ir::ast::Term) -> (u64, u64) {
        match t.repr() {
            alg::Term::App(_, args, _) => (args[0].uid(), args[1].uid()),
            alg::Term::Eq(a, b) => (a.uid(), b.uid()),
            _ => panic!("unexpected assertion {t}"),
        }
    }

    #[test]
    fn trichotomy_of_two_ints_once() {
        let (mut ss, asserts) =
            state_of("(declare-const x Int) (declare-const y Int) (assert (<= x y))");
        let (x, y) = arg_uids(&asserts[0]);
        let clause = nelson_oppen_trichotomy(x, y, &mut ss).expect("a clause");
        assert_eq!(clause.len(), 1);
        let lits = clause.get(0);
        assert_eq!(lits.len(), 3);
        let terms: Vec<String> = lits
            .iter()
            .map(|l| ss.get_term_from_lit(*l).to_string())
            .collect();
        assert_eq!(terms, vec!["(< x y)", "(> x y)", "(= x y)"]);
        // Emitted once per pair.
        assert!(nelson_oppen_trichotomy(x, y, &mut ss).is_none());
    }

    #[test]
    fn no_trichotomy_for_non_int_terms() {
        // The comparisons read values as integers, so the clause would not be valid for two
        // distinct values of another sort.
        let (mut ss, asserts) =
            state_of("(declare-sort U 0) (declare-const a U) (declare-const b U) (assert (= a b))");
        let (a, b) = arg_uids(&asserts[0]);
        assert!(nelson_oppen_trichotomy(a, b, &mut ss).is_none());
    }
}
