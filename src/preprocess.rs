// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Preprocessing step for function/ITE that takes in boolean inputs.
//! see for example "tests/regression/smt_files/edge_cases/test_bool.smt2" or
//! ""tests/regression/smt_files/edge_cases/test_bool_ite.smt2"" for an example

use yaspar_ir::ast::{ATerm::*, Attribute, TermAllocator};
use yaspar_ir::ast::{FetchSort, ObjectAllocatorExt, Repr, Term};

use crate::cnf::CNFConversion as _;
use crate::datatypes::axioms::find_datatype_axioms;
use crate::debug_println;
use crate::solver_state::SolverState;
use crate::utils::DeterministicHashSet;
use crate::verified::clause_buf::ClauseBuf;
use crate::verified::side::side_constraints;

/// For each subterm: the `ite` and `abs` axioms, the Tseitin definitions of Boolean subterms
/// without a literal, and the datatype axioms (`find_datatype_axioms`). The traversal is the
/// verified `verified::side::side_constraints`; this wrapper drops the ghost proofs.
pub fn check_for_function_bool(
    term: &Term,
    solver_state: &mut SolverState,
    from_quantifier: bool,
    ddsmt: bool,
    lazy_dt: bool,
) -> Vec<Vec<i32>> {
    debug_println!(
        16,
        0,
        "checking for function bool in term {} with from_quantifier {}",
        term,
        from_quantifier
    );
    let mut out = ClauseBuf::new(&solver_state.cnf_cache);
    side_constraints(
        solver_state,
        term,
        from_quantifier,
        ddsmt,
        lazy_dt,
        &mut out,
    );
    let vector = out.into_vec();
    debug_println!(16, 0, "returning {:?}", vector);
    vector
}

/// The `--ddsmt` constraints of a quantifier `term` (`forall`/`exists`): if the body does not
/// mention the bound variables, the quantifier equals its body; and the datatype axioms of
/// patterns that do not mention them. Only an optimization for ddsmt; `--ddsmt` is outside the
/// verified configuration.
pub fn ddsmt_quantifier_constraints(
    term: &Term,
    solver_state: &mut SolverState,
    from_quantifier: bool,
    lazy_dt: bool,
) -> Vec<Vec<i32>> {
    let ddsmt = true;
    let mut vector = vec![];
    let (Forall(var_bindings, t) | Exists(var_bindings, t)) = term.repr() else {
        return vector;
    };
    // if we have a forall statement equivalent to false, it must be false (just an optimization to help with ddsmt)
    let var_binding_strings = var_bindings.iter().map(|x| x.0.get()).collect();
    let nnf_t = t.nnf(solver_state); // kind've wasteful but necessary to get ddsmt to play nicely (todo: could eventually remove this)
    if !check_if_var_occurs_in_term(&nnf_t, &var_binding_strings, solver_state, ddsmt) {
        let equality = solver_state.eq(term.clone(), t.clone());
        let nnf_term = equality.nnf(solver_state);
        solver_state.insert_predecessor(&nnf_term, None, None, from_quantifier);
        let cnf_formula = nnf_term
            .cnf_tseitin(solver_state)
            .into_iter()
            .map(|x| x.into_iter().collect::<Vec<_>>());
        let sub_formula =
            check_for_function_bool(&nnf_t, solver_state, from_quantifier, ddsmt, lazy_dt);
        debug_println!(
            19,
            0,
            "We have the additional cnf_formula {:?}",
            cnf_formula
        );
        vector.extend(cnf_formula);
        debug_println!(
            19,
            0,
            "We have the additional sub_formula {:?}",
            sub_formula
        );
        vector.extend(sub_formula)
    }

    // also if we have a pattern that contains a subterm that is a datatype (and it contains none of the bound variables)
    // then we still want to instantiate adt axioms for it
    // this is just an optimization to help with ddsmt, I don't think this actually matters in practice
    // todo: could maybe delete this eventually
    if let Annotated(_, attrs) = t.repr() {
        for attr in attrs {
            if let Attribute::Pattern(patterns) = &attr {
                for pattern in patterns {
                    let additional_pattern_constraints = get_pattern_dt_constraints(
                        pattern,
                        &var_binding_strings,
                        solver_state,
                        from_quantifier,
                        ddsmt,
                        lazy_dt,
                    );
                    debug_println!(
                        19,
                        0,
                        "We have the additional constraints {:?}",
                        additional_pattern_constraints
                    );
                    vector.extend(additional_pattern_constraints)
                }
            }
        }
    }
    vector
}

/// gets datatype constraints from a pattern
fn get_pattern_dt_constraints(
    pattern: &Term,
    vars: &DeterministicHashSet<&String>,
    solver_state: &mut SolverState,
    from_quantifier: bool,
    ddsmt: bool,
    lazy_dt: bool,
) -> Vec<Vec<i32>> {
    let mut vector = vec![];

    // if the pattern does not occur in the term, we can treat it like a datatype
    if !check_if_var_occurs_in_term(pattern, vars, solver_state, ddsmt) {
        let sort = pattern.get_sort(solver_state);
        if solver_state.datatype_info.is_datatype(sort.sort_name()) {
            vector.extend(find_datatype_axioms(
                pattern,
                &sort,
                solver_state,
                from_quantifier,
                lazy_dt,
                ddsmt,
            ))
        }
    }

    match pattern.repr() {
        App(_, args, _) => {
            for arg in args {
                vector.extend(get_pattern_dt_constraints(
                    arg,
                    vars,
                    solver_state,
                    from_quantifier,
                    ddsmt,
                    lazy_dt,
                ))
            }
        }
        Ite(b, t1, t2) => {
            vector.extend(get_pattern_dt_constraints(
                b,
                vars,
                solver_state,
                from_quantifier,
                ddsmt,
                lazy_dt,
            ));
            vector.extend(get_pattern_dt_constraints(
                t1,
                vars,
                solver_state,
                from_quantifier,
                ddsmt,
                lazy_dt,
            ));
            vector.extend(get_pattern_dt_constraints(
                t2,
                vars,
                solver_state,
                from_quantifier,
                ddsmt,
                lazy_dt,
            ))
        }
        // no subcases to consider
        Global(..) | Constant(..) | Local(..) => {}
        _ => {
            panic!("We do not support patterns with {}", pattern)
        }
    };

    vector
}

// checks if any of the variables occur in a term
fn check_if_var_occurs_in_term(
    term: &Term,
    var_bindings: &DeterministicHashSet<&String>,
    solver_state: &mut SolverState,
    ddsmt: bool,
) -> bool {
    debug_println!(
        19,
        0,
        "checking if var {:?} occurs in term {}",
        var_bindings,
        term
    );
    match term.repr() {
        Constant(_, _) => false,
        Global(_, _) => false,
        Local(local) => var_bindings.contains(local.symbol.get()),
        // for And and Or, if they contain a false or true respectively, not that we don't have to consider it
        // this is a ddsmt optimization (dont produce sound proofs for this)
        And(items) => {
            if ddsmt {
                for item in items {
                    if item == &solver_state.get_false() {
                        return false;
                    }
                }
            }
            items
                .iter()
                .any(|t| check_if_var_occurs_in_term(t, var_bindings, solver_state, ddsmt))
        }
        Or(items) => {
            if ddsmt {
                for item in items {
                    if item == &solver_state.get_true() {
                        return false;
                    }
                }
            }
            items
                .iter()
                .any(|t| check_if_var_occurs_in_term(t, var_bindings, solver_state, ddsmt))
        }
        Xor(items) => items
            .iter()
            .any(|t| check_if_var_occurs_in_term(t, var_bindings, solver_state, ddsmt)),
        App(_, items, _) | Distinct(items) => items
            .iter()
            .any(|t| check_if_var_occurs_in_term(t, var_bindings, solver_state, ddsmt)),
        Annotated(t, _) | Not(t) => {
            check_if_var_occurs_in_term(t, var_bindings, solver_state, ddsmt)
        }
        Eq(t1, t2) => {
            check_if_var_occurs_in_term(t1, var_bindings, solver_state, ddsmt)
                || check_if_var_occurs_in_term(t2, var_bindings, solver_state, ddsmt)
        }
        Implies(items, t) => items.iter().fold(
            check_if_var_occurs_in_term(t, var_bindings, solver_state, ddsmt),
            |acc, t| acc || check_if_var_occurs_in_term(t, var_bindings, solver_state, ddsmt),
        ),
        Ite(t1, t2, t3) => {
            check_if_var_occurs_in_term(t1, var_bindings, solver_state, ddsmt)
                || check_if_var_occurs_in_term(t2, var_bindings, solver_state, ddsmt)
                || check_if_var_occurs_in_term(t3, var_bindings, solver_state, ddsmt)
        }
        Exists(var_bindings_innner, t) | Forall(var_bindings_innner, t) => {
            // Create a new set excluding the bound variables
            let mut filtered_vars = var_bindings.clone();
            for var_binding in var_bindings_innner {
                filtered_vars.remove(var_binding.0.get());
            }
            check_if_var_occurs_in_term(t, &filtered_vars, solver_state, ddsmt)
        }
        Let(..) | Matching(..) => todo!(),
    }
}
