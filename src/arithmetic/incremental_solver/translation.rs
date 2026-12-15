// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Translation layer between the egraph/solver-state world and the abstract
//! `IncrementalArithSolver` trait. Owns the bidirectional mapping between
//! egraph ids and solver VarIds.

use crate::arithmetic::incremental_solver::{
    ArithCheckResult, ArithConstraint, ArithExpr, IncrementalArithSolver, PartialCheckResult, VarId,
};
use crate::arithmetic::lia::stats::Stats as LiaStats;
use crate::arithmetic::lia::variables::VarType;
use crate::arithmetic::lp::{ArithResult, ArithValue, Coefficient};
use crate::egraphs::EgraphTrait;
use crate::solver_state::SolverState;
use crate::utils::{DeterministicHashMap, DeterministicHashSet};
use dashu::Rational;
use yaspar_ir::ast::{
    ATerm::{self, App, Global, Not},
    FetchSort, Repr, TermAllocator,
    alg::Constant as AlgConstant,
};
use yaspar_ir::statics::REAL;

/// Bridges the propagator's egraph/term world and the abstract arithmetic solver.
pub struct ArithTranslator {
    solver: Box<dyn IncrementalArithSolver>,
    /// egraph_id -> VarId.
    egraph_to_var: DeterministicHashMap<u32, VarId>,
    /// VarId -> Some(solver_uid) for translating check results back.
    var_to_solver_uid: Vec<Option<u64>>,
    /// Per-level: egraph_ids registered at that level. Cleared on backtrack.
    vars_by_level: Vec<Vec<u32>>,
    /// Abs-lits known to be non-arithmetic.
    non_arithmetic_lits: DeterministicHashSet<i32>,
    /// Abs-lits already returned by `drain_merges`. Never cleared: SAT lits
    /// persist across backtracks, so each only needs registering once.
    seen_merge_lits: DeterministicHashSet<i32>,
    /// Solver uids of products registered as opaque vars (two or more non-constant factors).
    products: Vec<u64>,
    /// `(product, factor index, numeral)` triples already linearized by `linearize_products`.
    linearized: DeterministicHashSet<(u64, usize, u32)>,
    /// Set when a product is registered, so the next `drain_merges` scans it.
    products_dirty: bool,
}

impl ArithTranslator {
    pub fn new(solver: Box<dyn IncrementalArithSolver>) -> Self {
        Self {
            solver,
            egraph_to_var: DeterministicHashMap::new(),
            var_to_solver_uid: Vec::new(),
            vars_by_level: vec![Vec::new()],
            non_arithmetic_lits: DeterministicHashSet::default(),
            seen_merge_lits: DeterministicHashSet::default(),
            products: Vec::new(),
            linearized: DeterministicHashSet::default(),
            products_dirty: false,
        }
    }

    /// Get or register a VarId for an egraph_id.
    pub fn get_or_register_var(
        &mut self,
        egraph_id: u32,
        decision_level: usize,
        solver_state: &mut SolverState,
    ) -> VarId {
        if let Some(&var_id) = self.egraph_to_var.get(&egraph_id) {
            return var_id;
        }
        let solver_uid = solver_state.to_solver_uid(egraph_id);
        let sort = var_type(solver_uid, solver_state);
        let definition = self.build_var_definition(egraph_id, solver_state);
        let var_id = self.solver.register_var(sort, definition, false);
        self.egraph_to_var.insert(egraph_id, var_id);
        while self.var_to_solver_uid.len() <= var_id as usize {
            self.var_to_solver_uid.push(None);
        }
        self.var_to_solver_uid[var_id as usize] = Some(solver_uid);
        while self.vars_by_level.len() <= decision_level {
            self.vars_by_level.push(Vec::new());
        }
        self.vars_by_level[decision_level].push(egraph_id);
        var_id
    }

    /// Build the RHS of a definitional equality for a var. None for free vars.
    fn build_var_definition(
        &mut self,
        egraph_id: u32,
        solver_state: &mut SolverState,
    ) -> Option<ArithExpr> {
        let solver_uid = solver_state.to_solver_uid(egraph_id);
        let expr_map = extract_lazy_expression(solver_uid, solver_state)?;
        let is_self_reference = expr_map.len() == 2
            && expr_map.get(&Coefficient::Constant) == Some(&Rational::ZERO)
            && expr_map.get(&Coefficient::Term(egraph_id)) == Some(&Rational::ONE);
        if is_self_reference {
            if let App(identifier, _, _) = solver_state.get_term(solver_uid).repr()
                && identifier.0.symbol.as_str() == "*"
            {
                self.products.push(solver_uid);
                self.products_dirty = true;
            }
            return None;
        }
        Some(self.coeff_map_to_expr(&expr_map, solver_state))
    }

    /// For each opaque product with a factor whose class has a numeral root `c`, add the product
    /// with that factor replaced by `c`. Congruence merges the two, and the new term is linear
    /// once at most one non-constant factor is left. Returns whether any term was added.
    fn linearize_products(&mut self, solver_state: &mut SolverState) -> bool {
        self.products_dirty = false;
        let mut added = false;
        for &product_uid in &self.products {
            let product = solver_state.get_term(product_uid);
            let App(identifier, args, sort) = product.repr() else {
                continue;
            };
            for (k, arg) in args.iter().enumerate() {
                let arg_id = solver_state.to_egraph_id(arg.uid());
                let root = solver_state.egraph.find(arg_id);
                if root == arg_id {
                    continue;
                }
                let numeral = solver_state.get_term(solver_state.to_solver_uid(root));
                if !matches!(numeral.repr(), ATerm::Constant(AlgConstant::Numeral(_), _))
                    || !self.linearized.insert((product_uid, k, root))
                {
                    continue;
                }
                let mut new_args = args.clone();
                new_args[k] = numeral;
                let linear = solver_state
                    .context
                    .app(identifier.clone(), new_args, sort.clone());
                solver_state.insert_predecessor(&linear, None, None, true);
                added = true;
            }
        }
        added
    }

    /// Convert a Coefficient map to an ArithExpr, registering referenced vars.
    fn coeff_map_to_expr(
        &mut self,
        map: &DeterministicHashMap<Coefficient, Rational>,
        solver_state: &mut SolverState,
    ) -> ArithExpr {
        let mut terms = Vec::new();
        let mut constant = Rational::ZERO;
        let mut divs = Vec::new();
        let mut mods = Vec::new();
        for (k, c) in map {
            match k {
                Coefficient::Constant => {
                    constant = c.clone();
                }
                Coefficient::Term(eid) => {
                    // Note: this may recursively register vars via get_or_register_var_internal.
                    // Definitions are structural facts; the solver keeps them across backtracks.
                    let var_id = self.get_or_register_var_internal(*eid, solver_state);
                    terms.push((var_id, c.clone()));
                }
                Coefficient::Div(a, b) => {
                    let va = self.get_or_register_var_internal(*a, solver_state);
                    let vb = self.get_or_register_var_internal(*b, solver_state);
                    divs.push((va, vb, c.clone()));
                }
                Coefficient::Mod(a, b) => {
                    let va = self.get_or_register_var_internal(*a, solver_state);
                    let vb = self.get_or_register_var_internal(*b, solver_state);
                    mods.push((va, vb, c.clone()));
                }
            }
        }
        ArithExpr {
            terms,
            constant,
            divs,
            mods,
        }
    }

    /// Internal helper — registers with report_in_model=false.
    fn get_or_register_var_internal(
        &mut self,
        egraph_id: u32,
        solver_state: &mut SolverState,
    ) -> VarId {
        self.register_var_impl(egraph_id, solver_state, false)
    }

    /// Register a var that should appear in model buckets on SAT.
    /// If already registered, upgrades it to model-reporting.
    fn get_or_register_model_var(
        &mut self,
        egraph_id: u32,
        solver_state: &mut SolverState,
    ) -> VarId {
        if let Some(&var_id) = self.egraph_to_var.get(&egraph_id) {
            self.solver.mark_model_var(var_id);
            return var_id;
        }
        self.register_var_impl(egraph_id, solver_state, true)
    }

    fn register_var_impl(
        &mut self,
        egraph_id: u32,
        solver_state: &mut SolverState,
        report_in_model: bool,
    ) -> VarId {
        if let Some(&var_id) = self.egraph_to_var.get(&egraph_id) {
            return var_id;
        }
        let solver_uid = solver_state.to_solver_uid(egraph_id);
        let sort = var_type(solver_uid, solver_state);
        let definition = self.build_var_definition(egraph_id, solver_state);
        let var_id = self.solver.register_var(sort, definition, report_in_model);
        self.egraph_to_var.insert(egraph_id, var_id);
        while self.var_to_solver_uid.len() <= var_id as usize {
            self.var_to_solver_uid.push(None);
        }
        self.var_to_solver_uid[var_id as usize] = Some(solver_uid);
        let level = self.vars_by_level.len().saturating_sub(1);
        self.vars_by_level[level].push(egraph_id);
        var_id
    }

    /// Extract an ArithConstraint from a SAT literal. None if not arithmetic.
    pub fn extract_constraint(
        &mut self,
        lit: i32,
        solver_state: &mut SolverState,
    ) -> Option<ArithConstraint> {
        let (term_id, polarity) = solver_state.get_u64_from_lit_with_polarity(lit);
        let term = solver_state.get_term(term_id);
        let (term, polarity) = match term.repr() {
            Not(t) => (t.clone(), !polarity),
            _ => (term, polarity),
        };
        let App(identifier, args, _) = term.repr() else {
            return None;
        };
        if args.len() != 2 {
            return None;
        }
        let left_map = extract_lazy_expression(args[0].uid(), solver_state)?;
        let right_map = extract_lazy_expression(args[1].uid(), solver_state)?;
        let left = self.coeff_map_to_expr(&left_map, solver_state);
        let right = self.coeff_map_to_expr(&right_map, solver_state);
        let constraint = match (identifier.0.symbol.as_str(), polarity) {
            ("<=", true) => ArithConstraint::Leq(left, right),
            ("<=", false) => ArithConstraint::Lt(right, left),
            (">=", true) => ArithConstraint::Leq(right, left),
            (">=", false) => ArithConstraint::Lt(left, right),
            ("<", true) => ArithConstraint::Lt(left, right),
            ("<", false) => ArithConstraint::Leq(right, left),
            (">", true) => ArithConstraint::Lt(right, left),
            (">", false) => ArithConstraint::Leq(left, right),
            _ => return None,
        };
        Some(constraint)
    }

    /// Push a SAT literal into the solver if it's arithmetic.
    pub fn on_literal(&mut self, lit: i32, solver_state: &mut SolverState) {
        let abs_lit = lit.abs();
        if self.non_arithmetic_lits.contains(&abs_lit) {
            return;
        }
        let Some(constraint) = self.extract_constraint(lit, solver_state) else {
            self.non_arithmetic_lits.insert(abs_lit);
            return;
        };
        self.solver.push_constraint(constraint, lit);
    }

    /// Drain egraph merge queue and push equalities, linearizing products whose factors
    /// merged with a numeral. Returns new SAT lits.
    pub fn drain_merges(&mut self, solver_state: &mut SolverState) -> Vec<i32> {
        let mut new_lits = Vec::new();
        loop {
            let merges = solver_state.egraph.drain_arithmetic_equalities();
            let merged = !merges.is_empty();
            for (a, b) in merges {
                let lit = solver_state.make_eq(a, b);
                let va = self.get_or_register_var_internal(a, solver_state);
                let vb = self.get_or_register_var_internal(b, solver_state);
                if self.seen_merge_lits.insert(lit.abs()) {
                    new_lits.push(lit);
                }
                self.solver.push_equality(va, vb, lit);
            }
            // A merge may have fixed a product's factor to a numeral. A linearized product is
            // merged with the original by congruence, which queues another merge to push.
            if !(merged || self.products_dirty) || !self.linearize_products(solver_state) {
                return new_lits;
            }
        }
    }

    /// Cheap feasibility check on the current trail (no model, no NO probe).
    pub fn check_partial_trail(&mut self) -> PartialCheckResult {
        self.solver.check_partial_trail()
    }

    /// See [`IncrementalArithSolver::is_exact`].
    pub fn is_exact(&self) -> bool {
        self.solver.is_exact()
    }

    /// Register all arithmetic terms (with report_in_model=true), call check,
    /// and translate the result back.
    pub fn check(&mut self, solver_state: &mut SolverState) -> ArithResult {
        let arith_terms = solver_state.arithmetic_terms.clone();
        for term_id in &arith_terms {
            let egraph_id = solver_state.to_egraph_id(*term_id);
            let _ = self.get_or_register_model_var(egraph_id, solver_state);
        }
        let result = self.solver.check();
        #[cfg(debug_assertions)]
        if let ArithCheckResult::Sat(buckets) = &result {
            self.debug_assert_one_value_per_class(buckets, solver_state);
        }
        self.translate_result(result, solver_state)
    }

    /// Debug-build check of what `drain_merges` maintains: terms in one egraph class
    /// get the same value in the solver's model. Nelson-Oppen probing only compares
    /// class roots, so a missing equality would otherwise go unnoticed.
    #[cfg(debug_assertions)]
    fn debug_assert_one_value_per_class(
        &self,
        buckets: &DeterministicHashMap<ArithValue, DeterministicHashSet<VarId>>,
        solver_state: &SolverState,
    ) {
        let mut class_value: DeterministicHashMap<u32, (&ArithValue, u64)> =
            DeterministicHashMap::new();
        for (value, var_ids) in buckets {
            for var_id in var_ids {
                let Some(Some(uid)) = self.var_to_solver_uid.get(*var_id as usize) else {
                    continue;
                };
                let root = solver_state.egraph.find(solver_state.to_egraph_id(*uid));
                if let Some((other_value, other_uid)) = class_value.insert(root, (value, *uid)) {
                    assert!(
                        other_value == value,
                        "egraph-equal arithmetic terms {} and {} have different values {:?} and {:?}",
                        solver_state.get_term(other_uid),
                        solver_state.get_term(*uid),
                        other_value,
                        value
                    );
                }
            }
        }
    }

    fn translate_result(
        &self,
        result: ArithCheckResult,
        solver_state: &SolverState,
    ) -> ArithResult {
        match result {
            ArithCheckResult::Unsat(lits) => ArithResult::Unsat(lits, LiaStats::new()),
            ArithCheckResult::Sat(buckets) => {
                let mut translated: DeterministicHashMap<ArithValue, DeterministicHashSet<u64>> =
                    DeterministicHashMap::new();
                for (value, var_ids) in buckets {
                    let mut set = DeterministicHashSet::default();
                    for var_id in var_ids {
                        if let Some(Some(solver_uid)) = self.var_to_solver_uid.get(var_id as usize)
                        {
                            let egraph_id = solver_state.to_egraph_id(*solver_uid);
                            if solver_state.egraph.find(egraph_id) == egraph_id {
                                set.insert(*solver_uid);
                            }
                        }
                    }
                    if !set.is_empty() {
                        translated.insert(value, set);
                    }
                }
                ArithResult::Sat(translated, LiaStats::new())
            }
            ArithCheckResult::Unknown => ArithResult::Unknown,
        }
    }

    /// Notify the solver of a new decision level.
    pub fn notify_new_decision_level(&mut self) {
        self.solver.notify_new_decision_level();
        self.vars_by_level.push(Vec::new());
    }

    /// Notify backtrack. VarId bindings are permanent (never recycled), so the
    /// egraph_id -> VarId map is *not* evicted here: a term keeps the same VarId
    /// for the whole solve. Evicting it would force re-registration under a new
    /// VarId on every backtrack — either recycling an index (colliding two
    /// contradictory `var_N` definitions in Z3, a spurious empty-core unsat) or
    /// growing the VarId space without bound. We still pop the per-level record
    /// so level bookkeeping stays aligned with the solver.
    pub fn notify_backtrack(&mut self, level: usize) {
        self.solver.notify_backtrack(level);
        while self.vars_by_level.len() > level + 1 {
            self.vars_by_level.pop();
        }
    }
}

/// The arithmetic sort of the term `solver_uid` (`Int` unless it is `Real`).
fn var_type(solver_uid: u64, solver_state: &mut SolverState) -> VarType {
    let term = solver_state.get_term(solver_uid);
    if term
        .get_sort(&mut solver_state.context)
        .sort_name()
        .as_str()
        == REAL
    {
        VarType::Real
    } else {
        VarType::Int
    }
}

/// `find()`-free linear expression extractor. Returns a map of
/// Coefficient → Rational, or None if the term isn't arithmetic.
pub fn extract_lazy_expression(
    term_id: u64,
    solver_state: &mut SolverState,
) -> Option<DeterministicHashMap<Coefficient, Rational>> {
    let term = solver_state.get_term(term_id);
    let mut expr: DeterministicHashMap<Coefficient, Rational> = DeterministicHashMap::new();
    expr.insert(Coefficient::Constant, Rational::ZERO);

    let opaque = |ss: &mut SolverState, expr: &mut DeterministicHashMap<Coefficient, Rational>| {
        expr.insert(Coefficient::Term(ss.to_egraph_id(term_id)), Rational::ONE);
    };
    let accumulate = |expr: &mut DeterministicHashMap<Coefficient, Rational>,
                      sub: DeterministicHashMap<Coefficient, Rational>,
                      negate: bool| {
        for (k, c) in sub {
            let c = if negate { -c } else { c };
            *expr.entry(k).or_insert(Rational::ZERO) += c;
        }
    };
    let is_constant = |m: &DeterministicHashMap<Coefficient, Rational>| {
        m.len() == 1 && m.contains_key(&Coefficient::Constant)
    };

    match term.repr() {
        ATerm::Constant(AlgConstant::Numeral(num), _) => {
            *expr.get_mut(&Coefficient::Constant).unwrap() = Rational::from(num.clone());
            Some(expr)
        }
        ATerm::Constant(AlgConstant::Decimal(dec), _) => {
            // A decimal literal is finite, so its conversion is exact.
            let value = Rational::try_from(dec.clone()).expect("decimal literal is not finite");
            *expr.get_mut(&Coefficient::Constant).unwrap() = value;
            Some(expr)
        }
        ATerm::Constant(..) => Some(expr),
        Global(..) => {
            opaque(solver_state, &mut expr);
            Some(expr)
        }
        App(identifier, args, _) => match (identifier.0.symbol.as_str(), args.len()) {
            ("+", _) => {
                for arg in args.iter() {
                    accumulate(
                        &mut expr,
                        extract_lazy_expression(arg.uid(), solver_state)?,
                        false,
                    );
                }
                Some(expr)
            }
            ("-", 0) => None,
            ("-", 1) => {
                accumulate(
                    &mut expr,
                    extract_lazy_expression(args[0].uid(), solver_state)?,
                    true,
                );
                Some(expr)
            }
            ("-", _) => {
                accumulate(
                    &mut expr,
                    extract_lazy_expression(args[0].uid(), solver_state)?,
                    false,
                );
                for arg in args.iter().skip(1) {
                    accumulate(
                        &mut expr,
                        extract_lazy_expression(arg.uid(), solver_state)?,
                        true,
                    );
                }
                Some(expr)
            }
            ("*", n) if n > 0 => {
                // Fold the (possibly n-ary) factors left-to-right, scaling by constant
                // factors, as `extract_linear_expression` (lp.rs) does. The product is
                // linear iff at most one factor is non-constant; otherwise the whole
                // term stays opaque.
                let mut acc = extract_lazy_expression(args[0].uid(), solver_state)?;
                for arg in args.iter().skip(1) {
                    let factor = extract_lazy_expression(arg.uid(), solver_state)?;
                    let (scale, other) = if is_constant(&acc) {
                        (acc[&Coefficient::Constant].clone(), factor)
                    } else if is_constant(&factor) {
                        (factor[&Coefficient::Constant].clone(), acc)
                    } else {
                        opaque(solver_state, &mut expr);
                        return Some(expr);
                    };
                    acc = other.into_iter().map(|(k, c)| (k, &scale * c)).collect();
                }
                Some(acc)
            }
            ("/", n) if n > 1 => {
                // Real division, left-associative. Dividing by a nonzero constant scales the
                // dividend; any other divisor (a variable, or zero, which SMT-LIB leaves
                // unspecified) leaves the whole term opaque, so the egraph treats it like an
                // uninterpreted function of its arguments.
                let mut acc = extract_lazy_expression(args[0].uid(), solver_state)?;
                for arg in args.iter().skip(1) {
                    let divisor = extract_lazy_expression(arg.uid(), solver_state)?;
                    let scale = match divisor.get(&Coefficient::Constant) {
                        Some(d) if is_constant(&divisor) && *d != Rational::ZERO => {
                            Rational::ONE / d
                        }
                        _ => {
                            opaque(solver_state, &mut expr);
                            return Some(expr);
                        }
                    };
                    acc = acc.into_iter().map(|(k, c)| (k, &scale * c)).collect();
                }
                Some(acc)
            }
            // An `Int` as a `Real`: the same linear expression.
            ("to_real", 1) => extract_lazy_expression(args[0].uid(), solver_state),
            ("div", 2) => {
                let a = solver_state.to_egraph_id(args[0].uid());
                let b = solver_state.to_egraph_id(args[1].uid());
                expr.insert(Coefficient::Div(a, b), Rational::ONE);
                Some(expr)
            }
            ("mod", 2) => {
                let a = solver_state.to_egraph_id(args[0].uid());
                let b = solver_state.to_egraph_id(args[1].uid());
                expr.insert(Coefficient::Mod(a, b), Rational::ONE);
                Some(expr)
            }
            ("*" | "/" | "div" | "mod", _) => None,
            _ => {
                opaque(solver_state, &mut expr);
                Some(expr)
            }
        },
        _ => {
            opaque(solver_state, &mut expr);
            Some(expr)
        }
    }
}
