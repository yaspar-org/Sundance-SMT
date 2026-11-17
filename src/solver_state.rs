// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The `SolverState` struct owns the egraph and all solver-level state
//! (CNF cache, quantifiers, datatypes, theory combination, etc.).
//!
//! External code (propagator, main, quantifier instantiation, etc.) interacts
//! with `SolverState`; the egraph is an internal component accessible via
//! `solver_state.egraph`.

use sat_interface::Formula;
use std::collections::{HashMap, HashSet};
use yaspar_ir::ast::ATerm::*;
use yaspar_ir::ast::alg::CheckIdentifier;
use yaspar_ir::ast::{
    Arena, Attribute, Context, FetchSort, HasArena, IdentifierKind, Local, Monomorphization, Repr,
    Term,
};

use crate::cnf::{CNFCache, CNFConversion, CNFEnv};
use crate::datatypes::axioms::{learn_ctor_selector_clauses, learn_or_not_term_tester_term};
use crate::datatypes::process::DatatypeInfo;
use crate::debug_println;
use crate::egraphs::basic::egraph::Egraph;
use crate::egraphs::traits::{Conflict, EgraphTrait};
use crate::proof::Theory;
use crate::solver_types::{
    Assertion, ConstructorType, ConstructorType::*, Polarity, Quantifier, TermOption,
};

use crate::utils::DeterministicHashMap;
use crate::verified::clause_buf::ClauseBuf;
use crate::verified::euf;
use crate::verified::term_lits;
use crate::verified::term_table::TermTable;

fn get_subterms(term: &Term) -> (String, Vec<&Term>) {
    match term.repr() {
        Annotated(term, _) => {
            let (func, mut subterms) = get_subterms(term);
            subterms.push(term);
            (func, subterms)
        }
        Eq(left, right) => ("=".to_string(), vec![left, right]),
        Distinct(items) => ("distinct".to_string(), items.iter().collect()),
        And(items) => ("and".to_string(), items.iter().collect()),
        Or(items) => ("or".to_string(), items.iter().collect()),
        Xor(items) => ("xor".to_string(), items.iter().collect()),
        App(func, items, _) => {
            let func_indices = &func.0.indices;
            let func_id = func.id_str();
            if func_indices.is_empty() {
                (func_id.get().clone(), items.iter().collect())
            } else {
                let r = format!("(is {})", func_indices[0].clone());
                (r, items.iter().collect())
            }
        }
        Implies(left, right) => {
            let mut subterms: Vec<&Term> = left.iter().collect();
            subterms.push(right);
            ("=>".to_string(), subterms)
        }
        Not(t) => ("not".to_string(), vec![t]),
        Ite(b, t1, t2) => ("ite".to_string(), vec![b, t1, t2]),
        Let(_, _) => panic!("We should have inlined all Let bindings"),
        Matching(..) => todo!(),
        Forall(_, middle_term) | Exists(_, middle_term) => {
            let (inner_term, pattern_subterms) =
                if let Annotated(inner_term, attrs) = middle_term.repr() {
                    let mut patterns = vec![];
                    for attr in attrs.iter() {
                        if let Attribute::Pattern(s_exprs) = &attr {
                            patterns.extend(s_exprs.iter());
                        }
                    }
                    (inner_term, patterns)
                } else {
                    // Unannotated quantifier: body only; triggers are inferred
                    // at registration (see register_arithmetic_and_quantifier).
                    (middle_term, vec![])
                };
            let mut subterms = vec![inner_term];
            subterms.extend(pattern_subterms);
            let name = if let Forall(..) = term.repr() {
                "forall".to_string()
            } else {
                "exists".to_string()
            };
            (name, subterms)
        }
        Constant(..) | Global(..) | Local(..) => ("".to_string(), vec![]),
    }
}

/// Solver-level state that wraps the egraph with theory-specific bookkeeping.
///
/// For now, the `Context` (term allocator) is accessed via `self.egraph.context`.
/// It will be moved here in a later step.
pub struct SolverState {
    pub context: Context,
    /// The core egraph (union-find, congruence closure, predecessors, backtracking).
    pub egraph: Egraph,

    /// Solver-level hash for tracking validity of recorded facts across backtracking.
    pub current_hash: u32,
    /// Maps decision level -> hash at which that level was entered.
    pub hash_at_level: Vec<u32>,

    /// Term uid -> term, term uid <-> egraph id, and the uids of `true` / `false` (verified,
    /// `verified/term_table.rs`). The id map uses FxHash, not bimap's default SipHash: it is
    /// probed on every to_egraph_id / to_solver_uid (i.e. every make_eq and find), and the
    /// SipHash version was among the top non-CaDiCaL costs on backtrack-heavy runs. FxHash is
    /// deterministic, so run-to-run reproducibility is kept.
    ///
    /// Private: the verified code relies on this field being assigned only in `new` (the
    /// solver-state trust layer, `verified/solver_state_spec.rs`).
    terms: TermTable,

    /// Cached assertions (equality, disequality, distinct, tester).
    pub assertions: Vec<Assertion>,

    /// Quantifier instances with triggers and guards.
    pub quantifiers: Vec<Quantifier>,

    /// Tracks quantifier instantiations to avoid duplicates.
    pub added_instantiations: HashMap<u64, HashSet<DeterministicHashMap<Local, Term>>>,

    /// Precomputed datatype constructor/selector info.
    pub datatype_info: DatatypeInfo,

    /// Maps terms to their constructor type (for datatype theory).
    pub term_constructors: DeterministicHashMap<u64, ConstructorType>,

    /// Pairs of terms for which we have learnt x = y \/ x > y \/ x < y.
    pub nelson_oppen_ineq_literals: HashSet<(u64, u64)>,

    /// Terms for which datatype axioms have been applied.
    pub datatype_axioms_applied: HashSet<u64>,

    /// Arithmetic terms for Nelson-Oppen theory combination.
    pub arithmetic_terms: Vec<u64>,

    /// Bidirectional mapping: term UID <-> SAT literal.
    pub cnf_cache: CNFCache,

    /// Whether to instantiate some datatype axioms lazily.
    pub lazy_dt: bool,

    /// Whether DDSMT optimizations are on (experimental, buggy).
    pub ddsmt: bool,

    /// Whether to skolemize eagerly.
    pub eager_skolem: bool,

    /// Whether to infer triggers for `forall` quantifiers lacking a `:pattern`
    /// annotation. When false, an untriggered `forall` panics.
    pub infer_triggers: bool,

    /// SAT literals for base-case constructor testers (used by cb_decide to prefer base cases)
    pub base_case_tester_lits: Vec<i32>,

    // --- Stats counters (harvested into SolverStats at end of solve) ---
    /// Number of datatype accessor axioms generated (selector projection axioms)
    pub stat_dt_accessor_ax: u64,
    /// Number of datatype constructor axioms generated (tester/exhaustiveness clauses)
    pub stat_dt_constructor_ax: u64,
    /// Number of datatype case splits (deferred tester clauses)
    pub stat_dt_splits: u64,
}

impl SolverState {
    /// Create a new SolverState. Takes ownership of the Context and config flags,
    /// creates the inner Egraph using the existing constructor.
    pub fn new(
        context: Context,
        lazy_dt: bool,
        ddsmt: bool,
        eager_skolem: bool,
        infer_triggers: bool,
    ) -> Self {
        use crate::egraphs::repr::Op;
        let mut context = context;
        let mut egraph = Egraph::new();
        // Register true and false in the egraph and the term table.
        let true_egraph_id = egraph.register_constant(Op::Constant("true".to_string()));
        let false_egraph_id = egraph.register_constant(Op::Constant("false".to_string()));
        let terms = TermTable::new(&mut context, true_egraph_id, false_egraph_id);
        let datatype_info = DatatypeInfo::from_context(&context);
        // Fixes the cache's ghost signatures to the declared signature.
        let cnf_cache = CNFCache::new_for(&context);

        SolverState {
            context,
            current_hash: 1,
            hash_at_level: vec![1, 1],
            terms,
            assertions: vec![],
            quantifiers: vec![],
            added_instantiations: HashMap::default(),
            datatype_info,
            term_constructors: DeterministicHashMap::new(),
            nelson_oppen_ineq_literals: HashSet::new(),
            datatype_axioms_applied: HashSet::new(),
            arithmetic_terms: vec![],
            cnf_cache,
            lazy_dt,
            ddsmt,
            eager_skolem,
            infer_triggers,
            egraph,
            base_case_tester_lits: vec![],
            stat_dt_accessor_ax: 0,
            stat_dt_constructor_ax: 0,
            stat_dt_splits: 0,
        }
    }

    fn cnf_env(&mut self) -> CNFEnv<'_> {
        CNFEnv {
            context: &mut self.context,
            cache: &mut self.cnf_cache,
        }
    }

    pub fn is_valid_hash(&self, hash: u32, level: usize) -> bool {
        hash >= self.hash_at_level[level] || hash == 0 || level == 0
    }

    pub fn get_u64_from_lit_with_polarity(&self, lit: i32) -> (u64, bool) {
        if let Some(num) = self.cnf_cache.reverse(lit).as_ref() {
            (*num, true)
        } else if let Some(num) = self.cnf_cache.reverse(-lit).as_ref() {
            (*num, false)
        } else {
            panic!("Term {} not found in cnf_cache", lit);
        }
    }

    pub fn get_lit_from_u64(&self, num: u64) -> i32 {
        self.cnf_cache.lookup_uid(num).unwrap()
    }

    pub fn get_lit_from_u64_safe(&self, num: u64) -> Option<i32> {
        self.cnf_cache.lookup_uid(num)
    }

    /// The term `lit` stands for: its term, or `(not t)` for the term `t` of `-lit` (verified,
    /// `term_lits::term_of_lit`).
    pub fn get_term_from_lit(&mut self, lit: i32) -> Term {
        term_lits::term_of_lit(self, lit)
    }

    pub fn get_term_from_lit_safe(&mut self, lit: i32) -> Option<Term> {
        term_lits::term_of_lit_opt(self, lit)
    }

    pub fn get_lit_from_term(&self, term: &Term) -> i32 {
        let num = term.uid();
        self.cnf_cache.lookup_uid(num).unwrap()
    }

    pub fn get_lit_from_term_safe(&self, term: &Term) -> Option<i32> {
        let num = term.uid();
        self.cnf_cache.lookup_uid(num)
    }

    pub fn get_or_allocate_lit_for_term(&mut self, term: &Term) -> i32 {
        if let Some(lit) = self.get_lit_from_term_safe(term) {
            lit
        } else {
            self.cnf_env().new_var_for_term(term)
        }
    }

    /// Convert an equality between two egraph IDs to a SAT literal (verified,
    /// `term_lits::make_eq`): the literal stands for `(= a b)` for the terms `a`, `b` of the two
    /// IDs, with shortcuts for `true` / `false`.
    pub fn make_eq(&mut self, x: u32, y: u32) -> i32 {
        term_lits::make_eq(self, x, y)
    }

    /// The negated equation literals `-make_eq(a, b)` of an explanation's pairs, in order
    /// (verified, `euf::explanation_lits`): each stands for the negation of its pair's
    /// equation in the cache after the call.
    pub fn explanation_lits(&mut self, equalities: &[(u32, u32)]) -> Vec<i32> {
        euf::explanation_lits(self, equalities)
    }

    /// The clause of an e-graph conflict, proved valid (verified, `euf::conflict_clause`): the
    /// negated equations of the explanation, then the conflict's tail, without repeated
    /// literals.
    pub(crate) fn conflict_clause(&mut self, conflict: &Conflict) -> ClauseBuf {
        euf::conflict_clause(self, conflict)
    }

    pub fn get_term(&self, num: u64) -> Term {
        self.terms.get_term(num)
    }

    pub fn get_term_ref(&self, num: u64) -> &Term {
        self.terms
            .get_ref(num)
            .unwrap_or_else(|| panic!("get_term_ref: no term for id {}", num))
    }

    pub fn get_term_safe(&self, num: u64) -> TermOption {
        self.terms.get(num)
    }

    /// The term table (read-only).
    pub(crate) fn terms(&self) -> &TermTable {
        &self.terms
    }

    /// Solver uid of the constant `true`.
    pub fn true_uid(&self) -> u64 {
        self.terms.true_uid()
    }

    /// Solver uid of the constant `false`.
    pub fn false_uid(&self) -> u64 {
        self.terms.false_uid()
    }

    /// The egraph ID of a solver term UID, if it has one.
    pub fn egraph_id(&self, solver_uid: u64) -> Option<u32> {
        self.terms.egraph_id(solver_uid)
    }

    /// Convert a solver term UID to the corresponding egraph ID.
    pub fn to_egraph_id(&self, solver_uid: u64) -> u32 {
        term_lits::to_egraph_id(&self.terms, solver_uid)
    }

    /// Convert an egraph term ID to the corresponding solver UID.
    pub fn to_solver_uid(&self, egraph_id: u32) -> u64 {
        term_lits::to_solver_uid(&self.terms, egraph_id)
    }

    /// The e-graph's key for a function or constant identifier. Congruence merges two
    /// applications with the same key, so distinct identifiers need distinct keys. An
    /// unindexed identifier is keyed by its name. An indexed one (like `(_ is C)`) is keyed by
    /// its name, a `|` and all its indices: no symbol name contains a `|` (quoted symbols
    /// exclude it), so this never equals the key of another identifier. (It used to be
    /// `(is C)`, which is also the name of the quoted symbol `|(is C)|`.)
    fn identifier_key(
        f: &yaspar_ir::ast::alg::QualifiedIdentifier<yaspar_ir::ast::Str, yaspar_ir::ast::Sort>,
    ) -> String {
        let indices = &f.0.indices;
        if indices.is_empty() {
            f.id_str().get().to_string()
        } else {
            format!("{}|{:?}", f.id_str().get(), indices)
        }
    }

    /// Extract Op from a yaspar Term.
    fn extract_op(term: &Term) -> crate::egraphs::repr::Op {
        use crate::egraphs::repr::Op;
        match term.repr() {
            Eq(_, _) => Op::Eq,
            Ite(_, _, _) => Op::Ite,
            Not(_) => Op::Not,
            And(_) => Op::And,
            Or(_) => Op::Or,
            Implies(_, _) => Op::Implies,
            Distinct(_) => Op::Distinct,
            App(f, _, _) => Op::App(Self::identifier_key(f)),
            Global(qid, _) => Op::App(Self::identifier_key(qid)),
            Constant(c, _) => Op::Constant(format!("{:?}", c)),
            Local(local) => Op::Local(local.clone()),
            _ => panic!("extract_op: unsupported term type {:?}", term.repr()),
        }
    }

    /// Solver-level recursive term registration (bottom-up).
    /// Recurses into subterms first, then registers this term.
    /// This guarantees children exist before parents in the egraph.
    pub fn insert_predecessor(
        &mut self,
        term: &Term,
        _parent: Option<u64>,
        guard: Option<u64>,
        from_quantifier: bool,
    ) -> u32 {
        use crate::egraphs::repr::Op;
        let num = term.uid();

        // Early return if already registered
        if self.terms.is_registered(num) {
            return self.to_egraph_id(num);
        }
        // Reuse egraph ID if build_pattern already allocated one for this term
        if let Some(eid) = self.terms.egraph_id(num) {
            self.terms.set_term(term);
            self.register_arithmetic_and_quantifier(term, guard);
            return eid;
        }

        // Add term to solver's terms list
        self.terms.set_term(term);

        // For quantifier terms, register as opaque (no congruence)
        if let Exists(_, _) | Forall(_, _) = term.repr() {
            let egraph_id = self.egraph.register_opaque();
            self.terms.map_id(term, egraph_id);
            self.register_arithmetic_and_quantifier(term, guard);
            return egraph_id;
        }

        // Recurse into subterms first (bottom-up: children before parents)
        let (_, subterms) = get_subterms(term);
        let egraph_children: Vec<u32> = subterms
            .iter()
            .map(|subterm| self.insert_predecessor(subterm, None, None, from_quantifier))
            .collect();

        // Register this term in the egraph
        let op = Self::extract_op(term);
        let egraph_id = if matches!(op, Op::Constant(_)) {
            self.egraph.register_constant(op)
        } else {
            self.egraph
                .register_term(op, &egraph_children, from_quantifier)
        };
        self.terms.map_id(term, egraph_id);
        self.register_arithmetic_and_quantifier(term, guard);
        egraph_id
    }

    /// Build a Pattern tree from a yaspar Term and compile it into the egraph.
    /// Returns the PatternId of the compiled pattern.
    fn build_pattern(&mut self, term: &Term) -> crate::egraphs::repr::PatternId {
        use crate::egraphs::EgraphTrait;
        let pattern = self.build_pattern_tree(term);
        self.egraph.compile_pattern(pattern)
    }

    /// Recursively build a Pattern tree from a yaspar Term (without compiling).
    fn build_pattern_tree(&mut self, term: &Term) -> crate::egraphs::repr::Pattern {
        use crate::egraphs::EgraphTrait;
        use crate::egraphs::repr::{Op, Pattern};

        let op = Self::extract_op(term);
        match &op {
            Op::Local(local) => Pattern::Var(local.clone()),
            Op::Constant(_)
            | Op::App(_)
            | Op::Eq
            | Op::Ite
            | Op::Not
            | Op::And
            | Op::Or
            | Op::Implies
            | Op::Distinct => {
                let (_, subterms) = get_subterms(term);
                if subterms.is_empty() {
                    let uid = term.uid();
                    let egraph_id = if let Some(eid) = self.terms.egraph_id(uid) {
                        eid
                    } else {
                        let eid = if matches!(op, Op::Constant(_)) {
                            self.egraph.register_constant(op.clone())
                        } else {
                            self.egraph.register_term(op.clone(), &[], false)
                        };
                        // Also stores the term as `Uninitialized` if it has no entry yet.
                        self.terms.map_id(term, eid);
                        eid
                    };
                    Pattern::Ground(egraph_id)
                } else {
                    let sub_patterns: Vec<Pattern> = subterms
                        .iter()
                        .map(|s| self.build_pattern_tree(s))
                        .collect();
                    Pattern::App(op, sub_patterns)
                }
            }
        }
    }

    /// Register a term for solver-level bookkeeping.
    /// Tracks arithmetic terms and registers quantifiers.
    fn register_arithmetic_and_quantifier(&mut self, term: &Term, guard: Option<u64>) {
        let num = term.uid();

        // Arithmetic term tracking
        let sort = term.get_sort(self.context.arena()).to_string();
        // TODO: Real arithmetic is not yet plumbed through the arithmetic
        // backends (they allocate integer variables and bucket Nelson-Oppen
        // model values as integers). Registering Real terms as integer
        // arithmetic is unsound, so panic instead of returning a wrong answer.
        // Real support is planned; this guard is a stopgap until then.
        if sort == "Real" {
            panic!(
                "Real arithmetic is not yet supported (term: {term}); \
                 support for Reals is planned. For now the arithmetic \
                 backends only handle Int."
            );
        }
        if sort == "Int" {
            if !self.arithmetic_terms.contains(&num) {
                self.arithmetic_terms.push(num);
            }
            let egraph_id = self.to_egraph_id(num);
            self.egraph.mark_arithmetic(egraph_id);
        }

        // Quantifier registration
        if let Exists(sorted_vars, middle_term) | Forall(sorted_vars, middle_term) = term.repr() {
            let is_forall = matches!(term.repr(), Forall(..));

            // Collect explicit `:pattern` triggers, `:no-pattern` exclusions,
            // and the de-annotated body.
            let mut no_pattern_terms: Vec<Term> = vec![];
            let (inner_term, mut trigger_ids) =
                if let Annotated(inner_term, attrs) = middle_term.repr() {
                    let mut trigger_ids = vec![];
                    for attr in attrs.iter() {
                        match attr {
                            Attribute::Pattern(s_exprs) => {
                                let pattern_ids: Vec<crate::egraphs::repr::PatternId> =
                                    s_exprs.iter().map(|p| self.build_pattern(p)).collect();
                                trigger_ids.push(pattern_ids);
                            }
                            Attribute::NoPattern(t) => {
                                no_pattern_terms.push(t.clone());
                            }
                            _ => {}
                        }
                    }
                    (inner_term.clone(), trigger_ids)
                } else {
                    (middle_term.clone(), vec![])
                };

            // Foralls are instantiated by e-matching and need a trigger. When a
            // forall has no `:pattern`, trigger inference is only attempted if
            // it was explicitly enabled (`--infer-triggers`); otherwise we fail
            // loudly rather than silently drop the axiom (unsound/incomplete
            // answer).
            if is_forall && trigger_ids.is_empty() && !self.infer_triggers {
                panic!(
                    "forall without a :pattern trigger: {term}\n\
                     Enable trigger inference with --infer-triggers to \
                     instantiate such quantifiers."
                );
            }
            // An existential is skolemized when it is true, but when it is
            // false it acts as a forall and is instantiated by e-matching like
            // one (Z3 turns it into a forall in NNF before inferring patterns).
            // So it gets inferred triggers too; if it has none, it can still be
            // skolemized.
            if trigger_ids.is_empty() && self.infer_triggers {
                let bound_names: Vec<String> =
                    sorted_vars.iter().map(|x| x.0.get().clone()).collect();
                if let Some(multipatterns) = crate::quantifiers::trigger_inference::infer_triggers(
                    &inner_term,
                    &bound_names,
                    &no_pattern_terms,
                ) {
                    for mp in multipatterns {
                        let pattern_ids: Vec<crate::egraphs::repr::PatternId> =
                            mp.iter().map(|p| self.build_pattern(p)).collect();
                        if !pattern_ids.is_empty() {
                            trigger_ids.push(pattern_ids);
                        }
                    }
                }
                // Inference enabled but no admissible trigger found for a
                // forall: still fail loudly rather than silently drop the axiom.
                if is_forall && trigger_ids.is_empty() {
                    panic!("Could not infer a trigger for untriggered forall: {term}");
                }
            }

            // Store quantifier body in the terms list (needed for substitution during
            // instantiation)
            self.terms.set_uninit_if_none(&inner_term);

            let variables: Vec<String> = sorted_vars.iter().map(|x| x.0.to_string()).collect();

            let polarity = if let Forall(..) = term.repr() {
                Polarity::Universal
            } else {
                Polarity::Existential
            };

            self.quantifiers.push(Quantifier {
                triggers: trigger_ids,
                variables,
                body: inner_term.uid(),
                body_locals: crate::quantifiers::quantifier::collect_locals(&inner_term),
                id: term.uid(),
                guard,
                polarity,
                skolemized: false,
            });
        }
    }
}

impl HasArena for SolverState {
    fn arena(&mut self) -> &mut Arena {
        self.context.arena()
    }
}

impl<T> CNFConversion<SolverState> for T
where
    T: for<'a> CNFConversion<CNFEnv<'a>>,
{
    fn cnf_tseitin(&self, env: &mut SolverState) -> Formula {
        self.cnf_tseitin(&mut env.cnf_env())
    }

    fn nnf(&self, env: &mut SolverState) -> Self {
        self.nnf(&mut env.cnf_env())
    }
}

// impl Deref for SolverState {
//     type Target = Egraph;

//     fn deref(&self) -> &Egraph {
//         &self.egraph
//     }
// }

// impl DerefMut for SolverState {
//     fn deref_mut(&mut self) -> &mut Egraph {
//         &mut self.egraph
//     }
// }

/// The clauses that processing an assignment produced.
pub enum AssignmentLemmas {
    /// An e-graph conflict, as a proved clause (`euf::conflict_clause`).
    Conflict(ClauseBuf),
    /// Datatype lemmas (not proved).
    Lemmas(Vec<(Vec<i32>, Theory)>),
}

/// Process a SAT literal assignment through the egraph.
/// This is the solver-level entry point that classifies the literal and
/// dispatches to the appropriate egraph operation (union, disequality, etc.).
pub fn process_assignment(
    lit: i32,
    solver_state: &mut SolverState,
    level: usize,
) -> Option<AssignmentLemmas> {
    use crate::egraphs::EgraphTrait;
    let lazy_dt = solver_state.lazy_dt;
    let ddsmt = solver_state.ddsmt;
    debug_println!(2, 0, "Processing literal {:} at level {}", lit, level);
    let sign = lit > 0;

    let term = solver_state.get_term_from_lit(lit.abs());
    debug_println!(24, 1, "Term: {}", term);
    let assertion = find_if_eq_diseq(&term, sign, solver_state, level);

    let true_egraph_id = solver_state.to_egraph_id(solver_state.true_uid());
    let false_egraph_id = solver_state.to_egraph_id(solver_state.false_uid());

    if let Some(t) = solver_state.cnf_cache.reverse(lit).as_ref() {
        let egraph_t = solver_state.to_egraph_id(*t);
        debug_println!(
            16,
            0,
            "We are in process_assignment, unioning with true for lit {} and t {} and true_term {}",
            lit,
            t,
            true_egraph_id
        );
        let union_result = solver_state.egraph.assert_equal(egraph_t, true_egraph_id);
        if let Some(conflict) = union_result.conflict {
            return Some(AssignmentLemmas::Conflict(
                solver_state.conflict_clause(&conflict),
            ));
        }
    }

    if let Some(t) = solver_state.cnf_cache.reverse(-lit).as_ref() {
        let egraph_t = solver_state.to_egraph_id(*t);
        debug_println!(
            16,
            0,
            "We are in process_assignment, unioning with false for lit {} and t {} and false_term {}",
            lit,
            t,
            false_egraph_id
        );
        let union_result = solver_state.egraph.assert_equal(egraph_t, false_egraph_id);
        if let Some(conflict) = union_result.conflict {
            return Some(AssignmentLemmas::Conflict(
                solver_state.conflict_clause(&conflict),
            ));
        };
    }

    debug_println!("Finished union to True/False");
    let additional_constraints = match assertion {
        Assertion::Tester {
            ctor_name,
            inner_term,
            term,
        } => {
            let dt_sort = inner_term.get_sort(solver_state);
            let _term_lit = solver_state.get_lit_from_term(&term);
            debug_println!(19, 0, "trying to get for the term {}", inner_term);
            match solver_state
                .term_constructors
                .get(&inner_term.uid())
                .unwrap()
            {
                Constructor {
                    name,
                    tester_term,
                    hash,
                    level,
                    ..
                } if solver_state.is_valid_hash(*hash, *level) => {
                    debug_println!(
                        11,
                        2,
                        "We have a valid prior constructor with name {} (our tester name is {})",
                        name,
                        ctor_name
                    );
                    if *name == ctor_name {
                        debug_println!(11, 2, "name == ctor_name");
                        None
                    } else {
                        debug_println!(11, 2, "name != ctor_name");
                        let tester_cnf = learn_or_not_term_tester_term(
                            solver_state,
                            tester_term.clone(),
                            term.clone(),
                            true,
                        );
                        Some(AssignmentLemmas::Lemmas(
                            tester_cnf
                                .into_iter()
                                .map(|c| (c, Theory::Datatypes))
                                .collect(),
                        ))
                    }
                }
                _ => {
                    solver_state.term_constructors.insert(
                        inner_term.uid(),
                        Constructor {
                            name: ctor_name.clone(),
                            tester_term: term.clone(),
                            children: vec![],
                            level,
                            hash: solver_state.current_hash,
                        },
                    );

                    if lazy_dt {
                        let dt_name = solver_state
                            .datatype_info
                            .constructors
                            .get(&ctor_name)
                            .unwrap();
                        let dt_dec = solver_state.datatype_info.datatypes.get(dt_name).unwrap();
                        let dt_dec = dt_dec
                            .monomorphize(&dt_sort, solver_state.context.arena())
                            .expect("type invariant violation: datatype fails to monomorphize");

                        let ctor = dt_dec
                            .constructors
                            .iter()
                            .find(|ctor| ctor.ctor == ctor_name)
                            .expect("type checking invariance violation: datatypes")
                            .clone();

                        let ctor_selector_clauses: Vec<Vec<i32>> = learn_ctor_selector_clauses(
                            solver_state,
                            &inner_term,
                            &ctor,
                            &dt_sort,
                            true,
                            ddsmt,
                            lazy_dt,
                        );
                        Some(AssignmentLemmas::Lemmas(
                            ctor_selector_clauses
                                .into_iter()
                                .map(|c| (c, Theory::Datatypes))
                                .collect(),
                        ))
                    } else {
                        None
                    }
                }
            }
        }
        Assertion::Equality { t1, t2, .. } => {
            debug_println!(
                16,
                0,
                "Merging: {} = {}",
                solver_state.get_term(t1),
                solver_state.get_term(t2)
            );

            let et1 = solver_state.to_egraph_id(t1);
            let et2 = solver_state.to_egraph_id(t2);
            let union_result = solver_state.egraph.assert_equal(et1, et2);
            union_result
                .conflict
                .map(|conflict| AssignmentLemmas::Conflict(solver_state.conflict_clause(&conflict)))
        }
        Assertion::Disequality { t1, t2, level, .. } => {
            debug_println!(
                16,
                0,
                "Adding disequality {} ≠ {} to stack at level {:?}",
                solver_state.get_term(t1),
                solver_state.get_term(t2),
                level,
            );

            let et1 = solver_state.to_egraph_id(t1);
            let et2 = solver_state.to_egraph_id(t2);
            let result = solver_state.egraph.assert_disequal(et1, et2, lit);
            if let Some(conflict) = result.conflict {
                // The clause ends with the equation `make_eq(et1, et2)`.
                let clause = solver_state.conflict_clause(&conflict);
                debug_println!(
                    16,
                    1,
                    "Contradiction found [1]: {:?} [{:?}]",
                    clause
                        .get(0)
                        .iter()
                        .map(|x| solver_state.get_term_from_lit(*x))
                        .collect::<Vec<_>>(),
                    clause.get(0)
                );
                return Some(AssignmentLemmas::Conflict(clause));
            }
            None
        }
        Assertion::Distinct { terms, .. } => {
            let egraph_terms: Vec<u32> = terms
                .iter()
                .map(|t| solver_state.to_egraph_id(*t))
                .collect();
            let result = solver_state.egraph.assert_distinct(&egraph_terms, lit);
            if let Some(conflict) = result.conflict {
                // The clause ends with `-lit`.
                let clause = solver_state.conflict_clause(&conflict);
                debug_println!(
                    16,
                    0,
                    "Contradiction found in distinct: {:?}",
                    clause.get(0)
                );
                return Some(AssignmentLemmas::Conflict(clause));
            }
            None
        }
        Assertion::Other => None,
    };

    debug_assert!(
        solver_state.egraph.find(true_egraph_id) != solver_state.egraph.find(false_egraph_id),
        "true and false merged without conflict being detected"
    );

    additional_constraints
}

/// Classify a term+sign as an assertion type (equality, disequality, tester, etc.)
pub fn find_if_eq_diseq<'a>(
    term: &'a Term,
    sign: bool,
    solver_state: &'a SolverState,
    level: usize,
) -> Assertion {
    let hash = solver_state.current_hash;
    match term.repr() {
        App(f, t, _) if sign && let Some(IdentifierKind::Is(ctor_name)) = f.get_kind() => {
            assert_eq!(t.len(), 1);
            let inner_term = t[0].clone();
            Assertion::Tester {
                ctor_name,
                inner_term,
                term: term.clone(),
            }
        }
        Eq(left, right) => {
            if sign {
                debug_println!(1, 2, "Creating equality assertion");
                Assertion::Equality {
                    t1: left.uid(),
                    t2: right.uid(),
                    level,
                    hash,
                }
            } else {
                debug_println!(1, 2, "Creating disequality assertion");
                Assertion::Disequality {
                    t1: left.uid(),
                    t2: right.uid(),
                    level,
                    hash,
                }
            }
        }
        Distinct(terms) => {
            if sign {
                debug_println!(1, 2, "Creating equality assertion");
                Assertion::Distinct {
                    terms: terms.iter().map(|x| x.uid()).collect(),
                    level,
                    hash,
                }
            } else {
                panic!("We do not currently support the negation of a distinct")
            }
        }
        Not(inner) => match inner.repr() {
            Eq(left, right) => {
                debug_println!(1, 2, "Creating disequality assertion");
                assert!(sign);
                Assertion::Disequality {
                    t1: left.uid(),
                    t2: right.uid(),
                    level,
                    hash,
                }
            }
            Distinct(_) => {
                panic!("We do not currently support the negation of a distinct")
            }
            _ => {
                debug_println!(0, 2, "Found negation, treating as Other");
                Assertion::Other
            }
        },
        _ => {
            debug_println!(
                0,
                2,
                "Found unsupported operator: {:?}, treating as Other",
                term.repr()
            );
            Assertion::Other
        }
    }
}
