// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The unverified theory of the real-type shell. It owns Sundance's real `SolverState` and
//! mutates it freely, as the callback code does today. It builds requests only with Sundance's
//! verified producers: the e-graph conflicts of `process_assignment` (`euf::conflict_clause`)
//! and `skolem_clauses`. The shell checks each request at run time.

use crate::proto::Mirror;
use crate::real::Req;
use sundance_smt::egraphs::EgraphTrait;
use sundance_smt::solver_state::{AssignmentLemmas, SolverState, process_assignment};
use sundance_smt::verified::cnf_cache::CNFCache;
use sundance_smt::verified::glue::Glue;
use sundance_smt::verified::skolem::{Skolemization, skolem_clauses};
use yaspar_ir::ast::{ObjectAllocatorExt, Term};

pub struct RealTheory {
    pub ss: SolverState,
    /// A quantifier to skolemize at the first callback.
    pub skolemize: Option<Term>,
    /// Feed assignments to the e-graph and report its conflicts.
    pub euf: bool,
    /// Report one conflict clause built against a second cache: the shell must refuse it.
    pub tamper: bool,
    level: usize,
    started: bool,
    /// Variables below this one have been reported for observation.
    observed_up_to: i32,
}

impl RealTheory {
    pub fn new(ss: SolverState, skolemize: Option<Term>, euf: bool, tamper: bool) -> Self {
        let observed_up_to = ss.cnf_cache.next_var();
        RealTheory {
            ss,
            skolemize,
            euf,
            tamper,
            level: 0,
            started: false,
            observed_up_to,
        }
    }

    /// Ask the shell to observe the variables allocated since the last call.
    fn observe_new(&mut self, reqs: &mut Vec<Req>) {
        let next = self.ss.cnf_cache.next_var();
        for v in self.observed_up_to..next {
            reqs.push(Req::Observe(v));
        }
        self.observed_up_to = next;
    }

    fn first_requests(&mut self, glue: &Glue, reqs: &mut Vec<Req>) {
        if self.started {
            return;
        }
        self.started = true;
        if let Some(q) = self.skolemize.take() {
            let sk = Skolemization::new(&mut self.ss.context, &self.ss.cnf_cache, &q);
            let batch = skolem_clauses(glue, &mut self.ss, &sk, false, true);
            reqs.push(Req::Skolem(batch));
        }
        if self.tamper {
            // A buffer from a fresh cache: its signature anchor is the input one, as the glue's
            // is, but its literal map is its own. Variable 1 of the fresh cache stands for
            // `false`, whatever it stands for in the solver's cache.
            let mut other = CNFCache::new_for(&self.ss.context);
            other.set_describing(true);
            let f = self.ss.context.get_false();
            let v = other.new_var(&f);
            let mut b = sundance_smt::verified::clause_buf::ClauseBuf::new(&other);
            b.push_valid(&other, vec![-v]);
            reqs.push(Req::Buffer(b));
        }
    }

    pub fn on_assignment(&mut self, glue: &Glue, _m: &Mirror, lits: &[i32]) -> Vec<Req> {
        let mut reqs = Vec::new();
        self.first_requests(glue, &mut reqs);
        if self.euf {
            for &lit in lits {
                match process_assignment(lit, &mut self.ss, self.level, glue) {
                    Some(AssignmentLemmas::Conflict(b)) | Some(AssignmentLemmas::Lemmas(b)) => {
                        reqs.push(Req::Buffer(b))
                    }
                    None => {}
                }
            }
        }
        self.observe_new(&mut reqs);
        reqs
    }

    pub fn on_new_level(&mut self, glue: &Glue, _m: &Mirror) -> Vec<Req> {
        let mut reqs = Vec::new();
        self.level += 1;
        self.ss.egraph.notify_new_decision_level();
        self.first_requests(glue, &mut reqs);
        self.observe_new(&mut reqs);
        reqs
    }

    pub fn on_backtrack(&mut self, glue: &Glue, _m: &Mirror, level: usize) -> Vec<Req> {
        let mut reqs = Vec::new();
        self.level = level;
        self.ss.egraph.backtrack_to(level);
        self.first_requests(glue, &mut reqs);
        self.observe_new(&mut reqs);
        reqs
    }

    pub fn on_check_model(&mut self, glue: &Glue, _m: &Mirror, _model: &[i32]) -> (bool, Vec<Req>) {
        let mut reqs = Vec::new();
        self.first_requests(glue, &mut reqs);
        self.observe_new(&mut reqs);
        (true, reqs)
    }

    pub fn on_decide(&mut self, glue: &Glue, _m: &Mirror) -> (i32, Vec<Req>) {
        let mut reqs = Vec::new();
        self.first_requests(glue, &mut reqs);
        self.observe_new(&mut reqs);
        (0, reqs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::real::{Verdict, solve_real};
    use sundance_smt::cnf::CNFConversion;
    use yaspar_ir::ast::{Context, GlobalSubst, LetElim, Repr, TermAllocator, Typecheck, alg};
    use yaspar_ir::untyped::UntypedAst;

    /// The front end of `main` for `src`, on a describing cache: the glue with its input CNF and
    /// side constraints, the solver state, and the NNF of each assertion.
    fn setup(src: &str) -> (Glue, SolverState, Vec<Term>) {
        let commands = UntypedAst.parse_script_str(src).unwrap();
        let mut context = Context::new();
        let typed = commands.type_check(&mut context).unwrap();
        let mut assertions: Vec<Term> = typed
            .iter()
            .filter_map(|c| match c.repr() {
                alg::Command::Assert(t) => Some(t.clone()),
                _ => None,
            })
            .collect();
        let f = context.get_false();
        let not_f = context.not(f);
        let t = context.get_true();
        assertions.push(t);
        assertions.push(not_f);
        let mut ss = SolverState::new(context, true, false, false, false);
        ss.cnf_cache.set_describing(true);
        let let_free: Vec<Term> = assertions
            .iter()
            .map(|a| a.let_elim(&mut ss.context))
            .collect();
        let expanded = let_free.gsubst_all(&mut ss.context);
        let expanded: Vec<Term> = expanded
            .iter()
            .map(|t| t.let_elim(&mut ss.context))
            .collect();
        let mut glue = Glue::new(&ss.context, &ss.cnf_cache, expanded.clone());
        let mut nnfs = Vec::new();
        for (i, e) in expanded.iter().enumerate() {
            let nnf = e.nnf(&mut ss);
            ss.insert_predecessor(&nnf, None, None, false);
            nnfs.push(nnf);
            glue.encode_input(&mut ss.context, &mut ss.cnf_cache, i);
        }
        for i in 0..glue.num_inputs() {
            glue.side_constraints(&mut ss, i, false, true);
        }
        (glue, ss, nnfs)
    }

    #[test]
    fn plain_sat() {
        let (glue, ss, _) = setup("(declare-const p Bool) (assert p)");
        assert!(matches!(
            solve_real(glue, ss, None, true, false),
            Verdict::Sat
        ));
    }

    #[test]
    fn euf_conflict_makes_unsat() {
        // Propositionally satisfiable; only the e-graph's conflict clause refutes it.
        let src = "(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-const c U)
                   (assert (= a b)) (assert (= b c)) (assert (not (= a c)))";
        let (glue, ss, _) = setup(src);
        assert!(matches!(
            solve_real(glue, ss, None, true, false),
            Verdict::Unsat
        ));
    }

    #[test]
    fn without_euf_it_is_sat() {
        let src = "(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-const c U)
                   (assert (= a b)) (assert (= b c)) (assert (not (= a c)))";
        let (glue, ss, _) = setup(src);
        assert!(matches!(
            solve_real(glue, ss, None, false, false),
            Verdict::Sat
        ));
    }

    #[test]
    fn skolem_batch_makes_unsat() {
        // The quantifier is an atom of the input CNF; only the Skolem batch's guarded clause
        // `¬q ∨ (p k ∧ ¬p k)` and its definitions refute it.
        let src = "(declare-sort U 0) (declare-fun p (U) Bool)
                   (assert (exists ((x U)) (and (p x) (not (p x)))))";
        let (glue, ss, nnfs) = setup(src);
        let q = nnfs[0].clone();
        assert!(matches!(
            solve_real(glue, ss, Some(q), false, false),
            Verdict::Unsat
        ));
    }

    #[test]
    fn without_skolem_it_is_sat() {
        let src = "(declare-sort U 0) (declare-fun p (U) Bool)
                   (assert (exists ((x U)) (and (p x) (not (p x)))))";
        let (glue, ss, _) = setup(src);
        assert!(matches!(
            solve_real(glue, ss, None, false, false),
            Verdict::Sat
        ));
    }

    #[test]
    fn foreign_literal_map_poisons() {
        // The tampered buffer's clause `[¬v]` is valid in its own cache (`v` is `false` there),
        // but in the solver's cache its variable stands for `p`: pushing it would refute a
        // satisfiable input. The shell refuses it and does not answer `sat`.
        let (glue, ss, _) = setup("(declare-const p Bool) (assert p)");
        assert!(matches!(
            solve_real(glue, ss, None, false, true),
            Verdict::Unknown
        ));
    }
}
