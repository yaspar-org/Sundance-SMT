// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The unverified toy theory. It owns the CNF cache and mutates it freely, as Sundance's
//! unverified code mutates `SolverState`. It builds requests only through the verified
//! constructors in `proto`, and the shell checks each request against the glue at run time.

use crate::proto::{Mirror, Request, ToyBuf, ToyCache, ToyGlue, ToyInstance, ToySkolem};

/// What the toy theory does in a scenario.
#[derive(Default)]
pub struct Script {
    /// Clauses pushed at the first callback.
    pub lemmas: Vec<Vec<i32>>,
    /// Clauses pushed together, as one buffer, at the first callback.
    pub buffered: Vec<Vec<i32>>,
    /// A Skolem symbol and a clause over a fresh variable for it (`0` in the clause stands for
    /// that variable), pushed at the first callback.
    pub skolem: Option<(u64, Vec<i32>)>,
    /// Clauses whose literal map disagrees with the glue's: pushing them must poison the shell.
    pub bogus: Vec<Vec<i32>>,
    /// A clause given back when the first model is found.
    pub reject_once: Option<Vec<i32>>,
    /// Refuse the first model without giving anything back.
    pub refuse_silently: bool,
    /// Variables to observe at the first callback.
    pub observe: Vec<i32>,
    /// Decisions to propose, in order.
    pub decisions: Vec<i32>,
}

pub struct TheoryState {
    pub cache: ToyCache,
    script: Script,
    started: bool,
    rejected: bool,
    pub decide_calls: usize,
    pub check_calls: usize,
    pub skolem_var: i32,
}

impl TheoryState {
    pub fn new(cache: ToyCache, script: Script) -> Self {
        TheoryState {
            cache,
            script,
            started: false,
            rejected: false,
            decide_calls: 0,
            check_calls: 0,
            skolem_var: 0,
        }
    }

    fn first_requests(&mut self) -> Vec<Request> {
        let mut reqs = Vec::new();
        if self.started {
            return reqs;
        }
        self.started = true;
        for v in &self.script.observe {
            reqs.push(Request::Observe(*v));
        }
        for c in &self.script.lemmas {
            reqs.push(Request::Instance(
                ToyInstance::new(&self.cache, c.clone()).expect("lemma is valid"),
            ));
        }
        if !self.script.buffered.is_empty() {
            let mut b = ToyBuf::new(&self.cache);
            for c in &self.script.buffered {
                assert!(b.add(&self.cache, c.clone()), "buffered clause is valid");
            }
            reqs.push(Request::Buffered(b));
        }
        if let Some((sym, clause)) = self.script.skolem.clone() {
            let v = self.cache.new_var(sym);
            assert!(v > 0);
            self.skolem_var = v;
            let clause: Vec<i32> = clause.iter().map(|&l| if l == 0 { v } else { l }).collect();
            let k = ToySkolem::new(&self.cache, sym, clause).expect("skolem batch is valid");
            self.cache.add_symbol(sym);
            reqs.push(Request::Observe(v));
            reqs.push(Request::Skolem(k));
        }
        for c in &self.script.bogus {
            // A second cache that maps every variable to the term 99, a symbol of its own
            // signature: valid there, inconsistent with the glue.
            let mut other = ToyCache::new(vec![99]);
            let max = c.iter().map(|l| l.unsigned_abs()).max().unwrap_or(0);
            for _ in 0..max {
                other.new_var(99);
            }
            reqs.push(Request::Instance(
                ToyInstance::new(&other, c.clone()).expect("bogus clause is valid in its cache"),
            ));
        }
        reqs
    }

    pub fn on_assignment(&mut self, _g: &ToyGlue, _m: &Mirror, _lits: &[i32]) -> Vec<Request> {
        self.first_requests()
    }

    pub fn on_new_level(&mut self, _g: &ToyGlue, _m: &Mirror) -> Vec<Request> {
        self.first_requests()
    }

    pub fn on_backtrack(&mut self, _g: &ToyGlue, _m: &Mirror, _level: usize) -> Vec<Request> {
        self.first_requests()
    }

    pub fn on_check_model(
        &mut self,
        _g: &ToyGlue,
        _m: &Mirror,
        _model: &[i32],
    ) -> (bool, Vec<Request>) {
        self.check_calls += 1;
        let mut reqs = self.first_requests();
        if self.rejected {
            return (true, reqs);
        }
        if let Some(c) = self.script.reject_once.clone() {
            self.rejected = true;
            reqs.push(Request::Instance(
                ToyInstance::new(&self.cache, c).expect("rejecting clause is valid"),
            ));
            return (false, reqs);
        }
        if self.script.refuse_silently {
            self.rejected = true;
            return (false, reqs);
        }
        (true, reqs)
    }

    pub fn on_decide(&mut self, _g: &ToyGlue, _m: &Mirror) -> (i32, Vec<Request>) {
        let reqs = self.first_requests();
        let lit = self
            .script
            .decisions
            .get(self.decide_calls)
            .copied()
            .unwrap_or(0);
        self.decide_calls += 1;
        (lit, reqs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proto::{Verdict, glue_with_base, solve_with_shell};

    /// Symbols 10 and 30 are in the signature; terms 20 and 40 are not.
    /// Variables: 1 -> 10, 2 -> 20, 3 -> 30, 4 -> 40.
    fn cache() -> ToyCache {
        let mut c = ToyCache::new(vec![10, 30]);
        for uid in [10, 20, 30, 40] {
            c.new_var(uid);
        }
        c
    }

    fn run(base: Vec<Vec<i32>>, observe: Vec<i32>, script: Script) -> Verdict {
        let c = cache();
        let glue = glue_with_base(&c, &base);
        let th = TheoryState::new(c, script);
        let (v, g) = solve_with_shell(glue, th, &base, &observe);
        assert!(g.is_some());
        v
    }

    fn is_sat(v: &Verdict) -> bool {
        matches!(v, Verdict::Sat)
    }
    fn is_unsat(v: &Verdict) -> bool {
        matches!(v, Verdict::Unsat)
    }
    fn is_unknown(v: &Verdict) -> bool {
        matches!(v, Verdict::Unknown)
    }

    #[test]
    fn plain_sat() {
        let v = run(vec![vec![1, 2]], vec![1, 2], Script::default());
        assert!(is_sat(&v));
    }

    #[test]
    fn lemma_makes_unsat() {
        // [1] is valid: variable 1 stands for symbol 10.
        let script = Script {
            lemmas: vec![vec![1]],
            ..Default::default()
        };
        let v = run(vec![vec![-1], vec![1, 2]], vec![1, 2], script);
        assert!(is_unsat(&v));
    }

    #[test]
    fn buffer_makes_unsat() {
        let script = Script {
            buffered: vec![vec![1, -2], vec![3, 2]],
            ..Default::default()
        };
        let v = run(vec![vec![-1], vec![-3], vec![1, 2]], vec![1, 2, 3], script);
        assert!(is_unsat(&v));
    }

    #[test]
    fn invalid_lemma_is_refused() {
        // [2] is not valid: term 20 is not a symbol.
        let c = cache();
        assert!(ToyInstance::new(&c, vec![2]).is_none());
        let mut b = ToyBuf::new(&c);
        assert!(!b.add(&c, vec![-1, 2]));
        assert!(b.add(&c, vec![-1, 3]));
    }

    #[test]
    fn skolem_makes_unsat() {
        // The batch adds symbol 50 and the clause [v] for a fresh variable v standing for 50.
        // Asserting [-v] in the base is not possible before v exists, so the clause [-v, 2]
        // and the base clause [-2] give the conflict.
        let script = Script {
            skolem: Some((50, vec![0])),
            lemmas: vec![],
            ..Default::default()
        };
        // Variable 5 is the next fresh variable of the cache.
        let v = run(
            vec![vec![-5, 2], vec![-2], vec![1, 3]],
            vec![1, 2, 3],
            script,
        );
        assert!(is_unsat(&v));
    }

    #[test]
    fn reject_once_then_sat() {
        let script = Script {
            reject_once: Some(vec![3, -1]),
            ..Default::default()
        };
        let v = run(vec![vec![1, 2]], vec![1, 2, 3], script);
        assert!(is_sat(&v));
    }

    #[test]
    fn reject_once_then_unsat() {
        let script = Script {
            reject_once: Some(vec![3]),
            ..Default::default()
        };
        let v = run(vec![vec![-3], vec![1, 2]], vec![1, 2, 3], script);
        assert!(is_unsat(&v));
    }

    #[test]
    fn mismatch_poisons() {
        let script = Script {
            bogus: vec![vec![1]],
            ..Default::default()
        };
        let v = run(vec![vec![-1], vec![1, 2]], vec![1, 2], script);
        // The bogus clause would make it unsat; it is dropped, and `sat` is not answered.
        assert!(is_unknown(&v));
    }

    #[test]
    fn silent_refusal_poisons() {
        let script = Script {
            refuse_silently: true,
            ..Default::default()
        };
        let v = run(vec![vec![1, 2]], vec![1, 2], script);
        assert!(is_unknown(&v));
    }

    #[test]
    fn bad_decisions_are_filtered() {
        // 7 is not observed, 0 and i32::MIN are not literals, 1 is assigned after [1] propagates.
        let script = Script {
            decisions: vec![7, 0, i32::MIN, 1, -2, 2, 3],
            ..Default::default()
        };
        let v = run(vec![vec![1], vec![2, 3]], vec![1, 2, 3], script);
        assert!(is_sat(&v));
    }

    #[test]
    fn observe_from_callback() {
        let script = Script {
            observe: vec![3, 4],
            decisions: vec![4, -3],
            ..Default::default()
        };
        let v = run(vec![vec![1, 2], vec![3, 4]], vec![1], script);
        assert!(is_sat(&v));
    }
}
