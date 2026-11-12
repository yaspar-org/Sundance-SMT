// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The queue of external clauses waiting for CaDiCaL (P1.4).
//!
//! Theory lemmas, quantifier instances and Skolem clauses are queued with [`ClauseQueue::push`].
//! CaDiCaL pulls them through the external-propagator callbacks: `cb_has_external_clause` asks
//! whether a clause is waiting, then `cb_add_external_clause_lit` returns its literals one at a
//! time, ending with `0`. That callback is [`ClauseQueue::next_lit`].
//!
//! This module is verified: every clause CaDiCaL receives through `next_lit` contains every
//! literal of some queued clause, so it is implied by that clause. (In fact it is that clause
//! in reverse order, but only the implication is proved, because only it is needed.) The ghost
//! state records:
//! * `queued()`: every clause ever pushed;
//! * `delivered()`: every clause `next_lit` has finished delivering (split at the `0`s);
//! * `emitted()`: the literals of the clause being delivered so far.
//!
//! The invariant `wf()` gives `db_implies(queued(), delivered())`. `lemma_unsat_transfer` then
//! turns CaDiCaL's verdict on the clauses it received (T-C1, `cadical_spec.rs`) into a verdict
//! on the queued clauses.
//!
//! Once a clause starts to be delivered, it is moved to `current`. Clauses pushed in the
//! middle of a delivery cannot interleave with it, so correctness does not depend on the
//! callback protocol. The only protocol assumption is that CaDiCaL asks for a literal only
//! after `cb_has_external_clause` returned `true`. If it does not, `next_lit` panics, as the
//! previous code did.

use sundance_spec::clauses::*;
use vstd::prelude::*;

verus! {

/// A literal CaDiCaL accepts: non-zero (`0` ends a clause) and not `INT_MIN` (it has no
/// negation).
pub open spec fn lit_ok(l: int) -> bool {
    l != 0 && l != i32::MIN as int
}

pub open spec fn lits_ok(c: Seq<i32>) -> bool {
    forall|i: int| #![trigger c[i]] 0 <= i < c.len() ==> lit_ok(c[i] as int)
}

/// An exec clause as a spec clause.
pub open spec fn clause_of(c: Seq<i32>) -> Clause {
    c.map_values(|l: i32| l as int)
}

pub struct ClauseQueue {
    /// Clauses waiting to be delivered. The last one is delivered first.
    pending: Vec<Vec<i32>>,
    /// The literals of the clause being delivered that have not been returned yet. The last
    /// one is returned first.
    current: Vec<i32>,
    /// Whether a clause is being delivered.
    active: bool,
    queued: Ghost<Seq<Clause>>,
    delivered: Ghost<Seq<Clause>>,
    emitted: Ghost<Seq<int>>,
    /// The queued clause being delivered.
    source: Ghost<Clause>,
}

impl ClauseQueue {
    /// Every clause ever pushed.
    pub closed spec fn queued(&self) -> Seq<Clause> {
        self.queued@
    }

    /// The clauses delivered to CaDiCaL so far: the literals `next_lit` returned, split at
    /// each `0`.
    pub closed spec fn delivered(&self) -> Seq<Clause> {
        self.delivered@
    }

    /// The literals of the clause being delivered that `next_lit` has returned so far.
    pub closed spec fn emitted(&self) -> Seq<int> {
        self.emitted@
    }

    /// No clause is waiting or being delivered (what `cb_has_external_clause` answers).
    pub closed spec fn idle(&self) -> bool {
        !self.active && self.pending@.len() == 0
    }

    /// The queue invariant. It is maintained by every operation; the propagator's invariant
    /// will include it (P1.6).
    pub closed spec fn wf(&self) -> bool {
        &&& forall|i: int| #![trigger self.pending@[i]]
            0 <= i < self.pending@.len() ==> lits_ok(self.pending@[i]@) && self.queued@.contains(
                clause_of(self.pending@[i]@),
            )
        &&& db_implies(self.queued@, self.delivered@)
        &&& lits_ok(self.current@)
        &&& self.active ==> {
            &&& self.queued@.contains(self.source@)
            &&& forall|i: int| #![trigger self.source@[i]]
                0 <= i < self.source@.len() ==> clause_of(self.current@).contains(self.source@[i])
                    || self.emitted@.contains(self.source@[i])
        }
        &&& !self.active ==> self.emitted@ == Seq::<int>::empty()
    }

    pub fn new() -> (r: Self)
        ensures
            r.queued() == Seq::<Clause>::empty(),
            r.delivered() == Seq::<Clause>::empty(),
            r.emitted() == Seq::<int>::empty(),
            r.idle(),
            r.wf(),
    {
        ClauseQueue {
            pending: Vec::new(),
            current: Vec::new(),
            active: false,
            queued: Ghost(Seq::empty()),
            delivered: Ghost(Seq::empty()),
            emitted: Ghost(Seq::empty()),
            source: Ghost(Seq::empty()),
        }
    }

    /// Queue a clause for CaDiCaL.
    pub fn push(&mut self, clause: Vec<i32>)
        requires
            old(self).wf(),
            lits_ok(clause@),
        ensures
            final(self).wf(),
            final(self).queued() == old(self).queued().push(clause_of(clause@)),
            final(self).delivered() == old(self).delivered(),
            final(self).emitted() == old(self).emitted(),
            !final(self).idle(),
    {
        let ghost q0 = self.queued@;
        let ghost c = clause_of(clause@);
        self.pending.push(clause);
        self.queued = Ghost(q0.push(c));
        proof {
            lemma_contains_push(q0, c);
            lemma_db_implies_push(q0, c, self.delivered@);
            assert(self.queued@[q0.len() as int] == c);
            assert(self.pending@[self.pending@.len() - 1]@ == clause@);
        }
    }

    /// Whether a clause is waiting or being delivered.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r == self.idle(),
    {
        !self.active && self.pending.len() == 0
    }

    /// The length of the clause CaDiCaL will receive next (for statistics), or `0` if none is
    /// waiting.
    pub fn next_len(&self) -> usize {
        let n = self.pending.len();
        if n == 0 {
            0
        } else {
            self.pending[n - 1].len()
        }
    }

    /// The clauses waiting to be delivered (for debug output).
    pub fn pending(&self) -> &Vec<Vec<i32>> {
        &self.pending
    }

    /// `cb_add_external_clause_lit`: the next literal of the clause being delivered, or `0` at
    /// its end.
    pub fn next_lit(&mut self) -> (r: i32)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).queued() == old(self).queued(),
            r == 0 ==> final(self).delivered() == old(self).delivered().push(old(self).emitted())
                && final(self).emitted() == Seq::<int>::empty(),
            r != 0 ==> lit_ok(r as int) && final(self).delivered() == old(self).delivered()
                && final(self).emitted() == old(self).emitted().push(r as int),
    {
        if !self.active {
            // Start delivering the last pending clause.
            let ghost p0 = self.pending@;
            match self.pending.pop() {
                Some(c) => {
                    proof {
                        assert(p0[p0.len() - 1] == c);
                        assert(self.pending@ =~= p0.drop_last());
                        assert forall|i: int| #![trigger self.pending@[i]]
                            0 <= i < self.pending@.len() implies lits_ok(self.pending@[i]@)
                            && self.queued@.contains(clause_of(self.pending@[i]@)) by {
                            assert(self.pending@[i] == p0[i]);
                        }
                        lemma_clause_of_contains_all(c@);
                    }
                    self.source = Ghost(clause_of(c@));
                    self.current = c;
                    self.active = true;
                },
                None => {
                    return protocol_violation();
                },
            }
        }
        let ghost cur0 = self.current@;
        let ghost em0 = self.emitted@;
        match self.current.pop() {
            Some(l) => {
                proof {
                    assert(lit_ok(cur0[cur0.len() - 1] as int));
                    assert(cur0 =~= self.current@.push(l));
                    assert(clause_of(cur0) =~= clause_of(self.current@).push(l as int));
                    assert(lits_ok(self.current@)) by {
                        assert forall|i: int| #![trigger self.current@[i]]
                            0 <= i < self.current@.len() implies lit_ok(
                            self.current@[i] as int,
                        ) by {
                            assert(self.current@[i] == cur0[i]);
                        }
                    }
                }
                self.emitted = Ghost(em0.push(l as int));
                proof {
                    let src = self.source@;
                    assert forall|i: int| #![trigger src[i]] 0 <= i < src.len() implies clause_of(
                        self.current@,
                    ).contains(src[i]) || self.emitted@.contains(src[i]) by {
                        lemma_contains_drop_last_or_push(clause_of(self.current@), l as int, em0, src[i]);
                    }
                }
                l
            },
            None => {
                // The clause is complete: every literal of `source` has been emitted.
                proof {
                    assert(clause_of(cur0) =~= Seq::<int>::empty());
                    let src = self.source@;
                    assert(clause_subset(src, em0));
                    let k = choose|k: int| 0 <= k < self.queued@.len() && self.queued@[k] == src;
                    assert(clause_subset(self.queued@[k], em0));
                    assert(implied_by(self.queued@, em0));
                    lemma_db_implies_push_right(self.queued@, self.delivered@, em0);
                }
                self.active = false;
                self.delivered = Ghost(self.delivered@.push(em0));
                self.emitted = Ghost(Seq::empty());
                0
            },
        }
    }

    /// The transfer step of T-C1: if the clauses CaDiCaL received (`base` added directly, plus
    /// the delivered external clauses) are propositionally unsatisfiable, then so are `base`
    /// plus the queued clauses.
    pub proof fn lemma_unsat_transfer(&self, base: Seq<Clause>)
        requires
            self.wf(),
            prop_unsat(base + self.delivered()),
        ensures
            prop_unsat(base + self.queued()),
    {
        lemma_db_implies_append(base, self.queued@, self.delivered@);
        lemma_prop_unsat_weaken(base + self.queued@, base + self.delivered@);
    }
}

/// CaDiCaL asked for an external-clause literal although none is waiting. This breaks the
/// IPASIR-UP protocol (it asks only after `cb_has_external_clause` returned `true`).
///
/// TRUSTED (T-P1): `panic!` does not return, so `ensures false` holds vacuously.
#[verifier::external_body]
fn protocol_violation() -> (r: i32)
    ensures
        false,
{
    panic!("CaDiCaL requested an external clause literal, but no clause is queued")
}

proof fn lemma_contains_push<A>(s: Seq<A>, x: A)
    ensures
        forall|y: A| s.contains(y) ==> #[trigger] s.push(x).contains(y),
        s.push(x).contains(x),
{
    assert forall|y: A| s.contains(y) implies #[trigger] s.push(x).contains(y) by {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
        assert(s.push(x)[i] == y);
    }
    assert(s.push(x)[s.len() as int] == x);
}

proof fn lemma_db_implies_push(db1: Seq<Clause>, c: Clause, db2: Seq<Clause>)
    requires
        db_implies(db1, db2),
    ensures
        db_implies(db1.push(c), db2),
{
    assert forall|j: int| #![trigger db2[j]] 0 <= j < db2.len() implies implied_by(
        db1.push(c),
        db2[j],
    ) by {
        let k = choose|k: int| #![trigger db1[k]] 0 <= k < db1.len() && clause_subset(db1[k], db2[j]);
        assert(db1.push(c)[k] == db1[k]);
    }
}

proof fn lemma_db_implies_push_right(db1: Seq<Clause>, db2: Seq<Clause>, d: Clause)
    requires
        db_implies(db1, db2),
        implied_by(db1, d),
    ensures
        db_implies(db1, db2.push(d)),
{
    assert forall|j: int| #![trigger db2.push(d)[j]] 0 <= j < db2.push(d).len() implies implied_by(
        db1,
        db2.push(d)[j],
    ) by {
        if j < db2.len() {
            assert(db2.push(d)[j] == db2[j]);
        }
    }
}

proof fn lemma_clause_of_contains_all(c: Seq<i32>)
    ensures
        forall|i: int| #![trigger clause_of(c)[i]]
            0 <= i < clause_of(c).len() ==> clause_of(c).contains(clause_of(c)[i]),
{
    assert forall|i: int| #![trigger clause_of(c)[i]] 0 <= i < clause_of(c).len() implies clause_of(
        c,
    ).contains(clause_of(c)[i]) by {}
}

/// After moving the last element `l` of `cur.push(l)` to the end of `em`, an element of
/// either is in one of the results.
proof fn lemma_contains_drop_last_or_push(cur: Seq<int>, l: int, em: Seq<int>, x: int)
    requires
        cur.push(l).contains(x) || em.contains(x),
    ensures
        cur.contains(x) || em.push(l).contains(x),
{
    if em.contains(x) {
        let i = choose|i: int| 0 <= i < em.len() && em[i] == x;
        assert(em.push(l)[i] == x);
    } else {
        let i = choose|i: int| 0 <= i < cur.push(l).len() && cur.push(l)[i] == x;
        if i < cur.len() {
            assert(cur[i] == x);
        } else {
            assert(em.push(l)[em.len() as int] == x);
        }
    }
}

} // verus!

impl std::fmt::Debug for ClauseQueue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ClauseQueue")
            .field("pending", &self.pending)
            .field("current", &self.current)
            .field("active", &self.active)
            .finish()
    }
}
