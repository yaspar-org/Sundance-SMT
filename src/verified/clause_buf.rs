// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! A clause buffer that remembers, per clause, whether it is proved.
//!
//! The front end (Tseitin, the side constraints of `check_for_function_bool`) produces clauses
//! before CaDiCaL exists. A [`ClauseBuf`] collects them, together with a ghost flag per clause:
//! a *proved* clause is entailed by the hypotheses `hyps()` under the ghost snapshot
//! `(sig(), lits())` of the CNF cache. With no hypotheses, entailed means valid. Unproved
//! clauses (datatype axioms, until they are proved) carry no claim; the glue admits them (A2).
//!
//! The snapshot only needs to be *older* than the cache: `tracks(cache)` says the cache has only
//! grown since, and proved clauses stay proved when the literal map grows. The ghost state costs
//! nothing at run time; the buffer is a `Vec<Vec<i32>>`.

#[cfg(verus_only)]
use crate::verified::clause_queue::clause_of;
use crate::verified::cnf_cache::CNFCache;
use sundance_spec::clauses::*;
use sundance_spec::syntax::{Sig, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::tseitin::*;
use vstd::prelude::*;

verus! {

// The ghost fields are erased by `cargo build`.
#[allow(dead_code)]
pub struct ClauseBuf {
    clauses: Vec<Vec<i32>>,
    proved: Ghost<Seq<bool>>,
    sig: Ghost<Sig>,
    lits: Ghost<LitMap>,
    hyps: Ghost<Seq<STerm>>,
}

impl ClauseBuf {
    pub closed spec fn view(&self) -> Seq<Vec<i32>> {
        self.clauses@
    }

    pub closed spec fn proved(&self) -> Seq<bool> {
        self.proved@
    }

    pub closed spec fn sig(&self) -> Sig {
        self.sig@
    }

    pub closed spec fn lits(&self) -> LitMap {
        self.lits@
    }

    pub closed spec fn hyps(&self) -> Seq<STerm> {
        self.hyps@
    }

    /// Clause `j` is proved: entailed by `hyps()` under the snapshot.
    pub open spec fn proved_at(&self, j: int) -> bool {
        entailed_clause(self.sig(), self.hyps(), self.lits(), clause_of(self.view()[j]@))
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.proved().len() == self.view().len()
        &&& self.wf_proved()
    }

    pub closed spec fn wf_proved(&self) -> bool {
        forall|j: int| #![trigger self.proved@[j]]
            0 <= j < self.proved@.len() && self.proved@[j] ==> self.proved_at(j)
    }

    /// A clause flagged as proved is proved.
    pub proof fn lemma_proved(&self, j: int)
        requires
            self.wf(),
            0 <= j < self.view().len(),
            self.proved()[j],
        ensures
            self.proved_at(j),
    {
    }

    /// The snapshot is older than `cache`.
    pub open spec fn tracks(&self, cache: &CNFCache) -> bool {
        &&& cache.inv()
        &&& cache.sig() == self.sig()
        &&& lits_extend(self.lits(), cache.lits())
    }

    /// `self` is `old` plus clauses appended at the end.
    pub open spec fn extends(&self, old: &ClauseBuf) -> bool {
        &&& self.sig() == old.sig()
        &&& self.hyps() == old.hyps()
        &&& old.view().len() <= self.view().len()
        &&& old.proved().len() <= self.proved().len()
        &&& forall|j: int| #![trigger self.view()[j]]
            0 <= j < old.view().len() ==> self.view()[j] == old.view()[j]
        &&& forall|j: int| #![trigger self.proved()[j]]
            0 <= j < old.proved().len() ==> self.proved()[j] == old.proved()[j]
    }

    /// Every clause from index `k` on is proved.
    pub open spec fn proved_from(&self, k: int) -> bool {
        forall|j: int| #![trigger self.proved()[j]] k <= j < self.proved().len() ==> self.proved()[j]
    }

    /// An empty buffer whose proved clauses are valid (no hypotheses).
    pub fn new(cache: &CNFCache) -> (r: Self)
        requires
            cache.inv(),
        ensures
            r.wf(),
            r.tracks(cache),
            r.view().len() == 0,
            r.hyps() == Seq::<STerm>::empty(),
    {
        let _ = cache;
        ClauseBuf {
            clauses: Vec::new(),
            proved: Ghost(Seq::empty()),
            sig: Ghost(cache.sig()),
            lits: Ghost(cache.lits()),
            hyps: Ghost(Seq::empty()),
        }
    }

    /// An empty buffer whose proved clauses hold in every model of `hyps`.
    pub fn new_with_hyps(cache: &CNFCache, hyps: Ghost<Seq<STerm>>) -> (r: Self)
        requires
            cache.inv(),
        ensures
            r.wf(),
            r.tracks(cache),
            r.view().len() == 0,
            r.hyps() == hyps@,
    {
        let _ = cache;
        ClauseBuf {
            clauses: Vec::new(),
            proved: Ghost(Seq::empty()),
            sig: Ghost(cache.sig()),
            lits: Ghost(cache.lits()),
            hyps,
        }
    }

    /// Move the snapshot forward to `cache` (no run-time effect).
    #[inline(always)]
    pub fn sync(&mut self, cache: &CNFCache)
        requires
            old(self).wf(),
            old(self).tracks(cache),
        ensures
            final(self).wf(),
            final(self).tracks(cache),
            final(self).extends(old(self)),
            final(self).view() == old(self).view(),
            final(self).proved() == old(self).proved(),
            final(self).lits() == cache.lits(),
    {
        let _ = cache;
        let ghost lits = self.lits@;
        self.lits = Ghost(cache.lits());
        proof {
            assert forall|j: int| #![trigger self.proved@[j]]
                0 <= j < self.proved@.len() && self.proved@[j] implies self.proved_at(j) by {
                lemma_entailed_extend(self.sig@, self.hyps@, lits, cache.lits(), clause_of(self.clauses@[j]@));
            }
        }
    }

    /// Append a clause that is entailed by `hyps()` under the current cache.
    pub fn push_entailed(&mut self, cache: &CNFCache, c: Vec<i32>)
        requires
            old(self).wf(),
            old(self).tracks(cache),
            entailed_clause(cache.sig(), old(self).hyps(), cache.lits(), clause_of(c@)),
        ensures
            final(self).wf(),
            final(self).tracks(cache),
            final(self).extends(old(self)),
            final(self).view() == old(self).view().push(c),
            final(self).proved() == old(self).proved().push(true),
    {
        self.sync(cache);
        let ghost c0 = c;
        self.clauses.push(c);
        self.proved = Ghost(self.proved@.push(true));
        proof {
            assert(self.clauses@[self.clauses@.len() - 1] == c0);
        }
    }

    /// Append a clause that is valid under the current cache.
    pub fn push_valid(&mut self, cache: &CNFCache, c: Vec<i32>)
        requires
            old(self).wf(),
            old(self).tracks(cache),
            valid_clause(cache.sig(), cache.lits(), clause_of(c@)),
        ensures
            final(self).wf(),
            final(self).tracks(cache),
            final(self).extends(old(self)),
            final(self).view() == old(self).view().push(c),
            final(self).proved() == old(self).proved().push(true),
    {
        proof {
            lemma_valid_entailed(cache.sig(), self.hyps@, cache.lits(), clause_of(c@));
        }
        self.push_entailed(cache, c);
    }

    /// Append a clause without a proof (the glue admits it, A2).
    pub fn push_unproved(&mut self, c: Vec<i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).extends(old(self)),
            final(self).lits() == old(self).lits(),
            final(self).view() == old(self).view().push(c),
            final(self).proved() == old(self).proved().push(false),
    {
        self.clauses.push(c);
        self.proved = Ghost(self.proved@.push(false));
    }

    /// Append clauses without a proof, in order.
    pub fn extend_unproved(&mut self, cs: Vec<Vec<i32>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).extends(old(self)),
            final(self).lits() == old(self).lits(),
    {
        let mut cs = cs;
        let ghost n = cs@.len();
        let ghost old_len = self.clauses@.len();
        self.clauses.append(&mut cs);
        self.proved = Ghost(self.proved@ + Seq::new(n, |_j: int| false));
        proof {
            assert forall|j: int| #![trigger self.proved@[j]]
                0 <= j < self.proved@.len() && self.proved@[j] implies self.proved_at(j) by {
                assert(j < old_len);
                assert(old(self).proved@[j]);
                assert(self.clauses@[j] == old(self).clauses@[j]);
            }
        }
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self.view().len(),
    {
        self.clauses.len()
    }

    pub fn get(&self, j: usize) -> (r: &Vec<i32>)
        requires
            j < self.view().len(),
        ensures
            *r == self.view()[j as int],
    {
        &self.clauses[j]
    }

    /// The clauses, for debug output.
    pub fn clauses(&self) -> (r: &Vec<Vec<i32>>)
        ensures
            r@ == self.view(),
    {
        &self.clauses
    }

    /// The clauses, for callers that do not need the proofs.
    pub fn into_vec(self) -> (r: Vec<Vec<i32>>)
        ensures
            r@ == self.view(),
    {
        self.clauses
    }
}

} // verus!
