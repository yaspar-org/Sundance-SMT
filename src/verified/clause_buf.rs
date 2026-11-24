// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! A clause buffer that remembers, per clause, whether it is proved.
//!
//! The front end (Tseitin, the side constraints of `check_for_function_bool`) produces clauses
//! before CaDiCaL exists. A [`ClauseBuf`] collects them, together with a ghost flag per clause:
//! a *proved* clause is entailed by the hypotheses `hyps()` under the ghost snapshot
//! `(sig(), lits())` of the CNF cache. With no hypotheses, entailed means valid. Unproved
//! clauses carry no claim; only the `--ddsmt` paths, outside the verified configuration, add
//! them, and the glue accepts only proved ones.
//!
//! The snapshot only needs to be *older* than the cache: `tracks(cache)` says the cache has only
//! grown since, and proved clauses stay proved when the literal map grows. The ghost state costs
//! nothing at run time; the buffer is a `Vec<Vec<i32>>`.

#[cfg(verus_only)]
use crate::verified::clause_queue::clause_of;
use crate::verified::cnf_cache::CNFCache;
#[cfg(verus_only)]
use crate::verified::cnf_cache::lit_mapped;
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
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

    /// Append a clause without a proof (the glue does not accept it).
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

    /// Append `c`, flagged as proved exactly when `pr` says so.
    fn push_flagged(&mut self, c: Vec<i32>, pr: Ghost<bool>)
        requires
            old(self).wf(),
            pr@ ==> entailed_clause(old(self).sig(), old(self).hyps(), old(self).lits(), clause_of(c@)),
        ensures
            final(self).wf(),
            final(self).extends(old(self)),
            final(self).sig() == old(self).sig(),
            final(self).hyps() == old(self).hyps(),
            final(self).lits() == old(self).lits(),
            final(self).view() == old(self).view().push(c),
            final(self).proved() == old(self).proved().push(pr@),
    {
        let _ = pr;
        let ghost c0 = c;
        self.clauses.push(c);
        self.proved = Ghost(self.proved@.push(pr@));
        proof {
            assert(self.clauses@[self.clauses@.len() - 1] == c0);
        }
    }

    /// Append the clauses of `b`, each guarded by the literal `l`, dropping the ones that the
    /// guard turns into tautologies. A proved clause stays proved: a clause with an extra
    /// literal is weaker (`lemma_entailed_weaken`).
    ///
    /// This is how a Skolemization gates the definitions of its body on the body's own literal.
    pub fn extend_guarded(&mut self, cache: &CNFCache, b: &ClauseBuf, l: i32)
        requires
            old(self).wf(),
            old(self).tracks(cache),
            b.wf(),
            b.sig() == old(self).sig(),
            b.hyps() == old(self).hyps(),
            lits_extend(b.lits(), cache.lits()),
            lit_mapped(cache.lits(), l as int),
            l > i32::MIN,
        ensures
            final(self).wf(),
            final(self).tracks(cache),
            final(self).sig() == old(self).sig(),
            final(self).hyps() == old(self).hyps(),
            final(self).lits() == cache.lits(),
            old(self).view().len() <= final(self).view().len(),
            forall|j: int| #![trigger final(self).view()[j]]
                0 <= j < old(self).view().len() ==> final(self).view()[j] == old(self).view()[j],
            forall|j: int| #![trigger final(self).proved()[j]]
                0 <= j < old(self).proved().len() ==> final(self).proved()[j] == old(self).proved()[j],
            b.proved_from(0) ==> final(self).proved_from(old(self).view().len() as int),
    {
        self.sync(cache);
        let ghost s1 = *self;
        let n = b.len();
        let mut j: usize = 0;
        while j < n
            invariant
                j <= n,
                n == b.view().len(),
                b.wf(),
                b.sig() == s1.sig(),
                b.hyps() == s1.hyps(),
                lits_extend(b.lits(), cache.lits()),
                l != 0,
                l > i32::MIN,
                lit_mapped(cache.lits(), l as int),
                s1.proved().len() == s1.view().len(),
                self.wf(),
                self.tracks(cache),
                self.sig() == s1.sig(),
                self.hyps() == s1.hyps(),
                self.lits() == cache.lits(),
                s1.view().len() <= self.view().len(),
                forall|i: int| #![trigger self.view()[i]]
                    0 <= i < s1.view().len() ==> self.view()[i] == s1.view()[i],
                forall|i: int| #![trigger self.proved()[i]]
                    0 <= i < s1.proved().len() ==> self.proved()[i] == s1.proved()[i],
                b.proved_from(0) ==> self.proved_from(s1.view().len() as int),
            decreases n - j,
        {
            let mut c = clone_clause(b.get(j));
            let ghost c0 = c@;
            let ghost pr = b.proved()[j as int];
            if guard_clause(&mut c, l) {
                proof {
                    if pr {
                        b.lemma_proved(j as int);
                        lemma_entailed_extend(
                            b.sig(),
                            b.hyps(),
                            b.lits(),
                            cache.lits(),
                            clause_of(c0),
                        );
                        assert(clause_mapped(cache.lits(), clause_of(c@))) by {
                            assert forall|i: int| #![trigger c@[i]]
                                0 <= i < c@.len() implies c@[i] != 0 && cache.lits().contains_key(
                                var_of(c@[i] as int),
                            ) by {
                                if c@[i] != l {
                                    let k = choose|k: int| 0 <= k < c0.len() && c0[k] == c@[i];
                                    assert(clause_of(c0)[k] == c0[k] as int);
                                }
                            }
                        }
                        lemma_entailed_weaken(
                            b.sig(),
                            b.hyps(),
                            cache.lits(),
                            clause_of(c0),
                            clause_of(c@),
                        );
                    }
                }
                self.push_flagged(c, Ghost(pr));
            }
            j = j + 1;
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

/// A copy of a clause.
pub fn clone_clause(src: &Vec<i32>) -> (r: Vec<i32>)
    ensures
        r@ == src@,
{
    let mut r: Vec<i32> = Vec::with_capacity(src.len());
    let mut i: usize = 0;
    while i < src.len()
        invariant
            i <= src.len(),
            r@ == src@.subrange(0, i as int),
        decreases src.len() - i,
    {
        r.push(src[i]);
        i = i + 1;
    }
    proof {
        assert(r@ =~= src@);
    }
    r
}

/// Append `l` to the clause `c`, unless `c` already contains `-l`, which would make the result
/// a tautology; the return value says whether to keep the clause. A literal already present is
/// not duplicated. This is Sundance's `push_literal_if_not_tautology`.
pub fn guard_clause(c: &mut Vec<i32>, l: i32) -> (keep: bool)
    requires
        l != 0,
        l > i32::MIN,
    ensures
        keep ==> clause_subset(clause_of(old(c)@), clause_of(final(c)@)),
        keep ==> (forall|i: int| #![trigger final(c)@[i]]
            0 <= i < final(c)@.len() ==> final(c)@[i] == l || old(c)@.contains(final(c)@[i])),
{
    let ghost c0 = c@;
    let mut has_neg = false;
    let mut has_pos = false;
    let mut i: usize = 0;
    while i < c.len()
        invariant
            i <= c.len(),
            c@ == c0,
            l != 0,
            l > i32::MIN,
            has_neg == exists|k: int| 0 <= k < i && c0[k] == -l,
            has_pos == exists|k: int| 0 <= k < i && c0[k] == l,
        decreases c.len() - i,
    {
        if c[i] == -l {
            has_neg = true;
        }
        if c[i] == l {
            has_pos = true;
        }
        i = i + 1;
    }
    if has_neg {
        return false;
    }
    if !has_pos {
        c.push(l);
    }
    proof {
        assert(clause_subset(clause_of(c0), clause_of(c@))) by {
            assert forall|k: int| #![trigger clause_of(c0)[k]]
                0 <= k < clause_of(c0).len() implies clause_of(c@).contains(clause_of(c0)[k]) by {
                assert(c@[k] == c0[k]);
                assert(clause_of(c@)[k] == c@[k] as int);
            }
        }
        assert forall|k: int| #![trigger c@[k]]
            0 <= k < c@.len() implies c@[k] == l || c0.contains(c@[k]) by {
            if k < c0.len() {
                assert(c0[k] == c@[k]);
            }
        }
    }
    true
}

/// Adding a literal to an entailed clause keeps it entailed: the clause is weaker.
pub proof fn lemma_entailed_weaken(sig: Sig, hyps: Seq<STerm>, lits: LitMap, c: Clause, d: Clause)
    requires
        entailed_clause(sig, hyps, lits, c),
        clause_mapped(lits, d),
        clause_subset(c, d),
    ensures
        entailed_clause(sig, hyps, lits, d),
{
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)]
        wf_interp(sig, I) && models(sig, I, hyps) implies clause_sat(
        induced(sig.dt, I, lits),
        d,
    ) by {
        lemma_clause_subset_sat(induced(sig.dt, I, lits), c, d);
    }
}

} // verus!
