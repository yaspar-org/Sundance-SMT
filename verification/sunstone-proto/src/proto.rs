// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified part of the prototype: the toy glue, the push requests, the assignment mirror,
//! the propagator shell and the driver.

use crate::theory::TheoryState;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;
#[allow(unused_imports)]
use ipasir_spec::satisfiability::*;
#[allow(unused_imports)]
use ipasir_spec::satisfiability::{Assignment as SAssignment, Clause as SClause};
use sundance_smt::verified::clause_queue::ClauseQueue;
#[allow(unused_imports)]
use sundance_smt::verified::clause_queue::*;
#[allow(unused_imports)]
use sundance_spec::clauses::*;
use sundance_spec::clauses::{Assignment, Clause};
#[allow(unused_imports)]
use sunstone::incremental::*;
use sunstone::{
    CallbackResponse, CheckFoundModelOutcome, DecideResponse, ExternalClause, ExternalPropagator,
    SolveResult, Solver,
};
use vstd::prelude::*;

verus! {

// =================================================================================================
// Toy terms, literal maps and clause semantics
// =================================================================================================

/// A literal map: `lits[v]` is the uid of the term variable `v` stands for, `0` if none.
pub type ToyLits = Seq<u64>;

/// The uid of the term `true`.
pub const TRUE_UID: u64 = 1;

pub open spec fn lit_var(l: int) -> nat {
    if l >= 0 { l as nat } else { (-l) as nat }
}

pub open spec fn has(lits: ToyLits, v: nat) -> bool {
    v < lits.len() && lits[v as int] != 0
}

/// `l2` keeps every entry of `l1`.
pub open spec fn extends(l1: ToyLits, l2: ToyLits) -> bool {
    forall|v: nat| #[trigger] has(l1, v) ==> has(l2, v) && l2[v as int] == l1[v as int]
}

/// Every symbol of `s1` is one of `s2`.
pub open spec fn sig_within(s1: Seq<u64>, s2: Seq<u64>) -> bool {
    forall|x: u64| #[trigger] s1.contains(x) ==> s2.contains(x)
}

/// The toy semantics. A clause is valid when it is mapped and some positive literal stands for
/// `true` or for a symbol of the signature. Like `valid_clause`, it is monotone in the literal
/// map and the signature, and it reads the literal map only at the clause's variables.
pub open spec fn toy_valid(sig: Seq<u64>, lits: ToyLits, c: Clause) -> bool {
    &&& forall|i: int| #![trigger c[i]] 0 <= i < c.len() ==> c[i] != 0 && has(lits, lit_var(c[i]))
    &&& exists|i: int|
        #![trigger c[i]]
        0 <= i < c.len() && c[i] > 0 && (lits[lit_var(c[i]) as int] == TRUE_UID || sig.contains(
            lits[lit_var(c[i]) as int],
        ))
}

pub open spec fn db_valid(sig: Seq<u64>, lits: ToyLits, db: Seq<Clause>) -> bool {
    forall|j: int| #![trigger db[j]] 0 <= j < db.len() ==> toy_valid(sig, lits, db[j])
}

/// `l2` gives every variable of `c` the term `l1` gives it.
pub open spec fn agree_on(l1: ToyLits, l2: ToyLits, c: Clause) -> bool {
    forall|i: int|
        #![trigger c[i]]
        0 <= i < c.len() ==> has(l2, lit_var(c[i])) && l2[lit_var(c[i]) as int] == l1[lit_var(
            c[i],
        ) as int]
}

pub proof fn lemma_valid_transfer(s1: Seq<u64>, l1: ToyLits, s2: Seq<u64>, l2: ToyLits, c: Clause)
    requires
        toy_valid(s1, l1, c),
        sig_within(s1, s2),
        agree_on(l1, l2, c),
    ensures
        toy_valid(s2, l2, c),
{
    let i = choose|i: int|
        #![trigger c[i]]
        0 <= i < c.len() && c[i] > 0 && (l1[lit_var(c[i]) as int] == TRUE_UID || s1.contains(
            l1[lit_var(c[i]) as int],
        ));
    assert(c[i] > 0 && (l2[lit_var(c[i]) as int] == TRUE_UID || s2.contains(
        l2[lit_var(c[i]) as int],
    )));
}

pub proof fn lemma_db_grow(s1: Seq<u64>, l1: ToyLits, s2: Seq<u64>, l2: ToyLits, db: Seq<Clause>)
    requires
        db_valid(s1, l1, db),
        sig_within(s1, s2),
        extends(l1, l2),
    ensures
        db_valid(s2, l2, db),
{
    assert forall|j: int| #![trigger db[j]] 0 <= j < db.len() implies toy_valid(s2, l2, db[j]) by {
        let c = db[j];
        assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies has(l2, lit_var(c[i]))
            && l2[lit_var(c[i]) as int] == l1[lit_var(c[i]) as int] by {
            assert(has(l1, lit_var(c[i])));
        }
        lemma_valid_transfer(s1, l1, s2, l2, c);
    }
}

/// `c`'s literals are literals, and `u[i]` is the term `lits` gives `c[i]`'s variable.
pub open spec fn described(c: Seq<i32>, u: Seq<u64>, lits: ToyLits) -> bool {
    &&& c.len() == u.len()
    &&& lits_ok(c)
    &&& forall|i: int|
        #![trigger u[i]]
        0 <= i < c.len() ==> u[i] != 0 && has(lits, lit_var(c[i] as int)) && lits[lit_var(
            c[i] as int,
        ) as int] == u[i]
}

/// The variable of a literal that is not `i32::MIN`.
fn var_index(l: i32) -> (v: usize)
    requires
        l != i32::MIN,
    ensures
        v as nat == lit_var(l as int),
{
    if l >= 0 {
        l as usize
    } else {
        (-l) as usize
    }
}

/// Whether `x` is in `s`.
fn contains_u64(s: &Vec<u64>, x: u64) -> (r: bool)
    ensures
        r == s@.contains(x),
{
    let mut k: usize = 0;
    while k < s.len()
        invariant
            k <= s.len(),
            forall|k2: int| 0 <= k2 < k ==> s@[k2] != x,
        decreases s.len() - k,
    {
        if s[k] == x {
            return true;
        }
        k = k + 1;
    }
    false
}

/// Whether `s` is a prefix of `t`.
fn is_prefix_u64(s: &Vec<u64>, t: &Vec<u64>) -> (r: bool)
    ensures
        r ==> s@.is_prefix_of(t@),
{
    if s.len() > t.len() {
        return false;
    }
    let mut k: usize = 0;
    while k < s.len()
        invariant
            k <= s.len() <= t.len(),
            forall|k2: int| 0 <= k2 < k ==> s@[k2] == t@[k2],
        decreases s.len() - k,
    {
        if s[k] != t[k] {
            return false;
        }
        k = k + 1;
    }
    assert(s@ =~= t@.subrange(0, s@.len() as int));
    true
}

proof fn lemma_prefix_within(s: Seq<u64>, t: Seq<u64>)
    requires
        s.is_prefix_of(t),
    ensures
        sig_within(s, t),
{
    assert forall|x: u64| #[trigger] s.contains(x) implies t.contains(x) by {
        let k = choose|k: int| 0 <= k < s.len() && s[k] == x;
        assert(t[k] == s[k]);
    }
}

/// `clause_of` and Sunstone's `view_clause` are the same function.
pub proof fn lemma_views_agree(c: Seq<i32>)
    ensures
        clause_of(c) == view_clause(c),
{
    assert(clause_of(c) =~= view_clause(c));
}

// =================================================================================================
// The toy CNF cache (owned by the unverified theory; it may mutate it freely)
// =================================================================================================

pub struct ToyCache {
    uids: Vec<u64>,
    syms: Vec<u64>,
}

impl ToyCache {
    pub closed spec fn lits(&self) -> ToyLits {
        self.uids@
    }

    pub closed spec fn sig(&self) -> Seq<u64> {
        self.syms@
    }

    pub fn new(syms: Vec<u64>) -> (r: Self)
        ensures
            r.lits() == seq![0u64],
            r.sig() == syms@,
    {
        let mut uids = Vec::new();
        uids.push(0);
        ToyCache { uids, syms }
    }

    /// A fresh variable for the term `uid`, or `0` if there is none.
    pub fn new_var(&mut self, uid: u64) -> (v: i32)
        ensures
            extends(old(self).lits(), final(self).lits()),
            final(self).sig() == old(self).sig(),
            v > 0 ==> has(final(self).lits(), v as nat) && final(self).lits()[v as int] == uid,
    {
        if uid == 0 || self.uids.len() >= i32::MAX as usize {
            return 0;
        }
        let v = self.uids.len();
        self.uids.push(uid);
        proof {
            assert forall|x: nat| #[trigger] has(old(self).lits(), x) implies has(self.lits(), x)
                && self.lits()[x as int] == old(self).lits()[x as int] by {}
        }
        v as i32
    }

    pub fn add_symbol(&mut self, s: u64)
        ensures
            final(self).lits() == old(self).lits(),
            final(self).sig() == old(self).sig().push(s),
    {
        self.syms.push(s);
    }

    /// The term of variable `v`, or `0`.
    pub fn uid_of(&self, v: usize) -> (r: u64)
        ensures
            r != 0 ==> has(self.lits(), v as nat) && self.lits()[v as int] == r,
    {
        if v < self.uids.len() {
            self.uids[v]
        } else {
            0
        }
    }

    pub fn syms(&self) -> (r: &Vec<u64>)
        ensures
            r@ == self.sig(),
    {
        &self.syms
    }

    pub fn uids(&self) -> (r: &Vec<u64>)
        ensures
            r@ == self.lits(),
    {
        &self.uids
    }

    /// Describe `c` with the terms of its variables, if all of them have one.
    pub fn describe(&self, c: &Vec<i32>) -> (r: Option<Vec<u64>>)
        ensures
            r matches Some(u) ==> described(c@, u@, self.lits()),
    {
        let mut u: Vec<u64> = Vec::new();
        let mut i: usize = 0;
        while i < c.len()
            invariant
                i <= c.len(),
                u@.len() == i,
                forall|i2: int| #![trigger c@[i2]] 0 <= i2 < i ==> lit_ok(c@[i2] as int),
                forall|i2: int|
                    #![trigger u@[i2]]
                    0 <= i2 < i ==> u@[i2] != 0 && has(self.lits(), lit_var(c@[i2] as int))
                        && self.lits()[lit_var(c@[i2] as int) as int] == u@[i2],
            decreases c.len() - i,
        {
            let l = c[i];
            if l == 0 || l == i32::MIN {
                return None;
            }
            let x = self.uid_of(var_index(l));
            if x == 0 {
                return None;
            }
            u.push(x);
            i = i + 1;
        }
        Some(u)
    }
}

/// Some positive literal of `c` stands for `true` or a symbol of `sig`.
fn check_valid(sig: &Vec<u64>, extra: Option<u64>, c: &Vec<i32>, u: &Vec<u64>) -> (b: bool)
    requires
        c@.len() == u@.len(),
    ensures
        b ==> exists|i: int|
            #![trigger c@[i]]
            0 <= i < c@.len() && c@[i] > 0 && (u@[i] == TRUE_UID || sig@.contains(u@[i]) || extra
                == Some(u@[i])),
{
    let mut i: usize = 0;
    while i < c.len()
        invariant
            i <= c.len() == u.len(),
        decreases c.len() - i,
    {
        if c[i] > 0 {
            let x = u[i];
            let in_extra = match extra {
                Some(e) => e == x,
                None => false,
            };
            if x == TRUE_UID || in_extra || contains_u64(sig, x) {
                assert(c@[i as int] > 0);
                return true;
            }
        }
        i = i + 1;
    }
    false
}

/// A described clause that passes `check_valid` is valid under its own literal map.
proof fn lemma_checked_valid(sig: Seq<u64>, c: Seq<i32>, u: Seq<u64>, lits: ToyLits)
    requires
        described(c, u, lits),
        exists|i: int|
            #![trigger c[i]]
            0 <= i < c.len() && c[i] > 0 && (u[i] == TRUE_UID || sig.contains(u[i])),
    ensures
        toy_valid(sig, lits, clause_of(c)),
{
    let cl = clause_of(c);
    let i = choose|i: int|
        #![trigger c[i]]
        0 <= i < c.len() && c[i] > 0 && (u[i] == TRUE_UID || sig.contains(u[i]));
    assert(u[i] != 0);
    assert(cl[i] == c[i] as int);
    assert forall|i2: int| #![trigger cl[i2]] 0 <= i2 < cl.len() implies cl[i2] != 0 && has(
        lits,
        lit_var(cl[i2]),
    ) by {
        assert(cl[i2] == c[i2] as int);
        assert(u[i2] != 0);
        assert(lit_ok(c[i2] as int));
    }
}

// =================================================================================================
// Push requests: values the theory builds and the shell pushes. Their type invariants replace the
// "private fields, built only by verified constructors" review argument.
// =================================================================================================

/// A never-mutated request (stand-in for `Instance` / `EufConflict`): one clause, valid under
/// the literal map and signature it was built with.
pub struct ToyInstance {
    clause: Vec<i32>,
    uids: Vec<u64>,
    sig: Vec<u64>,
    lits: Ghost<ToyLits>,
}

impl ToyInstance {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        &&& described(self.clause@, self.uids@, self.lits@)
        &&& toy_valid(self.sig@, self.lits@, clause_of(self.clause@))
    }

    /// The instance for `clause`, if it is described by the cache and valid.
    pub fn new(cache: &ToyCache, clause: Vec<i32>) -> (r: Option<ToyInstance>) {
        let u = match cache.describe(&clause) {
            Some(u) => u,
            None => return None,
        };
        let sig = cache.syms().clone();
        if !check_valid(&sig, None, &clause, &u) {
            return None;
        }
        proof {
            assert(sig@ == cache.sig());
            lemma_checked_valid(sig@, clause@, u@, cache.lits());
        }
        Some(ToyInstance { clause, uids: u, sig, lits: Ghost(cache.lits()) })
    }
}

/// A never-mutated request that extends the signature (stand-in for `SkolemBatch`): a fresh
/// symbol and a clause valid under the extended signature.
pub struct ToySkolem {
    sig_before: Vec<u64>,
    sym: u64,
    clause: Vec<i32>,
    uids: Vec<u64>,
    lits: Ghost<ToyLits>,
}

impl ToySkolem {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        &&& described(self.clause@, self.uids@, self.lits@)
        &&& !self.sig_before@.contains(self.sym)
        &&& toy_valid(self.sig_before@.push(self.sym), self.lits@, clause_of(self.clause@))
    }

    /// The batch that adds `sym` to the cache's signature, with `clause`. The caller then adds
    /// `sym` to the cache, as `skolem_clauses` extends the cache's signature.
    pub fn new(cache: &ToyCache, sym: u64, clause: Vec<i32>) -> (r: Option<ToySkolem>) {
        let sig_before = cache.syms().clone();
        if contains_u64(&sig_before, sym) {
            return None;
        }
        let u = match cache.describe(&clause) {
            Some(u) => u,
            None => return None,
        };
        if !check_valid(&sig_before, Some(sym), &clause, &u) {
            return None;
        }
        proof {
            let s2 = sig_before@.push(sym);
            assert(s2[s2.len() - 1] == sym);
            assert forall|x: u64| #[trigger] sig_before@.contains(x) implies s2.contains(x) by {
                let k = choose|k: int| 0 <= k < sig_before@.len() && sig_before@[k] == x;
                assert(s2[k] == x);
            }
            lemma_checked_valid(s2, clause@, u@, cache.lits());
        }
        Some(ToySkolem { sig_before, sym, clause, uids: u, lits: Ghost(cache.lits()) })
    }
}

/// A mutated request (stand-in for `ClauseBuf`): clauses are added one at a time, each valid
/// under the literal map it was described with.
pub struct ToyBuf {
    clauses: Vec<Vec<i32>>,
    uids: Vec<Vec<u64>>,
    sig: Vec<u64>,
    lits: Ghost<Seq<ToyLits>>,
}

impl ToyBuf {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        &&& self.clauses@.len() == self.uids@.len()
        &&& self.clauses@.len() == self.lits@.len()
        &&& forall|j: int|
            #![trigger self.clauses@[j]]
            0 <= j < self.clauses@.len() ==> described(
                self.clauses@[j]@,
                self.uids@[j]@,
                self.lits@[j],
            ) && toy_valid(self.sig@, self.lits@[j], clause_of(self.clauses@[j]@))
    }

    pub fn new(cache: &ToyCache) -> (r: ToyBuf) {
        ToyBuf {
            clauses: Vec::new(),
            uids: Vec::new(),
            sig: cache.syms().clone(),
            lits: Ghost(Seq::empty()),
        }
    }

    pub fn len(&self) -> usize {
        self.clauses.len()
    }

    /// Add `clause` if the cache describes it and it is valid. Adding mutates a type-invariant
    /// value, so the buffer is swapped out first: `Vec::push` may unwind, and Verus rejects a
    /// `&mut` borrow of a field of a type-invariant value across such a call.
    pub fn add(&mut self, cache: &ToyCache, clause: Vec<i32>) -> (added: bool) {
        let u = match cache.describe(&clause) {
            Some(u) => u,
            None => return false,
        };
        let mut taken = ToyBuf {
            clauses: Vec::new(),
            uids: Vec::new(),
            sig: Vec::new(),
            lits: Ghost(Seq::empty()),
        };
        core::mem::swap(self, &mut taken);
        proof {
            use_type_invariant(&taken);
        }
        let ToyBuf { mut clauses, mut uids, sig, lits } = taken;
        if !check_valid(&sig, None, &clause, &u) {
            *self = ToyBuf { clauses, uids, sig, lits };
            return false;
        }
        proof {
            lemma_checked_valid(sig@, clause@, u@, cache.lits());
        }
        let ghost c0 = clauses@;
        let ghost u0 = uids@;
        clauses.push(clause);
        uids.push(u);
        let ghost l2 = lits@.push(cache.lits());
        proof {
            assert forall|j: int| #![trigger clauses@[j]] 0 <= j < clauses@.len() implies described(
                clauses@[j]@,
                uids@[j]@,
                l2[j],
            ) && toy_valid(sig@, l2[j], clause_of(clauses@[j]@)) by {
                if j < c0.len() {
                    assert(clauses@[j] == c0[j]);
                    assert(uids@[j] == u0[j]);
                }
            }
        }
        *self = ToyBuf { clauses, uids, sig, lits: Ghost(l2) };
        true
    }
}

pub enum Request {
    Instance(ToyInstance),
    Buffered(ToyBuf),
    Skolem(ToySkolem),
    Observe(i32),
}

// =================================================================================================
// The toy glue: Sundance's real `ClauseQueue`, plus exec mirrors of the literal map and the
// signature. Pushes check a request against the mirrors at run time instead of requiring
// `tracks(cache)`.
// =================================================================================================

pub struct ToyGlue {
    queue: ClauseQueue,
    /// The literal map: `uids[v]` is the term of variable `v`, `0` if none.
    uids: Vec<u64>,
    /// The signature: the input symbols, then the Skolem symbols.
    syms: Vec<u64>,
    sig0: Ghost<Seq<u64>>,
    inputs: Ghost<Seq<u64>>,
    base: Ghost<Seq<Clause>>,
}

impl ToyGlue {
    pub closed spec fn queue(&self) -> ClauseQueue {
        self.queue
    }

    pub closed spec fn lits(&self) -> ToyLits {
        self.uids@
    }

    pub closed spec fn sig(&self) -> Seq<u64> {
        self.syms@
    }

    pub closed spec fn sig0(&self) -> Seq<u64> {
        self.sig0@
    }

    pub closed spec fn inputs(&self) -> Seq<u64> {
        self.inputs@
    }

    pub closed spec fn base(&self) -> Seq<Clause> {
        self.base@
    }

    /// The glue invariant (stand-in for `Glue::inv`): the queue is well formed, every queued
    /// clause is valid, and the signature extends the input signature.
    pub closed spec fn inv(&self) -> bool {
        &&& self.queue.wf()
        &&& db_valid(self.syms@, self.uids@, self.queue.queued())
        &&& self.sig0@.is_prefix_of(self.syms@)
    }

    /// Fixed part of the state, as `Glue::same_top` plus `base`.
    pub open spec fn same_frame(&self, other: ToyGlue) -> bool {
        &&& self.sig0() == other.sig0()
        &&& self.inputs() == other.inputs()
        &&& self.base() == other.base()
    }

    pub fn new(cache: &ToyCache, inputs: Ghost<Seq<u64>>) -> (r: Self)
        ensures
            r.inv(),
            r.sig0() == cache.sig(),
            r.inputs() == inputs@,
            r.base() == Seq::<Clause>::empty(),
            r.queue().queued() == Seq::<Clause>::empty(),
            r.queue().delivered() == Seq::<Clause>::empty(),
            r.queue().emitted() == Seq::<int>::empty(),
    {
        let syms = cache.syms().clone();
        let g = ToyGlue {
            queue: ClauseQueue::new(),
            uids: cache.uids().clone(),
            syms,
            sig0: Ghost(cache.sig()),
            inputs,
            base: Ghost(Seq::empty()),
        };
        proof {
            assert(g.sig0@ =~= g.syms@.subrange(0, g.sig0@.len() as int));
        }
        g
    }

    /// Record a clause given to the SAT solver directly.
    pub fn add_base(&mut self, c: Ghost<Clause>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).base() == old(self).base().push(c@),
            final(self).sig0() == old(self).sig0(),
            final(self).inputs() == old(self).inputs(),
            final(self).queue() == old(self).queue(),
    {
        self.base = Ghost(self.base@.push(c@));
    }

    /// Queue the described clause `c` if its terms agree with the literal map and its signature
    /// is a prefix of the glue's. The checks are O(|c| + |s|). On a mismatch nothing is queued.
    pub fn push_checked(&mut self, c: &Vec<i32>, u: &Vec<u64>, s: &Vec<u64>, l: Ghost<ToyLits>) -> (ok: bool)
        requires
            old(self).inv(),
            described(c@, u@, l@),
            toy_valid(s@, l@, clause_of(c@)),
        ensures
            final(self).inv(),
            final(self).same_frame(*old(self)),
            final(self).queue().delivered() == old(self).queue().delivered(),
            final(self).queue().emitted() == old(self).queue().emitted(),
            ok ==> final(self).queue().queued() == old(self).queue().queued().push(clause_of(c@)),
            !ok ==> final(self).queue().queued() == old(self).queue().queued(),
    {
        if !is_prefix_u64(s, &self.syms) {
            return false;
        }
        let ghost l0 = self.uids@;
        let ghost q0 = self.queue.queued();
        let mut ok = true;
        let mut i: usize = 0;
        while i < c.len() && ok
            invariant
                i <= c.len(),
                described(c@, u@, l@),
                self.queue == old(self).queue,
                self.syms == old(self).syms,
                self.same_frame(*old(self)),
                extends(l0, self.uids@),
                ok ==> forall|i2: int|
                    #![trigger c@[i2]]
                    0 <= i2 < i ==> has(self.uids@, lit_var(c@[i2] as int)) && self.uids@[lit_var(
                        c@[i2] as int,
                    ) as int] == u@[i2],
            decreases c.len() - i,
        {
            let x = c[i];
            assert(lit_ok(c@[i as int] as int));
            let v = var_index(x);
            let ghost lb = self.uids@;
            if v < self.uids.len() {
                if self.uids[v] != 0 {
                    if self.uids[v] != u[i] {
                        ok = false;
                    }
                } else {
                    self.uids.set(v, u[i]);
                }
            } else {
                while self.uids.len() < v
                    invariant
                        self.uids@.len() <= v,
                        forall|k: int| 0 <= k < lb.len() ==> self.uids@[k] == lb[k],
                        forall|k: int| lb.len() <= k < self.uids@.len() ==> self.uids@[k] == 0,
                        self.uids@.len() >= lb.len(),
                        self.queue == old(self).queue,
                        self.syms == old(self).syms,
                        self.same_frame(*old(self)),
                    decreases v - self.uids@.len(),
                {
                    self.uids.push(0);
                }
                self.uids.push(u[i]);
            }
            proof {
                assert forall|w: nat| #[trigger] has(lb, w) implies has(self.uids@, w)
                    && self.uids@[w as int] == lb[w as int] by {}
                assert(u@[i as int] != 0);
                if ok {
                    assert(has(self.uids@, v as nat) && self.uids@[v as int] == u@[i as int]);
                    assert forall|i2: int| #![trigger c@[i2]] 0 <= i2 < i + 1 implies has(
                        self.uids@,
                        lit_var(c@[i2] as int),
                    ) && self.uids@[lit_var(c@[i2] as int) as int] == u@[i2] by {
                        if i2 < i {
                            assert(has(lb, lit_var(c@[i2] as int)));
                        } else {
                            assert(c@[i2] == x);
                        }
                    }
                }
            }
            i = i + 1;
        }
        proof {
            lemma_prefix_within(old(self).syms@, self.syms@);
            lemma_db_grow(old(self).syms@, l0, self.syms@, self.uids@, q0);
        }
        if !ok {
            return false;
        }
        proof {
            let cl = clause_of(c@);
            assert forall|i2: int| #![trigger cl[i2]] 0 <= i2 < cl.len() implies has(
                self.uids@,
                lit_var(cl[i2]),
            ) && self.uids@[lit_var(cl[i2]) as int] == l@[lit_var(cl[i2]) as int] by {
                assert(cl[i2] == c@[i2] as int);
                assert(c@[i2] == c@[i2]);
            }
            assert(s@.is_prefix_of(self.syms@));
            lemma_prefix_within(s@, self.syms@);
            lemma_valid_transfer(s@, l@, self.syms@, self.uids@, cl);
        }
        let ghost qa = self.queue.queued();
        self.queue.push(c.clone());
        proof {
            assert(self.queue.queued() == qa.push(clause_of(c@)));
            let db = self.queue.queued();
            assert forall|j: int| #![trigger db[j]] 0 <= j < db.len() implies toy_valid(
                self.syms@,
                self.uids@,
                db[j],
            ) by {
                if j < qa.len() {
                    assert(db[j] == qa[j]);
                }
            }
        }
        true
    }

    /// Apply a Skolem batch: its signature must be the glue's, and its symbol fresh.
    fn push_skolem(&mut self, k: &ToySkolem) -> (ok: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_frame(*old(self)),
            final(self).queue().delivered() == old(self).queue().delivered(),
            final(self).queue().emitted() == old(self).queue().emitted(),
            final(self).queue().queued() == old(self).queue().queued() || final(self).queue().queued()
                == old(self).queue().queued().push(clause_of(k.clause@)),
    {
        proof {
            use_type_invariant(k);
        }
        if k.sig_before.len() != self.syms.len() || !is_prefix_u64(&k.sig_before, &self.syms) {
            return false;
        }
        if contains_u64(&self.syms, k.sym) {
            return false;
        }
        proof {
            assert(k.sig_before@ =~= self.syms@);
        }
        let ghost s0 = self.syms@;
        let ghost q0 = self.queue.queued();
        self.syms.push(k.sym);
        proof {
            assert(self.syms@ == k.sig_before@.push(k.sym));
            assert forall|x: u64| #[trigger] s0.contains(x) implies self.syms@.contains(x) by {
                let j = choose|j: int| 0 <= j < s0.len() && s0[j] == x;
                assert(self.syms@[j] == x);
            }
            lemma_db_grow(s0, self.uids@, self.syms@, self.uids@, q0);
            assert(self.sig0@ =~= self.syms@.subrange(0, self.sig0@.len() as int)) by {
                assert(old(self).sig0@ =~= s0.subrange(0, self.sig0@.len() as int));
            }
        }
        let syms_now = self.syms.clone();
        proof {
            assert(syms_now@ == k.sig_before@.push(k.sym));
        }
        self.push_checked(&k.clause, &k.uids, &syms_now, k.lits);
        true
    }

    pub fn is_empty(&self) -> (r: bool)
        ensures
            r == self.queue().idle(),
    {
        self.queue.is_empty()
    }

    /// The next literal of the clause being delivered, or `0` at its end.
    pub fn next_lit(&mut self) -> (r: i32)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_frame(*old(self)),
            final(self).queue().queued() == old(self).queue().queued(),
            r == 0 ==> final(self).queue().delivered() == old(self).queue().delivered().push(
                old(self).queue().emitted(),
            ) && final(self).queue().emitted() == Seq::<int>::empty(),
            r != 0 ==> lit_ok(r as int) && final(self).queue().delivered() == old(
                self,
            ).queue().delivered() && final(self).queue().emitted() == old(
                self,
            ).queue().emitted().push(r as int),
    {
        self.queue.next_lit()
    }

    /// The transfer step: if the clauses the SAT solver received are unsatisfiable, so are the
    /// base clauses plus the queued ones.
    pub proof fn lemma_unsat(&self)
        requires
            self.inv(),
            prop_unsat(self.base() + self.queue().delivered()),
        ensures
            prop_unsat(self.base() + self.queue().queued()),
    {
        self.queue.lemma_unsat_transfer(self.base@);
    }
}

// =================================================================================================
// The assignment mirror: what decides whether a proposed decision is allowed (P3)
// =================================================================================================

/// `values[v]`: `(level + 1) * sign` of the literal of `v` on the trail, `0` if unassigned.
/// The same encoding as `CustomExternalPropagator::assignments`.
pub struct Mirror {
    level: usize,
    values: Vec<i32>,
    observed: Vec<bool>,
}

pub open spec fn signed_level(k: int, l: i32) -> int {
    if l > 0 {
        k + 1
    } else {
        -(k + 1)
    }
}

pub open spec fn svar(l: i32) -> int {
    ipasir_spec::satisfiability::var_of(l as int)
}

pub proof fn lemma_levels_nonempty(n: Seq<Notification>)
    ensures
        view_levels(n).len() >= 1,
    decreases n.len(),
{
    if n.len() > 0 {
        lemma_levels_nonempty(n.drop_last());
    }
}

impl Mirror {
    pub closed spec fn inv(&self, n: Seq<Notification>, obs: ISet<int>) -> bool {
        let lv = view_levels(n);
        &&& self.values@.len() == self.observed@.len()
        &&& self.values@.len() >= 1
        &&& forall|v: int| #[trigger] obs.contains(v) <==> (0 < v < self.observed@.len() && self.observed@[v])
        &&& self.level as int == lv.len() - 1
        &&& self.level < i32::MAX as usize
        &&& forall|k: int, i: int|
            #![trigger lv[k][i]]
            0 <= k < lv.len() && 0 <= i < lv[k].len() ==> is_lit(lv[k][i]) && 0 < svar(lv[k][i])
                < self.values@.len() && self.values@[svar(lv[k][i])] as int == signed_level(
                k,
                lv[k][i],
            )
    }

    pub fn new() -> (m: Mirror)
        ensures
            m.inv(Seq::empty(), ISet::empty()),
    {
        let mut values = Vec::new();
        values.push(0);
        let mut observed = Vec::new();
        observed.push(false);
        let m = Mirror { level: 0, values, observed };
        proof {
            let lv = view_levels(Seq::<Notification>::empty());
            assert(lv == seq![Seq::<i32>::empty()]);
        }
        m
    }

    /// The value of variable `v` (for the theory).
    pub fn value(&self, v: usize) -> i32 {
        if v < self.values.len() {
            self.values[v]
        } else {
            0
        }
    }

    /// Mark `var` observed. Returns whether it was not observed before.
    pub fn observe(&mut self, var: i32, n: Ghost<Seq<Notification>>, obs: Ghost<ISet<int>>) -> (newly: bool)
        requires
            old(self).inv(n@, obs@),
            var > 0,
        ensures
            final(self).inv(n@, obs@.insert(var as int)),
            newly == !obs@.contains(var as int),
    {
        let v = var as usize;
        let ghost v0 = self.values@;
        let ghost o0 = self.observed@;
        while self.values.len() <= v
            invariant
                self.values@.len() == self.observed@.len(),
                self.values@.len() >= v0.len(),
                v0.len() == o0.len(),
                forall|k: int| 0 <= k < v0.len() ==> self.values@[k] == v0[k] && self.observed@[k] == o0[k],
                forall|k: int| v0.len() <= k < self.values@.len() ==> !self.observed@[k],
                self.level == old(self).level,
            decreases v + 1 - self.values@.len(),
        {
            self.values.push(0);
            self.observed.push(false);
        }
        let newly = !self.observed[v];
        self.observed.set(v, true);
        proof {
            let lv = view_levels(n@);
            assert(old(self).inv(n@, obs@));
            assert forall|k: int, i: int|
                #![trigger lv[k][i]]
                0 <= k < lv.len() && 0 <= i < lv[k].len() implies is_lit(lv[k][i]) && 0 < svar(lv[k][i])
                < self.values@.len() && self.values@[svar(lv[k][i])] as int == signed_level(k, lv[k][i]) by {
                assert(self.values@[svar(lv[k][i])] == v0[svar(lv[k][i])]);
            }
            assert forall|w: int| #[trigger] obs@.insert(var as int).contains(w) <==> (0 < w
                < self.observed@.len() && self.observed@[w]) by {
                if 0 <= w < v0.len() && w != v {
                    assert(self.observed@[w] == o0[w]);
                }
            }
            if obs@.contains(var as int) {
                assert(var < o0.len() && o0[var as int]);
            }
        }
        newly
    }

    /// `Assigned { lits }`.
    pub fn assign(&mut self, lits: &[i32], n: Ghost<Seq<Notification>>, obs: Ghost<ISet<int>>)
        requires
            old(self).inv(n@, obs@),
            lits_unassigned(n@, lits@),
            forall|i: int| 0 <= i < lits@.len() ==> obs@.contains(svar(#[trigger] lits@[i])),
        ensures
            final(self).inv(n@.push(Notification::Assigned { lits: lits@ }), obs@),
    {
        let ghost lv = view_levels(n@);
        let ghost n2 = n@.push(Notification::Assigned { lits: lits@ });
        let ghost last = lv.len() - 1;
        proof {
            lemma_levels_nonempty(n@);
            assert(n2.drop_last() =~= n@);
            assert(view_levels(n2) == lv.update(last, lv[last] + lits@));
        }
        let bound = (self.level + 1) as i32;
        let mut j: usize = 0;
        while j < lits.len()
            invariant
                j <= lits@.len(),
                self.inv_frame(old(self)),
                self.level == old(self).level,
                bound as int == self.level + 1,
                last == self.level as int,
                lv == view_levels(n@),
                old(self).inv(n@, obs@),
                lits_unassigned(n@, lits@),
                forall|i: int| 0 <= i < lits@.len() ==> obs@.contains(svar(#[trigger] lits@[i])),
                forall|k: int, i: int|
                    #![trigger lv[k][i]]
                    0 <= k < lv.len() && 0 <= i < lv[k].len() ==> self.values@[svar(lv[k][i])] as int
                        == signed_level(k, lv[k][i]),
                forall|j2: int|
                    #![trigger lits@[j2]]
                    0 <= j2 < j ==> self.values@[svar(lits@[j2])] as int == signed_level(last, lits@[j2]),
            decreases lits@.len() - j,
        {
            let l = lits[j];
            proof {
                assert(obs@.contains(svar(lits@[j as int])));
                assert(is_lit(lits@[j as int]));
            }
            let v = var_index(l);
            let val = if l > 0 { bound } else { -bound };
            let ghost vals0 = self.values@;
            self.values.set(v, val);
            proof {
                assert forall|k: int, i: int|
                    #![trigger lv[k][i]]
                    0 <= k < lv.len() && 0 <= i < lv[k].len() implies self.values@[svar(lv[k][i])] as int
                    == signed_level(k, lv[k][i]) by {
                    if svar(lv[k][i]) == v as int {
                        assert(lv[k].contains(lv[k][i]));
                        assert(lit_notified(n@, lv[k][i]));
                        assert(var_notified(n@, svar(lits@[j as int])));
                    }
                }
                assert forall|j2: int| #![trigger lits@[j2]] 0 <= j2 < j + 1 implies self.values@[svar(
                    lits@[j2],
                )] as int == signed_level(last, lits@[j2]) by {
                    if j2 < j {
                        assert(svar(lits@[j2]) != svar(lits@[j as int]));
                    }
                }
            }
            j = j + 1;
        }
        proof {
            let lv2 = view_levels(n2);
            assert forall|k: int, i: int|
                #![trigger lv2[k][i]]
                0 <= k < lv2.len() && 0 <= i < lv2[k].len() implies is_lit(lv2[k][i]) && 0 < svar(lv2[k][i])
                < self.values@.len() && self.values@[svar(lv2[k][i])] as int == signed_level(k, lv2[k][i]) by {
                if k < last {
                    assert(lv2[k] == lv[k]);
                } else if i < lv[last].len() {
                    assert(lv2[k][i] == lv[last][i]);
                } else {
                    let j2 = i - lv[last].len();
                    assert(lv2[k][i] == lits@[j2]);
                    assert(obs@.contains(svar(lits@[j2])));
                    assert(is_lit(lits@[j2]));
                }
            }
        }
    }

    /// The fixed part of the mirror across `assign`: lengths and the observed flags.
    pub closed spec fn inv_frame(&self, old: &Mirror) -> bool {
        &&& self.values@.len() == old.values@.len()
        &&& self.observed@ == old.observed@
    }

    /// `NewLevel`. Fails (and the shell gives up) only if the level would overflow `i32`.
    pub fn new_level(&mut self, n: Ghost<Seq<Notification>>, obs: Ghost<ISet<int>>) -> (ok: bool)
        requires
            old(self).inv(n@, obs@),
        ensures
            ok ==> final(self).inv(n@.push(Notification::NewLevel), obs@),
    {
        if self.level + 1 >= i32::MAX as usize {
            return false;
        }
        self.level = self.level + 1;
        proof {
            let n2 = n@.push(Notification::NewLevel);
            assert(n2.drop_last() =~= n@);
            let lv = view_levels(n@);
            let lv2 = view_levels(n2);
            assert(lv2 == lv.push(Seq::<i32>::empty()));
            assert forall|k: int, i: int|
                #![trigger lv2[k][i]]
                0 <= k < lv2.len() && 0 <= i < lv2[k].len() implies is_lit(lv2[k][i]) && 0 < svar(lv2[k][i])
                < self.values@.len() && self.values@[svar(lv2[k][i])] as int == signed_level(k, lv2[k][i]) by {
                assert(k < lv.len());
                assert(lv2[k] == lv[k]);
            }
        }
        true
    }

    /// `Backtrack { level }`: unassign every variable above `level`. The same full scan as
    /// `CustomExternalPropagator::notify_backtrack`.
    pub fn backtrack(&mut self, level: usize, n: Ghost<Seq<Notification>>, obs: Ghost<ISet<int>>)
        requires
            old(self).inv(n@, obs@),
            level < view_levels(n@).len() - 1,
        ensures
            final(self).inv(n@.push(Notification::Backtrack { level: level as int }), obs@),
    {
        let ghost lv = view_levels(n@);
        let ghost n2 = n@.push(Notification::Backtrack { level: level as int });
        proof {
            assert(n2.drop_last() =~= n@);
            assert(view_levels(n2) == lv.take(level + 1));
        }
        let bound = (level + 1) as i32;
        let mut x: usize = 1;
        while x < self.values.len()
            invariant
                1 <= x <= self.values@.len(),
                self.inv_frame(old(self)),
                self.level == old(self).level,
                bound as int == level + 1,
                level < lv.len() - 1,
                lv == view_levels(n@),
                old(self).inv(n@, obs@),
                forall|k: int, i: int|
                    #![trigger lv[k][i]]
                    0 <= k <= level && 0 <= i < lv[k].len() ==> self.values@[svar(lv[k][i])] as int
                        == signed_level(k, lv[k][i]),
            decreases self.values@.len() - x,
        {
            let w = self.values[x];
            if w > bound || w < -bound {
                self.values.set(x, 0);
            }
            proof {
                assert forall|k: int, i: int|
                    #![trigger lv[k][i]]
                    0 <= k <= level && 0 <= i < lv[k].len() implies self.values@[svar(lv[k][i])] as int
                    == signed_level(k, lv[k][i]) by {}
            }
            x = x + 1;
        }
        self.level = level;
        proof {
            let lv2 = view_levels(n2);
            assert forall|k: int, i: int|
                #![trigger lv2[k][i]]
                0 <= k < lv2.len() && 0 <= i < lv2[k].len() implies is_lit(lv2[k][i]) && 0 < svar(lv2[k][i])
                < self.values@.len() && self.values@[svar(lv2[k][i])] as int == signed_level(k, lv2[k][i]) by {
                assert(lv2[k] == lv[k]);
            }
        }
    }

    /// Whether the theory may decide `l`: an observed, unassigned literal.
    pub fn may_decide(&self, l: i32, n: Ghost<Seq<Notification>>, obs: Ghost<ISet<int>>) -> (b: bool)
        requires
            self.inv(n@, obs@),
        ensures
            b ==> is_lit(l) && obs@.contains(svar(l)) && !var_notified(n@, svar(l)),
    {
        if l == 0 || l == i32::MIN {
            return false;
        }
        let v = var_index(l);
        if v >= self.values.len() || !self.observed[v] || self.values[v] != 0 {
            return false;
        }
        proof {
            let lv = view_levels(n@);
            if var_notified(n@, svar(l)) {
                let l2 = choose|l2: i32| #[trigger] lit_notified(n@, l2) && svar(l2) == svar(l);
                let k = choose|k: int| 0 <= k < lv.len() && #[trigger] lv[k].contains(l2);
                let i = choose|i: int| 0 <= i < lv[k].len() && lv[k][i] == l2;
                assert(self.values@[svar(lv[k][i])] as int == signed_level(k, lv[k][i]));
            }
        }
        true
    }
}

// =================================================================================================
// The unverified theory. These hooks claim nothing: the shell trusts no property of their results
// beyond the type invariants of the requests.
// =================================================================================================

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTheoryState(TheoryState);

#[verifier::external_body]
fn theory_assignment(th: &mut TheoryState, glue: &ToyGlue, mirror: &Mirror, lits: &[i32]) -> Vec<Request> {
    th.on_assignment(glue, mirror, lits)
}

#[verifier::external_body]
fn theory_new_level(th: &mut TheoryState, glue: &ToyGlue, mirror: &Mirror) -> Vec<Request> {
    th.on_new_level(glue, mirror)
}

#[verifier::external_body]
fn theory_backtrack(th: &mut TheoryState, glue: &ToyGlue, mirror: &Mirror, level: usize) -> Vec<Request> {
    th.on_backtrack(glue, mirror, level)
}

#[verifier::external_body]
fn theory_check_model(th: &mut TheoryState, glue: &ToyGlue, mirror: &Mirror, model: &[i32]) -> (bool, Vec<Request>) {
    th.on_check_model(glue, mirror, model)
}

#[verifier::external_body]
fn theory_decide(th: &mut TheoryState, glue: &ToyGlue, mirror: &Mirror) -> (i32, Vec<Request>) {
    th.on_decide(glue, mirror)
}

// =================================================================================================
// The shell
// =================================================================================================

/// The snapshot that P2's frame is about.
pub ghost struct Frame {
    pub sig0: Seq<u64>,
    pub inputs: Seq<u64>,
    pub base_len: nat,
}

/// The frame as one clause: `[|sig0|] ++ sig0 ++ [base_len] ++ inputs`. It is the first entry of
/// the shell's `external_clauses_added()`, which Sunstone's `solve` only ever extends
/// (`added_grew`), so it carries the frame through Sunstone. It is never given to Sunstone as a
/// clause: `returned_since` skips everything the propagator had added before `solve`.
pub open spec fn frame_clause(f: Frame) -> Clause {
    seq![f.sig0.len() as int] + f.sig0.map_values(|x: u64| x as int) + seq![f.base_len as int]
        + f.inputs.map_values(|x: u64| x as int)
}

pub proof fn lemma_frame_clause_injective(f1: Frame, f2: Frame)
    requires
        frame_clause(f1) == frame_clause(f2),
    ensures
        f1 == f2,
{
    let c = frame_clause(f1);
    let n1 = f1.sig0.len() as int;
    let n2 = f2.sig0.len() as int;
    assert(c[0] == n1);
    assert(frame_clause(f2)[0] == n2);
    let n = n1;
    assert forall|k: int| 0 <= k < n implies f1.sig0[k] == f2.sig0[k] by {
        assert(c[1 + k] == f1.sig0[k] as int);
        assert(frame_clause(f2)[1 + k] == f2.sig0[k] as int);
    }
    assert(f1.sig0 =~= f2.sig0);
    assert(c[1 + n] == f1.base_len as int);
    assert(frame_clause(f2)[1 + n] == f2.base_len as int);
    assert(c.len() == 2 + n + f1.inputs.len());
    assert(frame_clause(f2).len() == 2 + n + f2.inputs.len());
    assert(f1.inputs.len() == f2.inputs.len());
    assert forall|k: int| 0 <= k < f1.inputs.len() implies f1.inputs[k] == f2.inputs[k] by {
        assert(c[2 + n + k] == f1.inputs[k] as int);
        assert(frame_clause(f2)[2 + n + k] == f2.inputs[k] as int);
    }
    assert(f1.inputs =~= f2.inputs);
}

pub open spec fn frame_of(g: ToyGlue) -> Frame {
    Frame { sig0: g.sig0(), inputs: g.inputs(), base_len: g.base().len() }
}

/// What the shell reports as added before any callback: the frame clause, then the base.
pub open spec fn initial_added(f: Frame, base: Seq<Clause>) -> Seq<(SClause, bool)> {
    seq![(frame_clause(f), false)] + base.map_values(|c: Clause| (c, false))
}

pub struct Live {
    pub glue: ToyGlue,
    pub theory: TheoryState,
    pub mirror: Mirror,
    /// A run-time check failed and a request was dropped: never answer `sat`.
    pub poisoned: bool,
}

/// The live state is consistent with the shell's ghost state.
pub open spec fn live_ok(
    l: Live,
    f: Frame,
    n: Seq<Notification>,
    obs: ISet<int>,
    added: Seq<(SClause, bool)>,
) -> bool {
    &&& l.glue.inv()
    &&& l.glue.sig0() == f.sig0
    &&& l.glue.inputs() == f.inputs
    &&& l.glue.base().len() == f.base_len
    &&& l.glue.queue().emitted() == Seq::<int>::empty()
    &&& returned_clauses(added) == seq![frame_clause(f)] + l.glue.base() + l.glue.queue().delivered()
    &&& l.mirror.inv(n, obs)
}

pub struct Shell {
    live: Option<Box<Live>>,
    frame: Ghost<Frame>,
    notifs: Ghost<Seq<Notification>>,
    observed: Ghost<ISet<int>>,
    added: Ghost<Seq<(SClause, bool)>>,
    accepted: Ghost<Option<Seq<i32>>>,
}

/// `returned_clauses` distributes over `+`.
pub proof fn lemma_returned_append(a: Seq<(SClause, bool)>, b: Seq<(SClause, bool)>)
    ensures
        returned_clauses(a + b) == returned_clauses(a) + returned_clauses(b),
{
    assert(returned_clauses(a + b) =~= returned_clauses(a) + returned_clauses(b));
}

/// One callback's step of the `returned_clauses` equation of `live_ok`.
pub proof fn lemma_added_step(
    added: Seq<(SClause, bool)>,
    new: Seq<(SClause, bool)>,
    pre: Seq<Clause>,
    d0: Seq<Clause>,
)
    requires
        returned_clauses(added) == pre + d0,
    ensures
        returned_clauses(added + new) == pre + (d0 + returned_clauses(new)),
{
    lemma_returned_append(added, new);
    assert((pre + d0) + returned_clauses(new) =~= pre + (d0 + returned_clauses(new)));
}

/// The clauses of a response, as delivered.
pub open spec fn response_clauses(cs: Seq<ExternalClause>) -> Seq<Clause> {
    cs.map_values(|c: ExternalClause| view_clause(c.lits@))
}

impl Shell {
    #[verifier::type_invariant]
    closed spec fn shell_inv(&self) -> bool {
        match self.live {
            None => true,
            Some(l) => live_ok(*l, self.frame@, self.notifs@, self.observed@, self.added@),
        }
    }

    pub closed spec fn frame(&self) -> Frame {
        self.frame@
    }

    pub closed spec fn is_live(&self) -> bool {
        self.live is Some
    }

    /// The shell over `glue`, with nothing notified, observed or delivered yet.
    pub fn new(glue: ToyGlue, theory: TheoryState) -> (s: Shell)
        requires
            glue.inv(),
            glue.queue().delivered() == Seq::<Clause>::empty(),
            glue.queue().emitted() == Seq::<int>::empty(),
        ensures
            s.notifications_received() == Seq::<Notification>::empty(),
            s.observed_variables() == ISet::<int>::empty(),
            s.external_clauses_added() == initial_added(frame_of(glue), glue.base()),
            s.frame() == frame_of(glue),
    {
        let ghost f = frame_of(glue);
        let ghost base = glue.base();
        let ghost added = initial_added(f, base);
        proof {
            lemma_returned_append(seq![(frame_clause(f), false)], base.map_values(|c: Clause| (c, false)));
            assert(returned_clauses(seq![(frame_clause(f), false)]) =~= seq![frame_clause(f)]);
            assert(returned_clauses(base.map_values(|c: Clause| (c, false))) =~= base);
            assert(seq![frame_clause(f)] + base =~= seq![frame_clause(f)] + base + Seq::<Clause>::empty());
        }
        Shell {
            live: Some(Box::new(Live { glue, theory, mirror: Mirror::new(), poisoned: false })),
            frame: Ghost(f),
            notifs: Ghost(Seq::empty()),
            observed: Ghost(ISet::empty()),
            added: Ghost(added),
            accepted: Ghost(None),
        }
    }

    /// Move the shell out, leaving a placeholder with the same ghost state and no live state.
    fn take(&mut self) -> (s: Shell)
        ensures
            s == *old(self),
    {
        let mut s = Shell {
            live: None,
            frame: self.frame,
            notifs: self.notifs,
            observed: self.observed,
            added: self.added,
            accepted: self.accepted,
        };
        core::mem::swap(self, &mut s);
        s
    }
}

/// Apply the requests (pushes and observations), then deliver every queued clause whole.
#[verifier::exec_allows_no_decreases_clause]
fn respond(
    glue: &mut ToyGlue,
    mirror: &mut Mirror,
    reqs: Vec<Request>,
    n: Ghost<Seq<Notification>>,
    obs: Ghost<ISet<int>>,
) -> (res: (CallbackResponse, bool))
    requires
        old(glue).inv(),
        old(mirror).inv(n@, obs@),
        old(glue).queue().emitted() == Seq::<int>::empty(),
    ensures
        final(glue).inv(),
        final(glue).same_frame(*old(glue)),
        final(glue).queue().emitted() == Seq::<int>::empty(),
        final(glue).queue().delivered() == old(glue).queue().delivered() + returned_clauses(
            res.0.new_clauses_to_add(),
        ),
        forall|k: int| 0 <= k < res.0.new_clauses_to_add().len() ==> !(#[trigger] res.0.new_clauses_to_add()[k]).1,
        res.0.well_formed(),
        final(mirror).inv(n@, obs@.union(res.0.new_vars_to_observe())),
{
    let ghost d0 = glue.queue().delivered();
    let mut ok = true;
    let mut vars: Vec<i32> = Vec::new();
    let mut k: usize = 0;
    while k < reqs.len()
        invariant
            k <= reqs.len(),
            glue.inv(),
            glue.same_frame(*old(glue)),
            glue.queue().emitted() == Seq::<int>::empty(),
            glue.queue().delivered() == d0,
            mirror.inv(n@, obs@.union(ISet::new(|v: int| exists|i: int| 0 <= i < vars@.len() && #[trigger] vars@[i] as int == v))),
            forall|i: int| 0 <= i < vars@.len() ==> is_var(#[trigger] vars@[i]),
        decreases reqs.len() - k,
    {
        let ghost vs0 = vars@;
        let ghost seen0 = ISet::new(|v: int| exists|i: int| 0 <= i < vs0.len() && #[trigger] vs0[i] as int == v);
        match &reqs[k] {
            Request::Instance(inst) => {
                proof {
                    use_type_invariant(inst);
                }
                if !glue.push_checked(&inst.clause, &inst.uids, &inst.sig, inst.lits) {
                    ok = false;
                }
            },
            Request::Buffered(b) => {
                proof {
                    use_type_invariant(b);
                }
                let mut j: usize = 0;
                while j < b.clauses.len()
                    invariant
                        j <= b.clauses@.len(),
                        b.clauses@.len() == b.uids@.len(),
                        b.clauses@.len() == b.lits@.len(),
                        forall|j2: int|
                            #![trigger b.clauses@[j2]]
                            0 <= j2 < b.clauses@.len() ==> described(
                                b.clauses@[j2]@,
                                b.uids@[j2]@,
                                b.lits@[j2],
                            ) && toy_valid(b.sig@, b.lits@[j2], clause_of(b.clauses@[j2]@)),
                        glue.inv(),
                        glue.same_frame(*old(glue)),
                        glue.queue().emitted() == Seq::<int>::empty(),
                        glue.queue().delivered() == d0,
                    decreases b.clauses@.len() - j,
                {
                    proof {
                        assert(described(b.clauses@[j as int]@, b.uids@[j as int]@, b.lits@[j as int]));
                    }
                    if !glue.push_checked(&b.clauses[j], &b.uids[j], &b.sig, Ghost(b.lits@[j as int])) {
                        ok = false;
                    }
                    j = j + 1;
                }
            },
            Request::Skolem(sk) => {
                if !glue.push_skolem(sk) {
                    ok = false;
                }
            },
            Request::Observe(v) => {
                let v = *v;
                if v > 0 {
                    let ghost before = obs@.union(seen0);
                    if mirror.observe(v, n, Ghost(before)) {
                        vars.push(v);
                        proof {
                            let seen1 = ISet::new(|w: int| exists|i: int| 0 <= i < vars@.len() && #[trigger] vars@[i] as int == w);
                            assert(vars@[vs0.len() as int] == v);
                            assert forall|w: int| #[trigger] seen1.contains(w) <==> seen0.insert(v as int).contains(w) by {
                                if seen0.contains(w) {
                                    let i = choose|i: int| 0 <= i < vs0.len() && #[trigger] vs0[i] as int == w;
                                    assert(vars@[i] == vs0[i]);
                                }
                                if seen1.contains(w) && w != v as int {
                                    let i = choose|i: int| 0 <= i < vars@.len() && #[trigger] vars@[i] as int == w;
                                    assert(i < vs0.len());
                                    assert(vs0[i] == vars@[i]);
                                }
                            }
                            assert(obs@.union(seen1) =~= before.insert(v as int));
                        }
                    } else {
                        proof {
                            assert(before.insert(v as int) =~= before);
                        }
                    }
                }
            },
        }
        k = k + 1;
    }
    // Deliver every queued clause whole, in the order the queue gives them.
    let mut clauses: Vec<ExternalClause> = Vec::new();
    let mut more = !glue.is_empty();
    while more
        invariant
            glue.inv(),
            glue.same_frame(*old(glue)),
            glue.queue().emitted() == Seq::<int>::empty(),
            glue.queue().delivered() == d0 + response_clauses(clauses@),
            forall|i: int| 0 <= i < clauses@.len() ==> (#[trigger] clauses@[i]).well_formed() && !clauses@[i].forgettable,
    {
        let ghost d1 = glue.queue().delivered();
        let mut lits: Vec<i32> = Vec::new();
        let mut done = false;
        while !done
            invariant
                glue.inv(),
                glue.same_frame(*old(glue)),
                !done ==> glue.queue().delivered() == d1 && glue.queue().emitted() == lits@.map_values(|l: i32| l as int),
                done ==> glue.queue().delivered() == d1.push(lits@.map_values(|l: i32| l as int)) && glue.queue().emitted() == Seq::<int>::empty(),
                forall|i: int| 0 <= i < lits@.len() ==> is_lit(#[trigger] lits@[i]),
        {
            let ghost em = glue.queue().emitted();
            let l = glue.next_lit();
            if l == 0 {
                done = true;
            } else {
                let ghost l0 = lits@;
                lits.push(l);
                proof {
                    assert(lits@.map_values(|x: i32| x as int) =~= l0.map_values(|x: i32| x as int).push(l as int));
                }
            }
        }
        let ghost c0 = clauses@;
        let ec = ExternalClause { lits, forgettable: false };
        proof {
            assert(view_clause(ec.lits@) =~= ec.lits@.map_values(|l: i32| l as int));
        }
        clauses.push(ec);
        proof {
            assert(response_clauses(clauses@) =~= response_clauses(c0).push(view_clause(ec.lits@)));
            assert(clauses@[c0.len() as int] == ec);
            assert forall|i: int| 0 <= i < clauses@.len() implies (#[trigger] clauses@[i]).well_formed() && !clauses@[i].forgettable by {
                if i < c0.len() {
                    assert(clauses@[i] == c0[i]);
                }
            }
        }
        more = !glue.is_empty();
    }
    let resp = CallbackResponse { new_external_clauses: clauses, new_observed_vars: vars };
    proof {
        let nc = resp.new_clauses_to_add();
        assert(returned_clauses(nc) =~= response_clauses(resp.new_external_clauses@));
        assert forall|k2: int| 0 <= k2 < nc.len() implies !(#[trigger] nc[k2]).1 by {
            assert(nc[k2] == resp.new_external_clauses@[k2].view());
        }
        assert(resp.new_vars_to_observe() =~= ISet::new(|v: int| exists|i: int| 0 <= i < resp.new_observed_vars@.len() && #[trigger] resp.new_observed_vars@[i] as int == v));
    }
    (resp, ok)
}

impl ExternalPropagator for Shell {
    closed spec fn notifications_received(&self) -> Seq<Notification> {
        self.notifs@
    }

    closed spec fn observed_variables(&self) -> ISet<int> {
        self.observed@
    }

    closed spec fn external_clauses_added(&self) -> Seq<(SClause, bool)> {
        self.added@
    }

    closed spec fn accepted_model(&self) -> Option<Seq<i32>> {
        self.accepted@
    }

    fn add_observed_var(&mut self, var: i32) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        let ghost obs2 = s.observed@.insert(var as int);
        let live = match s.live {
            Some(mut l) => {
                l.mirror.observe(var, s.notifs, s.observed);
                Some(l)
            },
            None => None,
        };
        *self = Shell {
            live,
            frame: s.frame,
            notifs: s.notifs,
            observed: Ghost(obs2),
            added: s.added,
            accepted: s.accepted,
        };
    }

    fn notify_assignment(&mut self, lits: &[i32]) -> (r: CallbackResponse) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        let ghost n2 = s.notifs@.push(Notification::Assigned { lits: lits@ });
        match s.live {
            Some(mut l) => {
                l.mirror.assign(lits, s.notifs, s.observed);
                let reqs = theory_assignment(&mut l.theory, &l.glue, &l.mirror, lits);
                let ghost g0 = l.glue;
                let (r, ok) = respond(&mut l.glue, &mut l.mirror, reqs, Ghost(n2), s.observed);
                if !ok {
                    l.poisoned = true;
                }
                proof {
                    lemma_added_step(s.added@, r.new_clauses_to_add(), seq![frame_clause(s.frame@)] + g0.base(), g0.queue().delivered());
                }
                *self = Shell {
                    live: Some(l),
                    frame: s.frame,
                    notifs: Ghost(n2),
                    observed: Ghost(s.observed@.union(r.new_vars_to_observe())),
                    added: Ghost(s.added@ + r.new_clauses_to_add()),
                    accepted: Ghost(None),
                };
                r
            },
            None => {
                let r = CallbackResponse::empty();
                proof {
                    r.lemma_empty_response();
                    assert(s.observed@.union(r.new_vars_to_observe()) =~= s.observed@);
                    assert(s.added@ + r.new_clauses_to_add() =~= s.added@);
                }
                *self = Shell {
                    live: None,
                    frame: s.frame,
                    notifs: Ghost(n2),
                    observed: s.observed,
                    added: s.added,
                    accepted: Ghost(None),
                };
                r
            },
        }
    }

    fn notify_new_decision_level(&mut self) -> (r: CallbackResponse) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        let ghost n2 = s.notifs@.push(Notification::NewLevel);
        let mut live = s.live;
        let mut alive = false;
        match &mut live {
            Some(l) => {
                alive = l.mirror.new_level(s.notifs, s.observed);
            },
            None => {},
        }
        if alive {
            match live {
                Some(mut l) => {
                    let reqs = theory_new_level(&mut l.theory, &l.glue, &l.mirror);
                    let ghost g0 = l.glue;
                let (r, ok) = respond(&mut l.glue, &mut l.mirror, reqs, Ghost(n2), s.observed);
                    if !ok {
                        l.poisoned = true;
                    }
                    proof {
                        lemma_added_step(s.added@, r.new_clauses_to_add(), seq![frame_clause(s.frame@)] + g0.base(), g0.queue().delivered());
                    }
                    *self = Shell {
                        live: Some(l),
                        frame: s.frame,
                        notifs: Ghost(n2),
                        observed: Ghost(s.observed@.union(r.new_vars_to_observe())),
                        added: Ghost(s.added@ + r.new_clauses_to_add()),
                        accepted: Ghost(None),
                    };
                    return r;
                },
                None => {},
            }
        }
        let r = CallbackResponse::empty();
        proof {
            r.lemma_empty_response();
            assert(s.observed@.union(r.new_vars_to_observe()) =~= s.observed@);
            assert(s.added@ + r.new_clauses_to_add() =~= s.added@);
        }
        *self = Shell {
            live: None,
            frame: s.frame,
            notifs: Ghost(n2),
            observed: s.observed,
            added: s.added,
            accepted: Ghost(None),
        };
        r
    }

    fn notify_backtrack(&mut self, new_level: usize) -> (r: CallbackResponse) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        let ghost n2 = s.notifs@.push(Notification::Backtrack { level: new_level as int });
        match s.live {
            Some(mut l) => {
                l.mirror.backtrack(new_level, s.notifs, s.observed);
                let reqs = theory_backtrack(&mut l.theory, &l.glue, &l.mirror, new_level);
                let ghost g0 = l.glue;
                let (r, ok) = respond(&mut l.glue, &mut l.mirror, reqs, Ghost(n2), s.observed);
                if !ok {
                    l.poisoned = true;
                }
                proof {
                    lemma_added_step(s.added@, r.new_clauses_to_add(), seq![frame_clause(s.frame@)] + g0.base(), g0.queue().delivered());
                }
                *self = Shell {
                    live: Some(l),
                    frame: s.frame,
                    notifs: Ghost(n2),
                    observed: Ghost(s.observed@.union(r.new_vars_to_observe())),
                    added: Ghost(s.added@ + r.new_clauses_to_add()),
                    accepted: Ghost(None),
                };
                r
            },
            None => {
                let r = CallbackResponse::empty();
                proof {
                    r.lemma_empty_response();
                    assert(s.observed@.union(r.new_vars_to_observe()) =~= s.observed@);
                    assert(s.added@ + r.new_clauses_to_add() =~= s.added@);
                }
                *self = Shell {
                    live: None,
                    frame: s.frame,
                    notifs: Ghost(n2),
                    observed: s.observed,
                    added: s.added,
                    accepted: Ghost(None),
                };
                r
            },
        }
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> (r: CheckFoundModelOutcome) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        match s.live {
            Some(mut l) => {
                let (accept, reqs) = theory_check_model(&mut l.theory, &l.glue, &l.mirror, model);
                let ghost g0 = l.glue;
                let (resp, ok) = respond(&mut l.glue, &mut l.mirror, reqs, s.notifs, s.observed);
                if !ok {
                    l.poisoned = true;
                }
                if resp.new_external_clauses.len() > 0 || resp.new_observed_vars.len() > 0 {
                    proof {
                        lemma_added_step(s.added@, resp.new_clauses_to_add(), seq![frame_clause(s.frame@)] + g0.base(), g0.queue().delivered());
                    }
                    let ghost obs2 = s.observed@.union(resp.new_vars_to_observe());
                    let ghost added2 = s.added@ + resp.new_clauses_to_add();
                    *self = Shell {
                        live: Some(l),
                        frame: s.frame,
                        notifs: s.notifs,
                        observed: Ghost(obs2),
                        added: Ghost(added2),
                        accepted: Ghost(None),
                    };
                    CheckFoundModelOutcome::Reject(resp)
                } else {
                    // Nothing to give back: accept. If the theory wanted to reject, the model is
                    // not trusted, so `sat` is not answered.
                    if !accept {
                        l.poisoned = true;
                    }
                    proof {
                        resp.lemma_empty_response();
                        assert(s.observed@.union(resp.new_vars_to_observe()) =~= s.observed@);
                        assert(returned_clauses(resp.new_clauses_to_add()) =~= Seq::<Clause>::empty());
                        assert(l.glue.queue().delivered() =~= old(self).live->Some_0.glue.queue().delivered()) by {
                            assert(s.live->Some_0.glue.queue().delivered() + Seq::<Clause>::empty() =~= s.live->Some_0.glue.queue().delivered());
                        }
                    }
                    *self = Shell {
                        live: Some(l),
                        frame: s.frame,
                        notifs: s.notifs,
                        observed: s.observed,
                        added: s.added,
                        accepted: Ghost(Some(model@)),
                    };
                    CheckFoundModelOutcome::Accept
                }
            },
            None => {
                *self = Shell {
                    live: None,
                    frame: s.frame,
                    notifs: s.notifs,
                    observed: s.observed,
                    added: s.added,
                    accepted: Ghost(Some(model@)),
                };
                proof {
                    assert(s.observed@.union(ISet::<int>::empty()) =~= s.observed@);
                    assert(s.added@ + Seq::<(SClause, bool)>::empty() =~= s.added@);
                }
                CheckFoundModelOutcome::Accept
            },
        }
    }

    fn cb_decide(&mut self) -> (r: DecideResponse) {
        let s = self.take();
        proof {
            use_type_invariant(&s);
        }
        match s.live {
            Some(mut l) => {
                let (lit, reqs) = theory_decide(&mut l.theory, &l.glue, &l.mirror);
                let allowed = l.mirror.may_decide(lit, s.notifs, s.observed);
                let ghost g0 = l.glue;
                let (resp, ok) = respond(&mut l.glue, &mut l.mirror, reqs, s.notifs, s.observed);
                if !ok {
                    l.poisoned = true;
                }
                proof {
                    lemma_added_step(s.added@, resp.new_clauses_to_add(), seq![frame_clause(s.frame@)] + g0.base(), g0.queue().delivered());
                }
                *self = Shell {
                    live: Some(l),
                    frame: s.frame,
                    notifs: s.notifs,
                    observed: Ghost(s.observed@.union(resp.new_vars_to_observe())),
                    added: Ghost(s.added@ + resp.new_clauses_to_add()),
                    accepted: s.accepted,
                };
                DecideResponse { lit: if allowed { Some(lit) } else { None }, r: resp }
            },
            None => {
                let r = CallbackResponse::empty();
                proof {
                    r.lemma_empty_response();
                    assert(s.observed@.union(r.new_vars_to_observe()) =~= s.observed@);
                    assert(s.added@ + r.new_clauses_to_add() =~= s.added@);
                }
                *self = Shell {
                    live: None,
                    frame: s.frame,
                    notifs: s.notifs,
                    observed: s.observed,
                    added: s.added,
                    accepted: s.accepted,
                };
                DecideResponse { lit: None, r }
            },
        }
    }
}

// =================================================================================================
// The driver
// =================================================================================================

pub enum Verdict {
    Sat,
    Unsat,
    Unknown,
}

/// A glue over `cache` whose base is `base`, for `solve_with_shell`.
pub fn glue_with_base(cache: &ToyCache, base: &Vec<Vec<i32>>) -> (g: ToyGlue)
    ensures
        g.inv(),
        g.base() == base@.map_values(|c: Vec<i32>| clause_of(c@)),
        g.queue().delivered() == Seq::<Clause>::empty(),
        g.queue().emitted() == Seq::<int>::empty(),
{
    let mut g = ToyGlue::new(cache, Ghost(Seq::empty()));
    let mut i: usize = 0;
    while i < base.len()
        invariant
            i <= base.len(),
            g.inv(),
            g.base() == base@.take(i as int).map_values(|c: Vec<i32>| clause_of(c@)),
            g.queue().delivered() == Seq::<Clause>::empty(),
            g.queue().emitted() == Seq::<int>::empty(),
        decreases base.len() - i,
    {
        g.add_base(Ghost(clause_of(base@[i as int]@)));
        proof {
            assert(base@.take(i + 1).map_values(|c: Vec<i32>| clause_of(c@)) =~= base@.take(
                i as int,
            ).map_values(|c: Vec<i32>| clause_of(c@)).push(clause_of(base@[i as int]@)));
        }
        i = i + 1;
    }
    proof {
        assert(base@.take(base.len() as int) =~= base@);
    }
    g
}

/// Sunstone's verdict on a formula (no assumptions) in Sundance's terms.
pub proof fn lemma_bridge(f: Seq<Clause>)
    requires
        forall|a: SAssignment| !formula_satisfied(a, f),
    ensures
        prop_unsat(f),
{
    assert forall|a: Assignment| !cnf_sat(a, f) by {
        if cnf_sat(a, f) {
            let a2: SAssignment = |i: int| i >= 0 && a(i as nat);
            assert forall|j: int| 0 <= j < f.len() implies clause_satisfied(a2, #[trigger] f[j]) by {
                assert(clause_sat(a, f[j]));
                let i = choose|i: int| #![trigger f[j][i]] 0 <= i < f[j].len() && lit_true(a, f[j][i]);
                assert(lit_satisfied(a2, f[j][i]));
            }
            assert(formula_satisfied(a2, f));
        }
    }
}

/// Run Sunstone on the base clauses with the shell over `glue`. An `Unsat` verdict comes with the
/// glue Sunstone gave back, whose frame is the original one (P2) and whose invariant holds (P1),
/// and whose base plus queued clauses are propositionally unsatisfiable: what
/// `theorem_top_level_unsat` takes.
pub fn solve_with_shell(
    glue: ToyGlue,
    theory: TheoryState,
    base: &Vec<Vec<i32>>,
    observe: &Vec<i32>,
) -> (r: (Verdict, Option<ToyGlue>))
    requires
        glue.inv(),
        glue.base() == base@.map_values(|c: Vec<i32>| clause_of(c@)),
        glue.queue().delivered() == Seq::<Clause>::empty(),
        glue.queue().emitted() == Seq::<int>::empty(),
    ensures
        r.0 is Unsat ==> (r.1 matches Some(g) && {
            &&& g.inv()
            &&& g.same_frame(glue)
            &&& prop_unsat(g.base() + g.queue().queued())
        }),
{
    let ghost g0 = glue;
    let ghost f0 = frame_of(glue);
    let ghost b0 = glue.base();
    let empty: Vec<Vec<i32>> = Vec::new();
    let mut solver: Solver<Shell> = Solver::new(empty.as_slice());
    proof {
        assert(view(empty@) =~= Seq::<SClause>::empty());
    }
    let mut i: usize = 0;
    while i < base.len()
        invariant
            i <= base.len(),
            solver.solver_invariant(),
            !solver.control().external_propagator_connected,
            solver.assumptions().len() == 0,
            solver.clauses() == b0.take(i as int),
            b0 == base@.map_values(|c: Vec<i32>| clause_of(c@)),
        decreases base.len() - i,
    {
        let c = base[i].as_slice();
        solver.add_clause(c);
        proof {
            lemma_views_agree(base@[i as int]@);
            assert(b0.take(i + 1) =~= b0.take(i as int).push(b0[i as int]));
        }
        i = i + 1;
    }
    proof {
        assert(b0.take(base.len() as int) =~= b0);
    }
    let shell = Shell::new(glue, theory);
    let ghost added0 = initial_added(f0, b0);
    solver.connect_external_propagator(shell);
    let mut k: usize = 0;
    while k < observe.len()
        invariant
            k <= observe.len(),
            solver.solver_invariant(),
            solver.control().external_propagator_connected,
            solver.synced(),
            solver.assumptions().len() == 0,
            solver.clauses() == b0,
            (solver.propagator() matches Some(q) && q.external_clauses_added() == added0),
        decreases observe.len() - k,
    {
        let v = observe[k];
        if v > 0 {
            solver.add_observed_var(v);
        }
        k = k + 1;
    }
    proof {
        solver.lemma_connected();
    }
    let ghost s_pre = solver;
    let res = solver.solve();
    proof {
        solver.lemma_connected();
    }
    let ghost unsat = res is Unsat;
    proof {
        if unsat {
            assert forall|a: SAssignment| !formula_satisfied(a, solver.clauses()) by {
                if formula_satisfied(a, solver.clauses()) {
                    let l = choose|l: i32| #[trigger] solver.is_failed(l) && !lit_satisfied(a, l as int);
                    assert(s_pre.assumptions().contains(l));
                }
            }
        }
    }
    let ghost cl = solver.clauses();
    let ghost pf = solver.propagator()->Some_0;
    let q_opt = solver.disconnect_external_propagator();
    let q = match q_opt {
        Some(q) => q,
        None => {
            return (Verdict::Unknown, None);
        },
    };
    proof {
        use_type_invariant(&q);
    }
    let Shell { live, frame, notifs, observed, added, accepted } = q;
    let bx = match live {
        Some(bx) => bx,
        None => {
            return (Verdict::Unknown, None);
        },
    };
    let l = *bx;
    let poisoned = l.poisoned;
    let g = l.glue;
    proof {
        // Sunstone's guarantees about the propagator: what it had added before `solve` is a
        // prefix of what it has added now, and the solver's clauses are the old clauses plus
        // what was returned since.
        let a1 = pf.external_clauses_added();
        assert(a1 == added@);
        assert(added_grew(s_pre.propagator(), Some(pf)));
        assert(added0.is_prefix_of(a1));
        let r0 = returned_clauses(added0);
        let r1 = returned_clauses(a1);
        lemma_returned_append(seq![(frame_clause(f0), false)], b0.map_values(|c: Clause| (c, false)));
        assert(returned_clauses(seq![(frame_clause(f0), false)]) =~= seq![frame_clause(f0)]);
        assert(returned_clauses(b0.map_values(|c: Clause| (c, false))) =~= b0);
        assert(r0 == seq![frame_clause(f0)] + b0);
        assert(r1 == seq![frame_clause(frame@)] + g.base() + g.queue().delivered());
        // The frame clause comes back first: P2's frame.
        assert(r1[0] == a1[0].0);
        assert(r0[0] == added0[0].0);
        assert(a1[0] == added0[0]);
        assert(r1[0] == frame_clause(frame@));
        assert(r0[0] == frame_clause(f0));
        lemma_frame_clause_injective(frame@, f0);
        assert(g.base().len() == b0.len());
        assert forall|j: int| 0 <= j < b0.len() implies g.base()[j] == b0[j] by {
            assert(a1[1 + j] == added0[1 + j]);
            assert(r1[1 + j] == a1[1 + j].0);
            assert(r0[1 + j] == added0[1 + j].0);
            assert(r1[1 + j] == g.base()[j]);
            assert(r0[1 + j] == b0[j]);
        }
        assert(g.base() =~= b0);
        // The clauses Sunstone solved: the base plus what the glue delivered.
        assert(r0.len() == 1 + b0.len());
        assert(returned_since(s_pre.propagator(), Some(pf)) =~= r1.skip(r0.len() as int));
        assert(r1.skip(r0.len() as int) =~= g.queue().delivered());
        assert(cl =~= b0 + g.queue().delivered());
        assert(g.same_frame(g0));
        if unsat {
            lemma_bridge(cl);
            g.lemma_unsat();
        }
    }
    match res {
        SolveResult::Unsat => (Verdict::Unsat, Some(g)),
        SolveResult::Sat => {
            if poisoned {
                (Verdict::Unknown, Some(g))
            } else {
                (Verdict::Sat, Some(g))
            }
        },
        SolveResult::Unknown => (Verdict::Unknown, Some(g)),
    }
}

} // verus!
