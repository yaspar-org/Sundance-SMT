// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The term table (verified): term uid -> term, and term uid <-> e-graph id.
//!
//! These are `SolverState`'s `terms_list`, `id_map`, `true_uid` and `false_uid`, moved behind
//! private fields so that every change goes through the verified methods below. The
//! invariant `inv()` is what later proofs rely on to read e-graph ids back as terms:
//! * every stored entry is *the* term with that uid (`uid_of(t) == u`; uids are injective, so
//!   an entry never changes once set, it only goes from `Uninitialized(t)` to `Some(t)`);
//! * every uid in the id map has a stored term, so an e-graph id `e` in the map stands for the
//!   term `eterm(e)`;
//! * `true_uid` / `false_uid` hold the constants `true` / `false`.
//!
//! The id map only grows: `map_id` requires that the uid has no e-graph id and that the
//! e-graph id is mapped to no uid, so bimap's `insert` (which drops any pair with the same
//! left or right value) drops nothing, and `grows_to` keeps every mapping. Readers still look
//! an id up and panic if it is missing.
//!
//! The e-graph itself is unverified. The table only records what it returns.

use crate::solver_types::TermOption;
use crate::verified::collections_spec::*;
use crate::verified::yaspar_spec::*;
use vstd::prelude::*;
use yaspar_ir::ast::{Context, Term};

verus! {

// Sundance runs on 64-bit hosts only; Verus checks this assumption at compile time.
global size_of usize == 8;

broadcast use {
    crate::verified::collections_spec::group_collections_axioms,
    axiom_uid_injective,
};

/// `TermOption` (`solver_types.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExTermOption(TermOption);

/// The term an entry holds, whether initialized or not.
pub open spec fn opt_term(o: TermOption) -> Option<Term> {
    match o {
        TermOption::None => None,
        TermOption::Some(t) => Some(t),
        TermOption::Uninitialized(t) => Some(t),
    }
}

/// `t` is the Boolean constant `b`.
pub open spec fn is_bool_const(t: Term, b: bool) -> bool {
    repr_of(t) matches ATerm::Constant(c, _) && const_view(c) == ConstView::Bool(b)
}

/// `b` keeps the entries of `a` and only adds empty ones.
pub open spec fn extends_none(a: Seq<TermOption>, b: Seq<TermOption>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
    &&& forall|i: int| a.len() <= i < b.len() ==> #[trigger] b[i] is None
}

pub struct TermTable {
    /// Term uid -> term (`SolverState::terms_list`).
    terms: Vec<TermOption>,
    /// Term uid <-> e-graph id (`SolverState::id_map`).
    id_map: IdMap,
    true_uid: u64,
    false_uid: u64,
}

impl TermTable {
    /// The term stored for uid `u`, if any.
    pub closed spec fn term_at(&self, u: u64) -> Option<Term> {
        if (u as int) < self.terms@.len() {
            opt_term(self.terms@[u as int])
        } else {
            None
        }
    }

    /// The id map, term uid -> e-graph id.
    pub closed spec fn ids(&self) -> Map<u64, u32> {
        id_map_view(self.id_map)
    }

    pub closed spec fn true_uid_spec(&self) -> u64 {
        self.true_uid
    }

    pub closed spec fn false_uid_spec(&self) -> u64 {
        self.false_uid
    }

    /// The entry for uid `u` is registered (`TermOption::Some`, not `Uninitialized`).
    pub closed spec fn registered(&self, u: u64) -> bool {
        (u as int) < self.terms@.len() && self.terms@[u as int] is Some
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.terms@.len() >= 1
        &&& forall|u: u64| #[trigger] self.term_at(u) matches Some(t) ==> uid_of(t) == u
        &&& forall|u: u64| #[trigger] self.ids().contains_key(u) ==> self.term_at(u) is Some
        &&& self.term_at(self.true_uid) matches Some(t) && is_bool_const(t, true)
        &&& self.term_at(self.false_uid) matches Some(t) && is_bool_const(t, false)
    }

    /// Some uid maps to the e-graph id `e`.
    pub open spec fn has_eid(&self, e: u32) -> bool {
        exists|u: u64| #[trigger] self.ids().contains_key(u) && self.ids()[u] == e
    }

    /// The uid that maps to the e-graph id `e` (unique: the id map is injective).
    pub open spec fn uid_of_eid(&self, e: u32) -> u64 {
        choose|u: u64| #[trigger] self.ids().contains_key(u) && self.ids()[u] == e
    }

    /// The term the e-graph id `e` stands for.
    pub open spec fn eterm(&self, e: u32) -> Option<Term> {
        if self.has_eid(e) {
            self.term_at(self.uid_of_eid(e))
        } else {
            None
        }
    }

    /// The table has only grown from `self` to `other`: stored terms stay, and the Boolean
    /// constants are the same. Every `&mut` method ensures this.
    pub open spec fn grows_to(&self, other: &TermTable) -> bool {
        &&& other.inv()
        &&& other.true_uid_spec() == self.true_uid_spec()
        &&& other.false_uid_spec() == self.false_uid_spec()
        &&& forall|u: u64| #[trigger] self.term_at(u) is Some ==> other.term_at(u) == self.term_at(u)
        &&& forall|u: u64| #[trigger]
            self.ids().contains_key(u) ==> other.ids().contains_key(u) && other.ids()[u]
                == self.ids()[u]
    }

    /// The term an e-graph id stands for never changes once it has one.
    pub proof fn lemma_eterm_stable(&self, other: &TermTable, e: u32)
        requires
            self.inv(),
            self.grows_to(other),
            self.eterm(e) is Some,
        ensures
            other.eterm(e) == self.eterm(e),
    {
        let u = self.uid_of_eid(e);
        assert(self.ids().contains_key(u) && self.ids()[u] == e);
        assert(other.ids().contains_key(u) && other.ids()[u] == e);
        let w = other.uid_of_eid(e);
        assert(map_injective(other.ids()));
        assert(other.ids()[w] == other.ids()[u]);
        assert(w == u);
    }

    pub proof fn lemma_grows_refl(&self)
        requires
            self.inv(),
        ensures
            self.grows_to(self),
    {
    }

    pub proof fn lemma_grows_trans(&self, b: &TermTable, c: &TermTable)
        requires
            self.grows_to(b),
            b.grows_to(c),
        ensures
            self.grows_to(c),
    {
        assert forall|u: u64| #[trigger] self.term_at(u) is Some implies c.term_at(u) == self.term_at(u) by {
            assert(b.term_at(u) is Some);
        }
        assert forall|u: u64| #[trigger] self.ids().contains_key(u) implies c.ids().contains_key(u)
            && c.ids()[u] == self.ids()[u] by {
            assert(b.ids().contains_key(u));
        }
    }

    /// The e-graph id of a mapped uid stands for the uid's term.
    pub proof fn lemma_eterm(&self, u: u64)
        requires
            self.inv(),
            self.ids().contains_key(u),
        ensures
            self.has_eid(self.ids()[u]),
            self.uid_of_eid(self.ids()[u]) == u,
            self.eterm(self.ids()[u]) == self.term_at(u),
            self.term_at(u) is Some,
            uid_of(self.term_at(u).unwrap()) == u,
    {
        let e = self.ids()[u];
        assert(self.ids().contains_key(u) && self.ids()[u] == e);
        let w = self.uid_of_eid(e);
        assert(map_injective(self.ids()));
        assert(self.ids()[w] == self.ids()[u]);
    }

    /// The id map is injective (T-L2).
    pub proof fn lemma_ids_injective(&self)
        ensures
            map_injective(self.ids()),
    {
    }

    /// A stored term has the uid it is stored under.
    pub proof fn lemma_term_uid(&self, u: u64)
        requires
            self.inv(),
            self.term_at(u) is Some,
        ensures
            uid_of(self.term_at(u).unwrap()) == u,
    {
    }

    /// The Boolean constants are stored, and have distinct uids.
    pub proof fn lemma_bool_uids(&self)
        requires
            self.inv(),
        ensures
            self.true_uid_spec() != self.false_uid_spec(),
            self.term_at(self.true_uid_spec()) is Some,
            is_bool_const(self.term_at(self.true_uid_spec()).unwrap(), true),
            self.term_at(self.false_uid_spec()) is Some,
            is_bool_const(self.term_at(self.false_uid_spec()).unwrap(), false),
    {
    }

    /// Grow `terms` (doubling, as `Vec::resize(len * 2, None)` did) until index `u` exists.
    // Termination is out of scope; the outer loop doubles a positive length.
    #[verifier::exec_allows_no_decreases_clause]
    fn ensure_slot(&mut self, u: u64)
        requires
            old(self).terms@.len() >= 1,
        ensures
            (u as int) < final(self).terms@.len(),
            extends_none(old(self).terms@, final(self).terms@),
            final(self).id_map == old(self).id_map,
            final(self).true_uid == old(self).true_uid,
            final(self).false_uid == old(self).false_uid,
    {
        let n = u as usize;
        let ghost t0 = self.terms@;
        while self.terms.len() <= n
            invariant
                self.terms@.len() >= 1,
                extends_none(t0, self.terms@),
                self.id_map == old(self).id_map,
                self.true_uid == old(self).true_uid,
                self.false_uid == old(self).false_uid,
                t0 == old(self).terms@,
        {
            let l = self.terms.len();
            self.terms.reserve(l);
            let mut k: usize = 0;
            while k < l
                invariant
                    0 <= k <= l,
                    l >= 1,
                    self.terms@.len() == l + k,
                    extends_none(t0, self.terms@),
                    self.id_map == old(self).id_map,
                    self.true_uid == old(self).true_uid,
                    self.false_uid == old(self).false_uid,
                decreases l - k,
            {
                self.terms.push(TermOption::None);
                k = k + 1;
            }
            assert(self.terms@.len() == 2 * l);
        }
    }

    /// Same stored terms and the same id map: the table grew.
    proof fn lemma_same_terms(&self, other: &TermTable)
        requires
            self.inv(),
            other.terms@.len() >= 1,
            forall|w: u64| #[trigger] other.term_at(w) == self.term_at(w),
            other.id_map == self.id_map,
            other.true_uid == self.true_uid,
            other.false_uid == self.false_uid,
        ensures
            self.grows_to(other),
    {
        assert forall|w: u64| #[trigger] other.ids().contains_key(w) implies other.term_at(w) is Some by {
            assert(self.ids().contains_key(w));
        }
        assert(other.term_at(other.true_uid) == self.term_at(self.true_uid));
        assert(other.term_at(other.false_uid) == self.term_at(self.false_uid));
    }

    proof fn lemma_extends_none(&self, other: &TermTable)
        requires
            extends_none(self.terms@, other.terms@),
        ensures
            forall|w: u64| #[trigger] other.term_at(w) == self.term_at(w),
            other.terms@.len() >= self.terms@.len(),
    {
        assert forall|w: u64| #[trigger] other.term_at(w) == self.term_at(w) by {
            if (w as int) < self.terms@.len() {
                assert(other.terms@[w as int] == self.terms@[w as int]);
            } else if (w as int) < other.terms@.len() {
                assert(other.terms@[w as int] is None);
            }
        }
    }

    /// A table holding only the Boolean constants (`SolverState::register_bool_constants`):
    /// `true` and `false` get the e-graph ids `true_eid` and `false_eid`.
    pub fn new(ctx: &mut Context, true_eid: u32, false_eid: u32) -> (r: Self)
        ensures
            r.inv(),
            ctx_frame(*old(ctx), *final(ctx)),
            r.ids().contains_key(r.false_uid_spec()) && r.ids()[r.false_uid_spec()] == false_eid,
    {
        let t = mk_bool(ctx, true);
        let f = mk_bool(ctx, false);
        let tu = term_uid(&t);
        let fu = term_uid(&f);
        let mut r = TermTable {
            terms: vec![TermOption::None],
            id_map: id_map_new(),
            true_uid: tu,
            false_uid: fu,
        };
        proof {
            assert(r.terms@.len() == 1);
        }
        let ghost r0 = r;
        r.ensure_slot(if tu >= fu { tu } else { fu });
        proof {
            r0.lemma_extends_none(&r);
        }
        let ghost r1 = r;
        r.terms[tu as usize] = TermOption::Some(t);
        let ghost r2 = r;
        r.terms[fu as usize] = TermOption::Some(f);
        id_map_insert(&mut r.id_map, tu, true_eid);
        id_map_insert(&mut r.id_map, fu, false_eid);
        proof {
            assert(t != f);
            assert(tu != fu);
            assert forall|w: u64| #[trigger] r.term_at(w) is Some implies uid_of(r.term_at(w).unwrap()) == w by {
                if w == tu {
                } else if w == fu {
                } else {
                    assert(r.term_at(w) == r0.term_at(w));
                }
            }
            assert(r.term_at(tu) == Some(t));
            assert(r.term_at(fu) == Some(f));
            assert forall|w: u64| #[trigger] r.ids().contains_key(w) implies r.term_at(w) is Some by {
                assert(w == tu || w == fu);
            }
        }
        r
    }

    /// Store `t` as registered (`TermOption::Some`).
    pub fn set_term(&mut self, t: &Term)
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).term_at(uid_of(*t)) == Some(*t),
            final(self).registered(uid_of(*t)),
            final(self).ids() == old(self).ids(),
    {
        let u = term_uid(t);
        let ghost s0 = *self;
        self.ensure_slot(u);
        proof {
            s0.lemma_extends_none(&*self);
        }
        let ghost s1 = *self;
        self.terms[u as usize] = TermOption::Some(term_clone(t));
        proof {
            self.lemma_set(&s0, &s1, u, *t);
        }
    }

    /// Store `t` as `Uninitialized` if its uid has no entry yet (a pattern ground term or a
    /// quantifier body).
    pub fn set_uninit_if_none(&mut self, t: &Term)
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).term_at(uid_of(*t)) == Some(*t),
            final(self).ids() == old(self).ids(),
    {
        let u = term_uid(t);
        let ghost s0 = *self;
        self.ensure_slot(u);
        proof {
            s0.lemma_extends_none(&*self);
        }
        let ghost s1 = *self;
        let empty = match &self.terms[u as usize] {
            TermOption::None => true,
            _ => false,
        };
        if empty {
            self.terms[u as usize] = TermOption::Uninitialized(term_clone(t));
            proof {
                self.lemma_set(&s0, &s1, u, *t);
            }
        } else {
            proof {
                s0.lemma_same_terms(&s1);
                let x = s1.term_at(u).unwrap();
                assert(uid_of(x) == u);
            }
        }
    }

    /// Writing an entry holding `t` at `uid_of(t)` keeps the invariant and grows the table.
    proof fn lemma_set(&self, s0: &TermTable, s1: &TermTable, u: u64, t: Term)
        requires
            s0.inv(),
            forall|w: u64| #[trigger] s1.term_at(w) == s0.term_at(w),
            s1.id_map == s0.id_map,
            s1.true_uid == s0.true_uid,
            s1.false_uid == s0.false_uid,
            uid_of(t) == u,
            (u as int) < s1.terms@.len(),
            self.terms@ == s1.terms@.update(u as int, self.terms@[u as int]),
            opt_term(self.terms@[u as int]) == Some(t),
            self.id_map == s1.id_map,
            self.true_uid == s1.true_uid,
            self.false_uid == s1.false_uid,
        ensures
            s0.grows_to(self),
            self.term_at(u) == Some(t),
            self.ids() == s0.ids(),
    {
        assert forall|w: u64| w != u implies #[trigger] self.term_at(w) == s0.term_at(w) by {
            assert(s1.term_at(w) == s0.term_at(w));
            if (w as int) < s1.terms@.len() {
                assert(self.terms@[w as int] == s1.terms@[w as int]);
            }
        }
        assert(self.term_at(u) == Some(t));
        assert forall|w: u64| #[trigger] s0.term_at(w) is Some implies self.term_at(w) == s0.term_at(w) by {
            if w == u {
                let x = s0.term_at(w).unwrap();
                assert(uid_of(x) == u);
            }
        }
        assert forall|w: u64| #[trigger] self.term_at(w) is Some implies uid_of(self.term_at(w).unwrap()) == w by {
            if w != u {
                assert(s0.term_at(w) == self.term_at(w));
            }
        }
        assert forall|w: u64| #[trigger] self.ids().contains_key(w) implies self.term_at(w) is Some by {
            assert(s0.ids().contains_key(w));
            assert(s0.term_at(w) is Some);
        }
        assert(s0.term_at(s0.true_uid) is Some);
        assert(s0.term_at(s0.false_uid) is Some);
    }

    /// Map `t`'s uid to the e-graph id `eid`. If `t` has no entry yet, it is stored as
    /// `Uninitialized` (callers store it right before or after, so the result is the same).
    ///
    /// The caller passes a term without an e-graph id and a fresh e-graph id (one the e-graph
    /// just allocated), so that the id map only grows: an e-graph id keeps the term it stands
    /// for.
    pub fn map_id(&mut self, t: &Term, eid: u32)
        requires
            old(self).inv(),
            !old(self).ids().contains_key(uid_of(*t)),
            !old(self).has_eid(eid),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).term_at(uid_of(*t)) == Some(*t),
            bimap_inserted(old(self).ids(), final(self).ids(), uid_of(*t), eid),
    {
        let ghost s0 = *self;
        self.set_uninit_if_none(t);
        let ghost s1 = *self;
        let u = term_uid(t);
        id_map_insert(&mut self.id_map, u, eid);
        proof {
            assert forall|w: u64| #[trigger] self.ids().contains_key(w) implies self.term_at(w) is Some by {
                if w != u {
                    assert(s1.ids().contains_key(w));
                }
            }
            assert(self.term_at(self.true_uid) == s1.term_at(s1.true_uid));
            assert(self.term_at(self.false_uid) == s1.term_at(s1.false_uid));
            assert(forall|w: u64| #[trigger] self.term_at(w) == s1.term_at(w));
            assert forall|w: u64| #[trigger] s1.ids().contains_key(w) implies self.ids().contains_key(w)
                && self.ids()[w] == s1.ids()[w] by {
                assert(w != u);
                if s1.ids()[w] == eid {
                    assert(s0.ids().contains_key(w) && s0.ids()[w] == eid);
                }
            }
            s0.lemma_grows_trans(&s1, &*self);
        }
    }

    pub fn true_uid(&self) -> (r: u64)
        ensures
            r == self.true_uid_spec(),
    {
        self.true_uid
    }

    pub fn false_uid(&self) -> (r: u64)
        ensures
            r == self.false_uid_spec(),
    {
        self.false_uid
    }

    /// The uid's entry is registered (`TermOption::Some`).
    pub fn is_registered(&self, u: u64) -> (r: bool)
        ensures
            r == self.registered(u),
            r ==> self.term_at(u) is Some,
    {
        if (u as usize) < self.terms.len() {
            match &self.terms[u as usize] {
                TermOption::Some(_) => true,
                _ => false,
            }
        } else {
            false
        }
    }

    /// The e-graph id of the term with uid `u`, if mapped.
    pub fn egraph_id(&self, u: u64) -> (r: Option<u32>)
        ensures
            match r {
                Some(e) => self.ids().contains_key(u) && self.ids()[u] == e,
                None => !self.ids().contains_key(u),
            },
    {
        id_map_get_by_left(&self.id_map, u)
    }

    /// The uid of the term with e-graph id `e`, if mapped.
    pub fn solver_uid(&self, e: u32) -> (r: Option<u64>)
        ensures
            match r {
                Some(u) => self.ids().contains_key(u) && self.ids()[u] == e,
                None => !self.has_eid(e),
            },
    {
        id_map_get_by_right(&self.id_map, e)
    }

    /// The entry for uid `u` (`TermOption::None` past the end).
    pub fn get(&self, u: u64) -> (r: TermOption)
        ensures
            opt_term(r) == self.term_at(u),
    {
        if (u as usize) < self.terms.len() {
            match &self.terms[u as usize] {
                TermOption::None => TermOption::None,
                TermOption::Some(t) => TermOption::Some(term_clone(t)),
                TermOption::Uninitialized(t) => TermOption::Uninitialized(term_clone(t)),
            }
        } else {
            TermOption::None
        }
    }

    /// The term with uid `u`; panics if there is none.
    pub fn get_term(&self, u: u64) -> (r: Term)
        requires
            self.inv(),
        ensures
            self.term_at(u) == Some(r),
            uid_of(r) == u,
    {
        match self.get_ref(u) {
            Some(t) => term_clone(t),
            None => no_term(u),
        }
    }

    /// The term with uid `u`, borrowed; `None` if there is none.
    pub fn get_ref(&self, u: u64) -> (r: Option<&Term>)
        requires
            self.inv(),
        ensures
            match r {
                Some(t) => self.term_at(u) == Some(*t) && uid_of(*t) == u,
                None => self.term_at(u) is None,
            },
    {
        if (u as usize) < self.terms.len() {
            match &self.terms[u as usize] {
                TermOption::None => None,
                TermOption::Some(t) => Some(t),
                TermOption::Uninitialized(t) => Some(t),
            }
        } else {
            None
        }
    }
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn no_term(u: u64) -> (r: Term)
    ensures
        false,
{
    panic!("no term for id {}", u)
}

} // verus!
