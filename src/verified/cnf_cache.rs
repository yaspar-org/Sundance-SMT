// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The CNF cache: SAT literal <-> term (verified).
//!
//! Every SAT variable stands for a Boolean term. The ghost literal map `lits()` records,
//! for each variable allocated so far, the view of the term it was allocated for. It only
//! grows, as `db_sound` requires. The exec maps (`var_map`: term uid -> literal,
//! `var_map_reverse`: literal -> term uid) are tied to it **semantically**: every entry
//! `uid(t) ↔ l` satisfies `lit_denotes(sig, lits, l, view(vsig, t))`. Exact agreement is
//! too strong, because Sundance re-points entries to equivalent terms (`preprocess.rs`
//! registers a term's literal for the term itself after Tseitin-encoding its NNF, and
//! `make_eq` reuses `(= b a)` for `(= a b)`).
//!
//! The maps are private, so every change goes through the verified methods below, and
//! `inv()` holds for every `CNFCache` value they produce. Unverified callers do not check
//! the preconditions yet; they become proof obligations once the callers are verified.
//!
//! Ghost state:
//! * `lits()`: variable -> the view of the term it was allocated for;
//! * `sig()`: the current signature (`sig0` plus Skolem constants), against which `lits` is
//!   well-sorted and literals denote;
//! * `vsig()`: the signature used to view terms (`ctx_sig(ctx)`). `view` reads only its
//!   datatype part, which Skolem extension leaves unchanged.
//!
//! Both signatures are the one the cache's [`SigAnchor`] stands for: the input signature
//! `input_sig()` extended by the Skolem constants the anchor lists (T-Y4). Values built from the
//! cache (clause buffers, Skolem batches, the glue) share the anchor, so verified code can check
//! at run time that two of them have the same signature.
//!
//! The cache also records, per variable, the uid of the term it was allocated for (`alloc`).
//! Unlike `var_map_reverse`, which may be re-pointed to an equivalent term, this is exact: the
//! term with that uid views as `lits()[v]` (`var_is`). [`CNFCache::describe`] reads it for the
//! literals of a clause, so that verified code can compare literal maps of different origins.

use crate::utils::FastDeterministicHashMap as HashMap;
#[cfg(verus_only)]
use crate::verified::clause_queue::clause_of;
use crate::verified::sig_anchor::SigAnchor;
#[cfg(verus_only)]
use crate::verified::sig_anchor::*;
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::yaspar_spec::*;
use sundance_spec::clauses::LitMap;
#[cfg(verus_only)]
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::denote::*;
#[cfg(verus_only)]
use sundance_spec::skolem::lits_wf;
use sundance_spec::syntax::Sig;
#[cfg(verus_only)]
use sundance_spec::syntax::Term as STerm;
#[cfg(verus_only)]
use sundance_spec::typing::{lemma_sort_of_extends, wf_formula};
use std::rc::Rc;
use vstd::prelude::*;
use yaspar_ir::ast::Sort as YSort;
use yaspar_ir::ast::{Context, Str, Term};

verus! {

/// What an NNF cache entry of `t` may hold.
pub open spec fn nnf_entry_ok(vsig: Sig, t: Term, e: (Option<Term>, Option<Term>)) -> bool {
    &&& (e.0 matches Some(r) ==> nnf_rel(vsig, t, r, false))
    &&& (e.1 matches Some(r) ==> nnf_rel(vsig, t, r, true))
}

/// Variable `v` stands for the term with uid `u`: `lits[v]` is its view. Uids are injective
/// (T-Y4), so two maps that both say this agree at `v`.
pub open spec fn var_is(lits: LitMap, v: nat, u: u64) -> bool {
    &&& lits.contains_key(v)
    &&& exists|t: Term| #[trigger] uid_of(t) == u && lits[v] == view(input_sig(), t)
}

/// Two maps that give `v` the same uid agree at `v`.
pub proof fn lemma_var_is_agree(l1: LitMap, l2: LitMap, v: nat, u: u64)
    requires
        var_is(l1, v, u),
        var_is(l2, v, u),
    ensures
        l1[v] == l2[v],
{
    let t1 = choose|t: Term| #[trigger] uid_of(t) == u && l1[v] == view(input_sig(), t);
    let t2 = choose|t: Term| #[trigger] uid_of(t) == u && l2[v] == view(input_sig(), t);
    assert(t1 == t2);
}

/// `us[i]` is the uid of the term the variable of `c[i]` stands for.
pub open spec fn described(lits: LitMap, c: Seq<i32>, us: Seq<u64>) -> bool {
    &&& us.len() == c.len()
    &&& forall|i: int| #![trigger us[i]] 0 <= i < c.len() ==> var_is(lits, var_of(c[i] as int), us[i])
}

/// A description stays one when the literal map grows.
pub proof fn lemma_described_extend(lits: LitMap, lits2: LitMap, c: Seq<i32>, us: Seq<u64>)
    requires
        described(lits, c, us),
        lits_extend(lits, lits2),
    ensures
        described(lits2, c, us),
{
    assert forall|i: int| #![trigger us[i]] 0 <= i < c.len() implies var_is(
        lits2,
        var_of(c[i] as int),
        us[i],
    ) by {
        let v = var_of(c[i] as int);
        assert(var_is(lits, v, us[i]));
        assert(lits.contains_key(v));
        let t = choose|t: Term| #[trigger] uid_of(t) == us[i] && lits[v] == view(input_sig(), t);
        assert(uid_of(t) == us[i] && lits2[v] == view(input_sig(), t));
    }
}

/// `l` is a non-zero literal over an allocated variable.
pub open spec fn lit_mapped(lits: LitMap, l: int) -> bool {
    l != 0 && lits.contains_key(var_of(l))
}

broadcast use {
    crate::verified::collections_spec::group_collections_axioms,
    vstd::std_specs::hash::group_hash_axioms,
    axiom_uid_injective,
};

/// Cache structure for CNF and NNF transformations.
// The ghost fields are erased by `cargo build`.
#[allow(dead_code)]
pub struct CNFCache {
    /// Term uid -> its literal (negative for a term `(not t)` that shares `t`'s variable).
    var_map: HashMap<u64, i32>,
    /// Literal -> term uid.
    var_map_reverse: HashMap<i32, u64>,
    /// The next fresh SAT variable.
    next_var: i32,
    /// NNF results per term uid: `(polarity false, polarity true)`.
    nnf_cache: HashMap<u64, (Option<Term>, Option<Term>)>,
    lits: Ghost<LitMap>,
    sig: Ghost<Sig>,
    vsig: Ghost<Sig>,
    /// The Skolem constants so far; `sig` and `vsig` are its signature.
    anchor: Rc<SigAnchor>,
    /// Variable -> the uid of the term it was allocated for (`alloc[0]` is unused).
    alloc: Vec<u64>,
    /// Whether new clause buffers record literal descriptions (`ClauseBuf`).
    describing: bool,
}

impl CNFCache {
    pub closed spec fn lits(&self) -> LitMap {
        self.lits@
    }

    pub closed spec fn sig(&self) -> Sig {
        self.sig@
    }

    pub closed spec fn vsig(&self) -> Sig {
        self.vsig@
    }

    pub closed spec fn next_var_spec(&self) -> int {
        self.next_var as int
    }

    /// Literal `l` stands for term `t`.
    pub open spec fn denotes(&self, l: int, t: Term) -> bool {
        lit_denotes(self.sig(), self.lits(), l, view(self.vsig(), t))
    }

    /// Literal `l` stands for the term with uid `u` (whichever it is: uids are injective).
    pub open spec fn denotes_uid(&self, l: int, u: u64) -> bool {
        forall|t: Term| #[trigger] uid_of(t) == u ==> self.denotes(l, t)
    }

    pub closed spec fn inv(&self) -> bool {
        &&& 1 <= self.next_var
        &&& forall|v: nat| #[trigger]
            self.lits@.contains_key(v) <==> 1 <= v < self.next_var as int
        &&& lits_wf(self.sig@, self.lits@)
        &&& forall|u: u64| #[trigger]
            self.var_map@.contains_key(u) ==> lit_mapped(self.lits@, self.var_map@[u] as int)
        &&& forall|k: i32| #[trigger]
            self.var_map_reverse@.contains_key(k) ==> lit_mapped(self.lits@, k as int)
        &&& forall|t: Term| #[trigger]
            self.var_map@.contains_key(uid_of(t)) ==> self.denotes(
                self.var_map@[uid_of(t)] as int,
                t,
            )
        &&& forall|k: i32| #[trigger]
            self.var_map_reverse@.contains_key(k) ==> self.denotes_uid(
                k as int,
                self.var_map_reverse@[k],
            )
        &&& sundance_spec::syntax::sig_extends(self.vsig@, self.sig@)
        &&& self.sig@ == self.anchor.sig()
        &&& self.vsig@ == self.anchor.sig()
        &&& self.alloc@.len() == self.next_var as int
        &&& forall|v: nat| #![trigger self.lits@.contains_key(v)]
            1 <= v < self.next_var as int ==> var_is(self.lits@, v, self.alloc@[v as int])
        &&& forall|t: Term| #[trigger]
            self.nnf_cache@.contains_key(uid_of(t)) ==> nnf_entry_ok(
                self.vsig@,
                t,
                self.nnf_cache@[uid_of(t)],
            )
    }

    /// Only the NNF cache changed (or nothing did).
    pub open spec fn same_lits(&self, other: &CNFCache) -> bool {
        &&& self.sig() == other.sig()
        &&& self.vsig() == other.vsig()
        &&& self.lits() == other.lits()
        &&& self.next_var_spec() == other.next_var_spec()
    }

    /// The cache has only grown from `self` to `other`: the signatures are unchanged and the
    /// literal map only got new entries. Every `&mut` method except `extend_sig` ensures this.
    pub open spec fn grows_to(&self, other: &CNFCache) -> bool {
        &&& other.inv()
        &&& other.sig() == self.sig()
        &&& other.vsig() == self.vsig()
        &&& lits_extend(self.lits(), other.lits())
    }

    /// The cached NNF of `t` with polarity `pol`, if any.
    pub fn nnf_lookup(&self, t: &Term, pol: bool) -> (r: Option<Term>)
        requires
            self.inv(),
        ensures
            r matches Some(x) ==> nnf_rel(self.vsig(), *t, x, pol),
    {
        let u = term_uid(t);
        match self.nnf_cache.get(&u) {
            Some(e) => {
                proof {
                    assert(self.nnf_cache@.contains_key(uid_of(*t)));
                }
                let slot = if pol { &e.1 } else { &e.0 };
                match slot {
                    Some(x) => Some(term_clone(x)),
                    None => None,
                }
            },
            None => None,
        }
    }

    /// Set slot `pol` of the entry with uid `u`, keeping the other slot.
    fn nnf_set(&mut self, u: u64, pol: bool, r: Term)
        requires
            old(self).inv(),
            forall|t: Term| #[trigger] uid_of(t) == u ==> nnf_rel(old(self).vsig(), t, r, pol),
        ensures
            final(self).inv(),
            final(self).same_lits(old(self)),
    {
        let e = match self.nnf_cache.remove(&u) {
            Some(e) => e,
            None => (None, None),
        };
        let e2 = if pol {
            (e.0, Some(r))
        } else {
            (Some(r), e.1)
        };
        self.nnf_cache.insert(u, e2);
        proof {
            assert forall|t: Term| #[trigger]
                self.nnf_cache@.contains_key(uid_of(t)) implies nnf_entry_ok(
                self.vsig@,
                t,
                self.nnf_cache@[uid_of(t)],
            ) by {
                if uid_of(t) != u {
                    assert(old(self).nnf_cache@.contains_key(uid_of(t)));
                } else if old(self).nnf_cache@.contains_key(u) {
                    assert(old(self).nnf_cache@.contains_key(uid_of(t)));
                }
            }
        }
    }

    /// Record `r` as the NNF of `t` with polarity `pol`. For `pol`, also record `r` as its own
    /// positive NNF (NNF is idempotent; this is always a correct entry).
    pub fn nnf_store(&mut self, t: &Term, pol: bool, r: &Term)
        requires
            old(self).inv(),
            nnf_rel(old(self).vsig(), *t, *r, pol),
        ensures
            final(self).inv(),
            final(self).same_lits(old(self)),
    {
        let u = term_uid(t);
        self.nnf_set(u, pol, term_clone(r));
        if pol {
            let ur = term_uid(r);
            self.nnf_set(ur, true, term_clone(r));
        }
    }

    pub fn new() -> (r: Self)
        ensures
            r.inv(),
            r.lits() == Map::<nat, STerm>::empty(),
            r.next_var_spec() == 1,
    {
        let r = CNFCache {
            var_map: HashMap::default(),
            var_map_reverse: HashMap::default(),
            next_var: 1,
            nnf_cache: HashMap::default(),
            lits: Ghost(Map::empty()),
            sig: Ghost(input_sig()),
            vsig: Ghost(input_sig()),
            anchor: Rc::new(SigAnchor::base()),
            alloc: vec![0],
            describing: false,
        };
        proof {
            assert(r.vsig@ == r.sig@);
            assert(sundance_spec::syntax::sig_extends(r.vsig@, r.sig@));
        }
        proof {
            assert(r.sig@.funs.submap_of(r.sig@.funs));
            assert(r.nnf_cache@ == Map::<u64, (Option<Term>, Option<Term>)>::empty());
            assert(r.var_map@ == Map::<u64, i32>::empty());
        }
        r
    }

    /// The solver's cache: empty, with both ghost signatures fixed to the signature the
    /// `Context` declares (`ctx_sig`, T-Y6). `SolverState::new` uses this. The verified entry
    /// point (`Glue::new`) needs `sig() == ctx_sig(ctx)`. No run-time cost beyond
    /// `new`.
    ///
    /// `ctx` is the run's one `Context`, whose signature `input_sig()` stands for (T-Y4).
    pub fn new_for(ctx: &Context) -> (r: Self)
        requires
            ctx_sig(*ctx) == input_sig(),
        ensures
            r.inv(),
            r.lits() == Map::<nat, STerm>::empty(),
            r.next_var_spec() == 1,
            r.sig() == ctx_sig(*ctx),
            r.vsig() == ctx_sig(*ctx),
    {
        let _ = ctx;
        let r = CNFCache {
            var_map: HashMap::default(),
            var_map_reverse: HashMap::default(),
            next_var: 1,
            nnf_cache: HashMap::default(),
            lits: Ghost(Map::empty()),
            sig: Ghost(ctx_sig(*ctx)),
            vsig: Ghost(ctx_sig(*ctx)),
            anchor: Rc::new(SigAnchor::base()),
            alloc: vec![0],
            describing: false,
        };
        proof {
            assert(r.sig@.funs.submap_of(r.sig@.funs));
            assert(r.nnf_cache@ == Map::<u64, (Option<Term>, Option<Term>)>::empty());
            assert(r.var_map@ == Map::<u64, i32>::empty());
        }
        r
    }

    /// Grow the signature by the Skolem constants `syms` (names and sorts, in order).
    ///
    /// The viewing signature grows with it. That is harmless because `view` reads only the
    /// datatype part of a signature, which the extension leaves unchanged (`lemma_view_dt`), so
    /// every term's view is literally the same afterwards.
    ///
    /// The NNF cache is dropped. Each of its entries says the stored result is a correct
    /// negation normal form *of a term that is well-sorted under the signature the entry was
    /// made under*, and that claim does not carry over to a larger signature: a term may be
    /// well-sorted under the extension and not under the original. Dropping the entries costs
    /// only recomputation -- the NNF is a function of the term -- and this runs once per
    /// Skolemization.
    pub fn extend_sig(&mut self, syms: &Vec<(Str, YSort)>)
        requires
            old(self).inv(),
            consts_fresh(old(self).sig(), entries_view(syms@)),
        ensures
            final(self).inv(),
            final(self).sig() == sig_ext(old(self).sig(), entries_view(syms@)),
            final(self).vsig() == sig_ext(old(self).sig(), entries_view(syms@)),
            final(self).lits() == old(self).lits(),
            final(self).next_var_spec() == old(self).next_var_spec(),
            lits_extend(old(self).lits(), final(self).lits()),
    {
        let ghost sig = self.sig@;
        let ghost lits = self.lits@;
        let ghost vsig = self.vsig@;
        let anchor2 = self.anchor.extend(syms);
        let sig2: Ghost<Sig> = Ghost(anchor2.sig());
        proof {
            lemma_sig_ext_extends(sig, entries_view(syms@));
        }
        self.nnf_cache = HashMap::default();
        self.sig = sig2;
        self.vsig = sig2;
        self.anchor = Rc::new(anchor2);
        proof {
            assert(sundance_spec::syntax::sig_extends(sig2@, sig2@)) by {
                assert(sig2@.funs.submap_of(sig2@.funs));
            }
            assert(lits_wf(sig2@, lits)) by {
                assert forall|v: nat| #[trigger] lits.contains_key(v) implies wf_formula(
                    sig2@,
                    lits[v],
                ) by {
                    lemma_sort_of_extends(sig, sig2@, Map::empty(), lits[v]);
                }
            }
            assert forall|t: Term| #[trigger]
                self.var_map@.contains_key(uid_of(t)) implies self.denotes(
                self.var_map@[uid_of(t)] as int,
                t,
            ) by {
                lemma_view_dt(vsig, sig2@, t);
                lemma_denotes_extend(sig, sig2@, lits, lits, self.var_map@[uid_of(t)] as int, view(vsig, t));
            }
            assert forall|k: i32| #[trigger]
                self.var_map_reverse@.contains_key(k) implies self.denotes_uid(
                k as int,
                self.var_map_reverse@[k],
            ) by {
                assert forall|t: Term| #[trigger] uid_of(t) == self.var_map_reverse@[k] implies self.denotes(k as int, t) by {
                    lemma_view_dt(vsig, sig2@, t);
                    lemma_denotes_extend(sig, sig2@, lits, lits, k as int, view(vsig, t));
                }
            }
            assert(self.nnf_cache@ == Map::<u64, (Option<Term>, Option<Term>)>::empty());
        }
    }

    /// The next fresh variable (for observing new variables, `sync_new_vars`).
    pub fn next_var(&self) -> (r: i32)
        ensures
            r as int == self.next_var_spec(),
    {
        self.next_var
    }

    /// Allocate a fresh variable standing for `t`.
    pub fn new_var(&mut self, t: &Term) -> (v: i32)
        requires
            old(self).inv(),
            wf_formula(old(self).sig(), view(old(self).vsig(), *t)),
        ensures
            final(self).inv(),
            final(self).sig() == old(self).sig(),
            final(self).vsig() == old(self).vsig(),
            v as int == old(self).next_var_spec(),
            v > 0,
            final(self).lits() == old(self).lits().insert(v as nat, view(old(self).vsig(), *t)),
            lits_extend(old(self).lits(), final(self).lits()),
            final(self).denotes(v as int, *t),
    {
        let _ = t;  // `t` only determines the ghost entry
        let v = self.next_var;
        if v == i32::MAX {
            return too_many_vars();
        }
        let ghost lits = self.lits@;
        let ghost sig = self.sig@;
        let ghost vsig = self.vsig@;
        let ghost phi = view(vsig, *t);
        self.next_var = v + 1;
        self.lits = Ghost(lits.insert(v as nat, phi));
        self.alloc.push(term_uid(t));
        proof {
            let lits2 = self.lits@;
            self.anchor.lemma_dt();
            lemma_view_dt(vsig, input_sig(), *t);
            assert forall|w: nat| #![trigger lits2.contains_key(w)]
                1 <= w < self.next_var as int implies var_is(lits2, w, self.alloc@[w as int]) by {
                if w < v as nat {
                    assert(old(self).lits@.contains_key(w));
                    assert(self.alloc@[w as int] == old(self).alloc@[w as int]);
                    assert(var_is(lits, w, self.alloc@[w as int]));
                    let t2 = choose|t2: Term| #[trigger] uid_of(t2) == self.alloc@[w as int] && lits[w] == view(input_sig(), t2);
                    assert(uid_of(t2) == self.alloc@[w as int] && lits2[w] == view(input_sig(), t2));
                } else {
                    assert(uid_of(*t) == self.alloc@[w as int] && lits2[w] == view(input_sig(), *t));
                }
            }
            assert(lits_extend(lits, lits2));
            assert(sundance_spec::syntax::sig_extends(sig, sig));
            lemma_denotes_var(sig, lits2, v as nat);
            assert(lits_wf(sig, lits2));
            assert forall|t2: Term| #[trigger]
                self.var_map@.contains_key(uid_of(t2)) implies self.denotes(
                self.var_map@[uid_of(t2)] as int,
                t2,
            ) by {
                lemma_denotes_extend(sig, sig, lits, lits2, self.var_map@[uid_of(t2)] as int, view(vsig, t2));
            }
            assert forall|k: i32| #[trigger]
                self.var_map_reverse@.contains_key(k) implies self.denotes_uid(
                k as int,
                self.var_map_reverse@[k],
            ) by {
                assert forall|t2: Term| #[trigger] uid_of(t2) == self.var_map_reverse@[k] implies self.denotes(k as int, t2) by {
                    lemma_denotes_extend(sig, sig, lits, lits2, k as int, view(vsig, t2));
                }
            }
        }
        v
    }

    /// Record that `l` is the literal of `t` (both directions).
    pub fn insert(&mut self, t: &Term, l: i32)
        requires
            old(self).inv(),
            old(self).denotes(l as int, *t),
        ensures
            final(self).inv(),
            final(self).sig() == old(self).sig(),
            final(self).vsig() == old(self).vsig(),
            final(self).lits() == old(self).lits(),
            final(self).next_var_spec() == old(self).next_var_spec(),
    {
        let u = term_uid(t);
        self.var_map.insert(u, l);
        self.var_map_reverse.insert(l, u);
        proof {
            assert forall|k: i32| #[trigger]
                self.var_map_reverse@.contains_key(k) implies self.denotes_uid(
                k as int,
                self.var_map_reverse@[k],
            ) by {
                if k == l {
                    assert forall|t2: Term| #[trigger] uid_of(t2) == u implies self.denotes(k as int, t2) by {
                        assert(t2 == *t);
                    }
                }
            }
        }
    }

    /// The literal of `t`, if it has one.
    pub fn lookup(&self, t: &Term) -> (r: Option<i32>)
        requires
            self.inv(),
        ensures
            r matches Some(l) ==> self.denotes(l as int, *t),
    {
        let u = term_uid(t);
        self.var_map.get(&u).copied()
    }

    /// The literal of the term with uid `u`, if it has one.
    pub fn lookup_uid(&self, u: u64) -> (r: Option<i32>)
        requires
            self.inv(),
        ensures
            r matches Some(l) ==> self.denotes_uid(l as int, u),
    {
        match self.var_map.get(&u) {
            Some(l) => {
                proof {
                    assert forall|t: Term| #[trigger] uid_of(t) == u implies self.denotes(*l as int, t) by {
                        assert(self.var_map@.contains_key(uid_of(t)));
                    }
                }
                Some(*l)
            },
            None => None,
        }
    }

    /// The uid of the term literal `l` stands for, if any.
    pub fn reverse(&self, l: i32) -> (r: Option<u64>)
        requires
            self.inv(),
        ensures
            r matches Some(u) ==> self.denotes_uid(l as int, u),
    {
        self.var_map_reverse.get(&l).copied()
    }

    /// The literal of `t`, allocating a fresh variable if it has none.
    pub fn new_var_for_term(&mut self, t: &Term) -> (r: i32)
        requires
            old(self).inv(),
            wf_formula(old(self).sig(), view(old(self).vsig(), *t)),
        ensures
            final(self).inv(),
            final(self).sig() == old(self).sig(),
            final(self).vsig() == old(self).vsig(),
            lits_extend(old(self).lits(), final(self).lits()),
            final(self).denotes(r as int, *t),
    {
        match self.lookup(t) {
            Some(l) => l,
            None => {
                let v = self.new_var(t);
                self.insert(t, v);
                v
            },
        }
    }

    /// The literal of `(= tx ty)` under either orientation, if one exists. Returns the
    /// allocated `(= tx ty)` too. This is the lookup part of `SolverState::make_eq`; reusing
    /// the `(= ty tx)` literal is sound by symmetry of `=`.
    pub fn eq_lit(&self, ctx: &mut Context, tx: Term, ty: Term) -> (r: (Option<i32>, Term))
        requires
            self.inv(),
        ensures
            ctx_frame(*old(ctx), *final(ctx)),
            repr_of(r.1) == ATerm::Eq(tx, ty),
            r.0 matches Some(l) ==> lit_denotes(
                self.sig(),
                self.lits(),
                l as int,
                STerm::Eq(Box::new(view(self.vsig(), tx)), Box::new(view(self.vsig(), ty))),
            ),
    {
        let eq_xy = mk_eq(ctx, term_clone(&tx), term_clone(&ty));
        proof {
            lemma_view_eq(self.vsig@, eq_xy, tx, ty);
        }
        if let Some(l) = self.lookup(&eq_xy) {
            return (Some(l), eq_xy);
        }
        let eq_yx = mk_eq(ctx, ty, tx);
        proof {
            lemma_view_eq(self.vsig@, eq_yx, ty, tx);
        }
        match self.lookup(&eq_yx) {
            Some(l) => {
                proof {
                    lemma_denotes_eq_symm(
                        self.sig@,
                        self.lits@,
                        l as int,
                        view(self.vsig@, ty),
                        view(self.vsig@, tx),
                    );
                }
                (Some(l), eq_xy)
            },
            None => (None, eq_xy),
        }
    }

    /// Read-only access for debug output and statistics.
    pub fn var_map(&self) -> &HashMap<u64, i32> {
        &self.var_map
    }

    /// Read-only access for debug output and statistics.
    pub fn var_map_reverse(&self) -> &HashMap<i32, u64> {
        &self.var_map_reverse
    }

    /// The signature only grows from the viewing signature (by Skolem constants).
    pub proof fn lemma_vsig_extends(&self)
        requires
            self.inv(),
        ensures
            sundance_spec::syntax::sig_extends(self.vsig(), self.sig()),
    {
    }

    /// Whether new clause buffers record literal descriptions.
    pub fn describing(&self) -> bool {
        self.describing
    }

    /// Make new clause buffers record literal descriptions (the verified shell of the Sunstone
    /// backend checks them), or stop. No ghost effect.
    pub fn set_describing(&mut self, on: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).sig() == old(self).sig(),
            final(self).vsig() == old(self).vsig(),
            final(self).lits() == old(self).lits(),
            final(self).next_var_spec() == old(self).next_var_spec(),
    {
        self.describing = on;
    }

    /// The uid of the term each literal of `c` stands for: a description of `c`, if `c` is
    /// mapped. O(|c|).
    pub fn describe(&self, c: &Vec<i32>) -> (r: Vec<u64>)
        requires
            self.inv(),
        ensures
            clause_mapped(self.lits(), clause_of(c@)) ==> described(self.lits(), c@, r@),
    {
        let mut us: Vec<u64> = Vec::with_capacity(c.len());
        let mut i: usize = 0;
        while i < c.len()
            invariant
                self.inv(),
                i <= c@.len(),
                us@.len() == i,
                clause_mapped(self.lits(), clause_of(c@)) ==> forall|k: int| #![trigger us@[k]]
                    0 <= k < i ==> var_is(self.lits(), var_of(c@[k] as int), us@[k]),
            decreases c@.len() - i,
        {
            let x = c[i];
            let ghost mapped = clause_mapped(self.lits(), clause_of(c@));
            proof {
                if mapped {
                    assert(clause_of(c@)[i as int] == x as int);
                }
            }
            let u = if x == 0 || x == i32::MIN {
                0
            } else {
                let v: usize = if x > 0 { x as usize } else { (-x) as usize };
                if v < self.alloc.len() {
                    self.alloc[v]
                } else {
                    0
                }
            };
            proof {
                if mapped {
                    assert(self.lits@.contains_key(var_of(x as int)));
                }
            }
            us.push(u);
            i = i + 1;
        }
        us
    }

    /// The uid of the term variable `v` was allocated for.
    pub fn alloc_uid(&self, v: usize) -> (r: u64)
        requires
            self.inv(),
            1 <= v < self.next_var_spec(),
        ensures
            var_is(self.lits(), v as nat, r),
    {
        proof {
            assert(self.lits@.contains_key(v as nat));
        }
        self.alloc[v]
    }

    /// The allocated variables are `1 .. next_var`.
    pub proof fn lemma_lits_dom(&self)
        requires
            self.inv(),
        ensures
            1 <= self.next_var_spec(),
            forall|v: nat| #[trigger] self.lits().contains_key(v) <==> 1 <= v < self.next_var_spec(),
    {
    }

    /// The cache's signature anchor, shared.
    pub fn anchor(&self) -> (r: Rc<SigAnchor>)
        requires
            self.inv(),
        ensures
            r.sig() == self.sig(),
    {
        Rc::clone(&self.anchor)
    }

    /// Both signatures are the anchor's, with the input signature's datatypes.
    pub proof fn lemma_anchored(&self)
        requires
            self.inv(),
        ensures
            self.vsig() == self.sig(),
            self.sig().dt == input_sig().dt,
            sundance_spec::syntax::sig_extends(input_sig(), self.sig()),
    {
        self.anchor.lemma_dt();
    }

    /// `grows_to` is reflexive and transitive.
    pub proof fn lemma_grows_refl(&self)
        requires
            self.inv(),
        ensures
            self.grows_to(self),
    {
    }

    pub proof fn lemma_grows_trans(&self, b: &CNFCache, c: &CNFCache)
        requires
            self.grows_to(b),
            b.grows_to(c),
        ensures
            self.grows_to(c),
    {
        assert forall|v: nat| #[trigger] self.lits().contains_key(v) implies c.lits().contains_key(v)
            && c.lits()[v] == self.lits()[v] by {
            assert(b.lits().contains_key(v));
        }
    }

    /// The invariant makes every variable stand for a closed, well-sorted formula
    /// (`ghost_wf`'s `lits_wf`).
    pub proof fn lemma_inv_lits_wf(&self)
        requires
            self.inv(),
        ensures
            lits_wf(self.sig(), self.lits()),
    {
    }

    /// A literal over an allocated variable is one CaDiCaL accepts (`lits_ok`): it is
    /// non-zero, and its variable is below `next_var <= i32::MAX`, so it is not `INT_MIN`.
    pub proof fn lemma_mapped_lit_ok(&self, l: int)
        requires
            self.inv(),
            l == l as i32,
            lit_mapped(self.lits(), l),
        ensures
            crate::verified::clause_queue::lit_ok(l),
    {
    }

    /// A literal that stands for something is one CaDiCaL accepts (`lits_ok`): it is
    /// non-zero, and its variable is below `next_var <= i32::MAX`, so it is not `INT_MIN`.
    pub proof fn lemma_lit_ok(&self, l: int, phi: STerm)
        requires
            self.inv(),
            l == l as i32,
            lit_denotes(self.sig(), self.lits(), l, phi),
        ensures
            crate::verified::clause_queue::lit_ok(l),
    {
        assert(self.lits@.contains_key(var_of(l)));
    }
}

/// The SAT variable counter overflowed.
///
/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn too_many_vars() -> (r: i32)
    ensures
        false,
{
    panic!("Too many boolean variables; reached i32::MAX!")
}

} // verus!

impl Default for CNFCache {
    fn default() -> Self {
        Self::new()
    }
}
