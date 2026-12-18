// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The signature anchor: exec data that determines a ghost signature.
//!
//! Every signature the solver uses is the input signature `input_sig()` (T-Y4) extended by the
//! Skolem constants created so far. A [`SigAnchor`] holds those constants as exec data (their
//! names and sorts, in creation order), and its signature is a function of them:
//! `sig_ext(input_sig(), entries())`. So two anchors with equal entries have equal signatures,
//! which [`SigAnchor::same`] checks at run time with the hash-consed handle comparisons of T-Y4.
//! That lets verified code check that a value built by unverified code has the signature it
//! expects.
//!
//! An anchor is never mutated: extending one builds a new one ([`SigAnchor::extend`]). Its type
//! invariant (the Skolem names are pairwise distinct) therefore holds of every value without the
//! unwinding restriction coming up. The cache, the clause buffers, the Skolem batches and the
//! glue share anchors through `Rc`, so copying one costs a reference count.

#[cfg(verus_only)]
use crate::verified::view::sort_view;
use crate::verified::yaspar_spec::*;
#[cfg(verus_only)]
use sundance_spec::skolem::skolem_sig;
#[cfg(verus_only)]
use sundance_spec::syntax::{Sig, Sort as SSort, Sym};
use vstd::prelude::*;
use yaspar_ir::ast::Sort as YSort;
use yaspar_ir::ast::Str;

verus! {

/// The view of a Skolem constant: its symbol and its sort.
pub open spec fn entry_view(e: (Str, YSort)) -> (Sym, SSort) {
    (Sym::Id(str_chars(e.0), Seq::empty()), sort_view(input_sig(), e.1))
}

pub open spec fn entries_view(es: Seq<(Str, YSort)>) -> Seq<(Sym, SSort)> {
    es.map_values(|e: (Str, YSort)| entry_view(e))
}

/// The symbols of a list of Skolem constants.
pub open spec fn entry_syms(vs: Seq<(Sym, SSort)>) -> Seq<Sym> {
    vs.map_values(|v: (Sym, SSort)| v.0)
}

/// `base` extended by the constants `vs`.
pub open spec fn sig_ext(base: Sig, vs: Seq<(Sym, SSort)>) -> Sig {
    skolem_sig(base, entry_syms(vs), vs)
}

/// The constants `vs` are pairwise distinct, and none is a function symbol of `sig`.
pub open spec fn consts_fresh(sig: Sig, vs: Seq<(Sym, SSort)>) -> bool {
    &&& entry_syms(vs).no_duplicates()
    &&& forall|i: int| #![trigger vs[i]] 0 <= i < vs.len() ==> !sig.funs.contains_key(vs[i].0)
}

pub proof fn lemma_sig_ext_empty(base: Sig)
    ensures
        sig_ext(base, Seq::empty()) == base,
{
    let e = Seq::<(Sym, SSort)>::empty();
    assert(entry_syms(e).to_set() =~= Set::<Sym>::empty());
    assert(sig_ext(base, e).funs =~= base.funs);
}

/// An extension leaves the datatypes and the uninterpreted sorts alone and keeps every function.
pub proof fn lemma_sig_ext_extends(base: Sig, vs: Seq<(Sym, SSort)>)
    ensures
        sundance_spec::syntax::sig_extends(base, sig_ext(base, vs)),
        sig_ext(base, vs).dt == base.dt,
{
    let s = sig_ext(base, vs);
    assert(base.funs.submap_of(s.funs)) by {
        assert forall|f: Sym| #[trigger] base.funs.contains_key(f) implies s.funs.contains_key(f)
            && s.funs[f] == base.funs[f] by {}
    }
}

/// The symbols of a concatenation are the concatenation of the symbols.
proof fn lemma_entry_syms_add(a: Seq<(Sym, SSort)>, b: Seq<(Sym, SSort)>)
    ensures
        entry_syms(a + b) =~= entry_syms(a) + entry_syms(b),
        (entry_syms(a) + entry_syms(b)).to_set() =~= entry_syms(a).to_set() + entry_syms(
            b,
        ).to_set(),
{
    let ka = entry_syms(a);
    let kb = entry_syms(b);
    assert(entry_syms(a + b) =~= ka + kb);
    assert forall|x: Sym| #[trigger] (ka + kb).to_set().contains(x) implies (ka.to_set()
        + kb.to_set()).contains(x) by {
        let i = choose|i: int| 0 <= i < (ka + kb).len() && (ka + kb)[i] == x;
        if i < ka.len() {
            assert(ka[i] == x);
        } else {
            assert(kb[i - ka.len()] == x);
        }
    }
    assert forall|x: Sym| #[trigger] (ka.to_set() + kb.to_set()).contains(x) implies (ka
        + kb).to_set().contains(x) by {
        if ka.to_set().contains(x) {
            let i = choose|i: int| 0 <= i < ka.len() && ka[i] == x;
            assert((ka + kb)[i] == x);
        } else {
            let i = choose|i: int| 0 <= i < kb.len() && kb[i] == x;
            assert((ka + kb)[ka.len() + i] == x);
        }
    }
}

/// Extending twice is extending once by both lists, when no constant repeats.
pub proof fn lemma_sig_ext_append(base: Sig, a: Seq<(Sym, SSort)>, b: Seq<(Sym, SSort)>)
    requires
        entry_syms(a + b).no_duplicates(),
    ensures
        sig_ext(sig_ext(base, a), b) == sig_ext(base, a + b),
{
    let ka = entry_syms(a);
    let kb = entry_syms(b);
    let kab = entry_syms(a + b);
    lemma_entry_syms_add(a, b);
    let s1 = sig_ext(base, a);
    let lhs = sig_ext(s1, b);
    let rhs = sig_ext(base, a + b);
    assert(lhs.funs.dom() =~= rhs.funs.dom());
    assert forall|f: Sym| #[trigger] lhs.funs.contains_key(f) implies lhs.funs[f] == rhs.funs[f] by {
        if base.funs.contains_key(f) {
        } else if ka.to_set().contains(f) {
            let w = choose|i: int| 0 <= i < ka.len() && ka[i] == f;
            let i = choose|i: int| 0 <= i < ka.len() && ka[i] == f;
            assert(kab[w] == f);
            let j = choose|j: int| 0 <= j < kab.len() && kab[j] == f;
            assert(kab[i] == f);
            assert(i == j);
            assert((a + b)[j] == a[i]);
        } else {
            assert(kb.to_set().contains(f));
            let w = choose|i: int| 0 <= i < kb.len() && kb[i] == f;
            assert(kab[ka.len() + w] == f);
            let i = choose|i: int| 0 <= i < kb.len() && kb[i] == f;
            let j = choose|j: int| 0 <= j < kab.len() && kab[j] == f;
            assert(kab[ka.len() + i] == f);
            assert(j == ka.len() + i);
            assert((a + b)[j] == b[i]);
        }
    }
    assert(lhs.funs =~= rhs.funs);
}

/// Only the sorts of the binder list matter to `skolem_sig`.
pub proof fn lemma_skolem_sig_sorts(
    sig: Sig,
    ks: Seq<Sym>,
    v1: Seq<(Sym, SSort)>,
    v2: Seq<(Sym, SSort)>,
)
    requires
        ks.len() == v1.len(),
        v1.len() == v2.len(),
        forall|i: int| #![trigger v1[i]] 0 <= i < v1.len() ==> v1[i].1 == v2[i].1,
    ensures
        skolem_sig(sig, ks, v1) == skolem_sig(sig, ks, v2),
{
    let a = skolem_sig(sig, ks, v1);
    let b = skolem_sig(sig, ks, v2);
    assert forall|f: Sym| #[trigger] a.funs.contains_key(f) implies a.funs[f] == b.funs[f] by {
        if !sig.funs.contains_key(f) {
            let w = choose|i: int| 0 <= i < ks.len() && ks[i] == f;
            let i = choose|i: int| 0 <= i < ks.len() && ks[i] == f;
            assert(v1[i].1 == v2[i].1);
        }
    }
    assert(a.funs =~= b.funs);
}

/// The Skolem constants created so far, as exec data. See the module comment.
pub struct SigAnchor {
    syms: Vec<(Str, YSort)>,
}

impl SigAnchor {
    pub closed spec fn entries(&self) -> Seq<(Sym, SSort)> {
        entries_view(self.syms@)
    }

    /// The signature the anchor stands for.
    pub open spec fn sig(&self) -> Sig {
        sig_ext(input_sig(), self.entries())
    }

    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        entry_syms(self.entries()).no_duplicates()
    }

    /// The anchor of the input signature: no Skolem constant yet.
    pub fn base() -> (r: Self)
        ensures
            r.sig() == input_sig(),
            r.entries() == Seq::<(Sym, SSort)>::empty(),
    {
        let r = SigAnchor { syms: Vec::new() };
        proof {
            assert(r.entries() =~= Seq::<(Sym, SSort)>::empty());
            assert(entry_syms(r.entries()) =~= Seq::<Sym>::empty());
            lemma_sig_ext_empty(input_sig());
        }
        r
    }

    /// The number of Skolem constants.
    pub fn len(&self) -> (r: usize)
        ensures
            r == self.entries().len(),
    {
        self.syms.len()
    }

    /// Every anchored signature has the input signature's datatypes.
    pub proof fn lemma_dt(&self)
        ensures
            self.sig().dt == input_sig().dt,
            sundance_spec::syntax::sig_extends(input_sig(), self.sig()),
    {
        lemma_sig_ext_extends(input_sig(), self.entries());
    }

    /// The anchor of `self.sig()` extended by the constants `new`.
    pub fn extend(&self, new: &Vec<(Str, YSort)>) -> (r: Self)
        requires
            consts_fresh(self.sig(), entries_view(new@)),
        ensures
            r.sig() == sig_ext(self.sig(), entries_view(new@)),
            r.entries() == self.entries() + entries_view(new@),
    {
        proof {
            use_type_invariant(self);
        }
        let mut syms: Vec<(Str, YSort)> = Vec::new();
        let mut i: usize = 0;
        while i < self.syms.len()
            invariant
                i <= self.syms@.len(),
                syms@ =~= self.syms@.subrange(0, i as int),
            decreases self.syms@.len() - i,
        {
            syms.push((str_clone(&self.syms[i].0), sort_clone(&self.syms[i].1)));
            i = i + 1;
        }
        let mut j: usize = 0;
        while j < new.len()
            invariant
                j <= new@.len(),
                syms@ =~= self.syms@ + new@.subrange(0, j as int),
            decreases new@.len() - j,
        {
            syms.push((str_clone(&new[j].0), sort_clone(&new[j].1)));
            j = j + 1;
        }
        let ghost a = self.entries();
        let ghost b = entries_view(new@);
        proof {
            assert(syms@ =~= self.syms@ + new@);
            assert(entries_view(syms@) =~= a + b);
            let ka = entry_syms(a);
            let kb = entry_syms(b);
            lemma_entry_syms_add(a, b);
            let s = self.sig();
            // Every old constant is a function of `s`; no new one is.
            assert forall|x: int, y: int|
                0 <= x < ka.len() && 0 <= y < kb.len() implies ka[x] != kb[y] by {
                assert(ka.to_set().contains(ka[x]));
                assert(s.funs.contains_key(ka[x]));
                assert(b[y].0 == kb[y]);
            }
            assert((ka + kb).no_duplicates()) by {
                assert forall|x: int, y: int|
                    0 <= x < (ka + kb).len() && 0 <= y < (ka + kb).len() && x != y implies (ka
                    + kb)[x] != (ka + kb)[y] by {
                    if x < ka.len() && y >= ka.len() {
                        assert(ka[x] != kb[y - ka.len()]);
                    } else if x >= ka.len() && y < ka.len() {
                        assert(ka[y] != kb[x - ka.len()]);
                    }
                }
            }
            lemma_sig_ext_append(input_sig(), a, b);
        }
        SigAnchor { syms }
    }

    /// Whether the two anchors hold the same constants. If so, their signatures are equal.
    /// O(number of constants).
    pub fn same(&self, other: &SigAnchor) -> (r: bool)
        ensures
            r ==> self.sig() == other.sig(),
    {
        if self.syms.len() != other.syms.len() {
            return false;
        }
        let mut i: usize = 0;
        while i < self.syms.len()
            invariant
                i <= self.syms@.len(),
                self.syms@.len() == other.syms@.len(),
                forall|j: int| #![trigger self.syms@[j]] 0 <= j < i ==> self.syms@[j] == other.syms@[j],
            decreases self.syms@.len() - i,
        {
            if !str_eq(&self.syms[i].0, &other.syms[i].0) {
                return false;
            }
            if !sort_eq(&self.syms[i].1, &other.syms[i].1) {
                return false;
            }
            i = i + 1;
        }
        proof {
            assert(self.syms@ =~= other.syms@);
        }
        true
    }
}

} // verus!
