// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The e-graph's proof forest (verified): the term slots, the proof-forest edges and the
//! backtrack stack of `Egraph`, behind private fields.
//!
//! A conflict clause of the e-graph is built from the proof-forest path between two terms:
//! each equality edge contributes its pair `(a, b)`, which the solver turns into the literal
//! `make_eq(a, b)` (that literal denotes `(= a b)` whatever the trail says), and each
//! congruence edge contributes its argument pairs, which are explained in turn. So the clause
//! is valid as soon as every edge is *labelled* correctly; which literals are asserted only
//! matters for whether the clause is useful. The invariant `inv()` is that labelling:
//! * an equality edge from `n` to its parent `p` carries the pair `{n, p}`;
//! * a congruence edge from `n` to `p` joins two applications of the same congruence operator
//!   (`App`, `=`, `ite`) with the same arity, and carries the pairs of their arguments, in
//!   order (`cong_pairs`);
//! * every non-root edge stored at `n` has `child == n` and a parent in range.
//!
//! Term slots never change once registered, so congruence labels stay true. Every `&mut`
//! method keeps `inv()` and only grows the slots (`grows_to`). The invariant does not say
//! that the forest is acyclic or that the arguments of a congruence edge are in one class:
//! soundness does not need either. Explanations check the latter as they go, and panic if
//! it fails.
//!
//! **Disequalities.** Each class root stores the disequalities asserted against other classes.
//! An entry carries the literal that asserted it and the pair it was asserted for, and a
//! violated entry ends a conflict clause with the negation of that literal. So the forest keeps
//! a ghost set of *claims* `(l, a, b)` ("`l` implies `a ≠ b`"), recorded when the e-graph is
//! told the disequality (`note_diseq`, `add_disequality`), and `inv()` says that every stored
//! entry's literal and pair is a recorded claim (`diseqs_claimed`). Entries are only written by
//! the verified methods here (`add_disequality`, `copy_diseq`, the re-rooting of `make_root` and
//! the cut of `undo_union`), which keep each entry's literal with its pair; which entries are
//! kept, and with what level and hash, carries no claim. That the claims are true is the
//! call-site obligation S7 (`VERIFICATION_PLAN.md`).
//!
//! The call-site obligation `cong_ok(a, b)` of `link` (a congruence merge joins two terms with
//! the same operator and arity) comes from the signature table, which is unverified: a table
//! entry `k -> t` is only ever inserted with `k = compute_signature(t)`, whose key records
//! `t`'s operator and arity, and the operator and arity of a registered term never change.

use crate::egraphs::basic::datastructures::DisequalTerm;
use crate::egraphs::basic::egraph::valid_hash;
use crate::egraphs::basic::proofforest::{ProofForestEdge, stale_disequalities};
use crate::egraphs::basic::repr::{Children, Op, TermEntry, TermSlot};
use crate::utils::{DeterministicHashMap, DeterministicHashSet};
use vstd::prelude::*;

/// Why two classes are merged: an asserted equality `t1 = t2`, or the congruence of the
/// applications `a` and `b`. The proof-forest edge is built from it by `ProofForest::link`.
#[derive(Debug, Clone, Copy)]
pub(crate) enum UnionReason {
    Equality(u32, u32),
    Congruence(u32, u32),
}

impl UnionReason {
    /// The two terms being merged.
    pub(crate) fn endpoints(&self) -> (u32, u32) {
        match self {
            UnionReason::Equality(a, b) | UnionReason::Congruence(a, b) => (*a, *b),
        }
    }
}

/// An entry of the backtrack stack: the level of a union, its edge, the root `y` of the class
/// that was merged into the other, and `y`'s root edge at that time.
pub(crate) type StackEntry = (usize, ProofForestEdge, u32, ProofForestEdge);

verus! {

broadcast use vstd::std_specs::btree::group_btree_axioms;

/// `DisequalTerm` (`datastructures.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExDisequalTerm(DisequalTerm);

/// The claim of a disequality entry: the literal that asserted it, and the pair it was
/// asserted for (`original_disequality`).
pub(crate) open spec fn claim_of(d: DisequalTerm) -> (i32, u32, u32) {
    (d.diseq_lit, d.original_disequality.0, d.original_disequality.1)
}

/// The disequalities stored with an edge.
pub(crate) open spec fn edge_diseqs(e: ProofForestEdge) -> Map<u32, DisequalTerm> {
    match e {
        ProofForestEdge::Root { disequalities, .. } => disequalities@,
        ProofForestEdge::Equality { disequalities, .. } => disequalities@,
        ProofForestEdge::Congruence { disequalities, .. } => disequalities@,
    }
}

/// Every entry of `m` carries a recorded claim.
pub(crate) open spec fn entries_claimed(m: Map<u32, DisequalTerm>, claims: Set<(i32, u32, u32)>) -> bool {
    forall|k: u32| #[trigger] m.contains_key(k) ==> claims.contains(claim_of(m[k]))
}

/// `ProofForestEdge` (`proofforest.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExProofForestEdge(ProofForestEdge);

/// `UnionReason`: transparent.
#[verifier::external_type_specification]
pub struct ExUnionReason(UnionReason);

/// `TermSlot`, `TermEntry`, `Op` and `Children` (`repr.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExTermSlot(TermSlot);

#[verifier::external_type_specification]
pub struct ExTermEntry(TermEntry);

#[verifier::external_type_specification]
pub struct ExOp(Op);

#[verifier::external_type_specification]
pub struct ExChildren(Children);

/// The argument ids of a term, in order.
pub(crate) open spec fn children_seq(c: Children) -> Seq<u32> {
    match c {
        Children::Arity0 => Seq::empty(),
        Children::Arity1(a) => a@,
        Children::Arity2(a) => a@,
        Children::Arity3(a) => a@,
        Children::Arity4(a) => a@,
        Children::Arity5(a) => a@,
        Children::Arity6(a) => a@,
        Children::ArityN(v) => v@,
    }
}

/// The operators the e-graph closes under congruence (`compute_signature`).
pub(crate) open spec fn cong_op(op: Op) -> bool {
    op is App || op is Eq || op is Ite
}

/// The registered term in slot `a`, if any.
pub(crate) open spec fn slot_entry(terms: Seq<TermSlot>, a: u32) -> Option<TermEntry> {
    if (a as int) < terms.len() {
        match terms[a as int] {
            TermSlot::Term(e) => Some(e),
            _ => None,
        }
    } else {
        None
    }
}

/// The pairs `(sa[i], sb[i])`, as far as both go (`Iterator::zip`).
pub(crate) open spec fn zip_seq(sa: Seq<u32>, sb: Seq<u32>) -> Seq<(u32, u32)> {
    Seq::new(
        if sa.len() <= sb.len() { sa.len() } else { sb.len() },
        |i: int| (sa[i], sb[i]),
    )
}

/// The argument pairs of slots `a` and `b` (empty unless both hold registered terms).
pub(crate) open spec fn arg_pairs(terms: Seq<TermSlot>, a: u32, b: u32) -> Seq<(u32, u32)> {
    match (slot_entry(terms, a), slot_entry(terms, b)) {
        (Some(ea), Some(eb)) => zip_seq(children_seq(ea.children), children_seq(eb.children)),
        _ => Seq::empty(),
    }
}

/// `a` and `b` are applications of the same congruence operator, with the same arity: the
/// call-site obligation of a congruence merge.
pub(crate) open spec fn cong_ok(terms: Seq<TermSlot>, a: u32, b: u32) -> bool {
    match (slot_entry(terms, a), slot_entry(terms, b)) {
        (Some(ea), Some(eb)) => {
            &&& ea.op == eb.op
            &&& cong_op(ea.op)
            &&& children_seq(ea.children).len() == children_seq(eb.children).len()
        },
        _ => false,
    }
}

/// `pairs` are the argument pairs of the congruent applications `a` and `b`.
pub(crate) open spec fn cong_pairs(terms: Seq<TermSlot>, a: u32, b: u32, pairs: Seq<(u32, u32)>) -> bool {
    &&& cong_ok(terms, a, b)
    &&& pairs == arg_pairs(terms, a, b)
}

pub(crate) open spec fn is_root_edge(e: ProofForestEdge) -> bool {
    e is Root
}

pub(crate) open spec fn edge_parent(e: ProofForestEdge) -> u32 {
    match e {
        ProofForestEdge::Root { .. } => 0,
        ProofForestEdge::Equality { parent, .. } => parent,
        ProofForestEdge::Congruence { parent, .. } => parent,
    }
}

pub(crate) open spec fn edge_child(e: ProofForestEdge) -> u32 {
    match e {
        ProofForestEdge::Root { child, .. } => child,
        ProofForestEdge::Equality { child, .. } => child,
        ProofForestEdge::Congruence { child, .. } => child,
    }
}

/// The edge `e`, stored at node `n`, is labelled correctly (see the module doc).
pub(crate) open spec fn edge_ok(terms: Seq<TermSlot>, n: u32, e: ProofForestEdge) -> bool {
    match e {
        ProofForestEdge::Root { .. } => true,
        ProofForestEdge::Equality { term, parent, child, .. } => {
            &&& child == n
            &&& (parent as int) < terms.len()
            &&& term matches Some((a, b)) && ((a == n && b == parent) || (a == parent && b == n))
        },
        ProofForestEdge::Congruence { pairs, parent, child, .. } => {
            &&& child == n
            &&& (parent as int) < terms.len()
            &&& (cong_pairs(terms, n, parent, pairs@) || cong_pairs(terms, parent, n, pairs@))
        },
    }
}

/// `a` and `b` carry the same label (they may differ in disequalities, size and children).
pub(crate) open spec fn label_eq(a: ProofForestEdge, b: ProofForestEdge) -> bool {
    match (a, b) {
        (ProofForestEdge::Root { .. }, ProofForestEdge::Root { .. }) => true,
        (
            ProofForestEdge::Equality { term: t1, parent: p1, child: c1, .. },
            ProofForestEdge::Equality { term: t2, parent: p2, child: c2, .. },
        ) => t1 == t2 && p1 == p2 && c1 == c2,
        (
            ProofForestEdge::Congruence { pairs: q1, parent: p1, child: c1, .. },
            ProofForestEdge::Congruence { pairs: q2, parent: p2, child: c2, .. },
        ) => q1@ == q2@ && p1 == p2 && c1 == c2,
        _ => false,
    }
}

/// A backtrack-stack entry: its edge is a non-root edge between nodes in range, the merged
/// root `y` is in range, and the saved edge of `y` is a root.
pub(crate) open spec fn stack_entry_ok(len: int, s: StackEntry) -> bool {
    &&& !is_root_edge(s.1)
    &&& (edge_parent(s.1) as int) < len
    &&& (edge_child(s.1) as int) < len
    &&& (s.2 as int) < len
    &&& is_root_edge(s.3)
}

/// `b` keeps every registered slot of `a` (and may be longer).
pub(crate) open spec fn slots_grow(a: Seq<TermSlot>, b: Seq<TermSlot>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|i: int| 0 <= i < a.len() && !(a[i] is Empty) ==> #[trigger] b[i] == a[i]
}

pub(crate) struct ProofForest {
    /// Internal term representation per term id (`Egraph::terms`).
    terms: Vec<TermSlot>,
    /// Term id -> its proof-forest edge (`Egraph::proof_forest`).
    edges: Vec<ProofForestEdge>,
    /// The unions above level 0, to undo on backtracking (`Egraph::proof_forest_backtrack_stack`).
    stack: Vec<StackEntry>,
    /// The disequality claims the e-graph was given (`note_diseq`, `add_disequality`): a
    /// literal `l` and a pair `(a, b)`, for "`l` implies `a ≠ b`". Erased at run time.
    claims: Ghost<Set<(i32, u32, u32)>>,
}

impl ProofForest {
    pub(crate) closed spec fn slots(&self) -> Seq<TermSlot> {
        self.terms@
    }

    pub(crate) closed spec fn edges_view(&self) -> Seq<ProofForestEdge> {
        self.edges@
    }

    pub(crate) closed spec fn stack_view(&self) -> Seq<StackEntry> {
        self.stack@
    }

    pub(crate) closed spec fn claims(&self) -> Set<(i32, u32, u32)> {
        self.claims@
    }

    pub(crate) open spec fn len_spec(&self) -> int {
        self.slots().len() as int
    }

    /// Every stored disequality carries a recorded claim.
    pub(crate) open spec fn diseqs_claimed(&self) -> bool {
        forall|i: int|
            0 <= i < self.edges_view().len() ==> entries_claimed(
                edge_diseqs(#[trigger] self.edges_view()[i]),
                self.claims(),
            )
    }

    /// Node `n` is the root of its tree.
    pub(crate) open spec fn is_root(&self, n: u32) -> bool {
        (n as int) < self.edges_view().len() && is_root_edge(self.edges_view()[n as int])
    }

    pub(crate) open spec fn inv(&self) -> bool {
        &&& self.slots().len() >= 1
        &&& self.edges_view().len() == self.slots().len()
        &&& forall|i: int|
            0 <= i < self.edges_view().len() ==> edge_ok(
                self.slots(),
                i as u32,
                #[trigger] self.edges_view()[i],
            )
        &&& forall|j: int|
            0 <= j < self.stack_view().len() ==> stack_entry_ok(
                self.slots().len() as int,
                #[trigger] self.stack_view()[j],
            )
        &&& self.diseqs_claimed()
    }

    /// The forest has only grown from `self` to `other`: the invariant holds, every
    /// registered term slot is unchanged, and the claims only grew.
    pub(crate) open spec fn grows_to(&self, other: &ProofForest) -> bool {
        &&& other.inv()
        &&& slots_grow(self.slots(), other.slots())
        &&& self.claims().subset_of(other.claims())
    }

    pub(crate) proof fn lemma_grows_trans(&self, b: &ProofForest, c: &ProofForest)
        requires
            self.grows_to(b),
            b.grows_to(c),
        ensures
            self.grows_to(c),
    {
        assert forall|i: int| 0 <= i < self.slots().len() && !(self.slots()[i] is Empty) implies
            #[trigger] c.slots()[i] == self.slots()[i] by {
            assert(b.slots()[i] == self.slots()[i]);
        }
    }

    /// Unfold the invariant at node `n`.
    pub(crate) proof fn lemma_edge(&self, n: u32)
        requires
            self.inv(),
            (n as int) < self.len_spec(),
        ensures
            edge_ok(self.slots(), n, self.edges_view()[n as int]),
    {
        assert(edge_ok(self.slots(), n as int as u32, self.edges_view()[n as int]));
    }

    /// Edge labels only read registered slots, so they survive slot growth.
    proof fn lemma_edge_ok_grow(t1: Seq<TermSlot>, t2: Seq<TermSlot>, n: u32, e: ProofForestEdge)
        requires
            slots_grow(t1, t2),
            edge_ok(t1, n, e),
        ensures
            edge_ok(t2, n, e),
    {
        match e {
            ProofForestEdge::Congruence { pairs, parent, .. } => {
                if cong_pairs(t1, n, parent, pairs@) {
                    Self::lemma_cong_pairs_grow(t1, t2, n, parent, pairs@);
                } else {
                    Self::lemma_cong_pairs_grow(t1, t2, parent, n, pairs@);
                }
            },
            _ => {},
        }
    }

    proof fn lemma_cong_pairs_grow(
        t1: Seq<TermSlot>,
        t2: Seq<TermSlot>,
        a: u32,
        b: u32,
        pairs: Seq<(u32, u32)>,
    )
        requires
            slots_grow(t1, t2),
            cong_pairs(t1, a, b, pairs),
        ensures
            cong_pairs(t2, a, b, pairs),
    {
        assert(t2[a as int] == t1[a as int]);
        assert(t2[b as int] == t1[b as int]);
    }

    /// Edge `i` of `new_f` keeps its label from `old_f` or is labelled correctly, and keeps its
    /// disequalities from `old_f` or has only claimed ones.
    pub(crate) open spec fn edge_kept(old_f: &ProofForest, new_f: &ProofForest, i: int) -> bool {
        &&& (i < old_f.edges_view().len() && label_eq(old_f.edges_view()[i], new_f.edges_view()[i]))
            || edge_ok(new_f.slots(), i as u32, new_f.edges_view()[i])
        &&& (i < old_f.edges_view().len() && edge_diseqs(new_f.edges_view()[i]) == edge_diseqs(
            old_f.edges_view()[i],
        )) || entries_claimed(edge_diseqs(new_f.edges_view()[i]), new_f.claims())
    }

    /// An unchanged edge is kept.
    proof fn lemma_kept_same(old_f: &ProofForest, new_f: &ProofForest, i: int)
        requires
            0 <= i < old_f.edges_view().len(),
            i < new_f.edges_view().len(),
            new_f.edges_view()[i] == old_f.edges_view()[i],
        ensures
            Self::edge_kept(old_f, new_f, i),
    {
        Self::lemma_label_eq_refl(old_f.edges_view()[i]);
    }

    /// The invariant, from its parts, after a change that keeps every edge (`edge_kept`), and
    /// the stack, and only adds claims.
    proof fn lemma_inv_frame(old_f: &ProofForest, new_f: &ProofForest)
        requires
            old_f.inv(),
            slots_grow(old_f.slots(), new_f.slots()),
            old_f.claims().subset_of(new_f.claims()),
            new_f.edges_view().len() == new_f.slots().len(),
            forall|i: int|
                0 <= i < new_f.edges_view().len() ==> #[trigger] Self::edge_kept(old_f, new_f, i),
            new_f.stack_view() == old_f.stack_view() || forall|j: int|
                0 <= j < new_f.stack_view().len() ==> stack_entry_ok(
                    new_f.slots().len() as int,
                    #[trigger] new_f.stack_view()[j],
                ),
        ensures
            old_f.grows_to(new_f),
    {
        assert forall|i: int| 0 <= i < new_f.edges_view().len() implies entries_claimed(
            edge_diseqs(#[trigger] new_f.edges_view()[i]),
            new_f.claims(),
        ) by {
            assert(Self::edge_kept(old_f, new_f, i));
            if !entries_claimed(edge_diseqs(new_f.edges_view()[i]), new_f.claims()) {
                assert(entries_claimed(edge_diseqs(old_f.edges_view()[i]), old_f.claims()));
            }
        }
        if new_f.stack_view() == old_f.stack_view() {
            assert forall|j: int| 0 <= j < new_f.stack_view().len() implies stack_entry_ok(
                new_f.slots().len() as int,
                #[trigger] new_f.stack_view()[j],
            ) by {
                assert(stack_entry_ok(old_f.slots().len() as int, old_f.stack_view()[j]));
            }
        }
        assert forall|i: int| 0 <= i < new_f.edges_view().len() implies edge_ok(
            new_f.slots(),
            i as u32,
            #[trigger] new_f.edges_view()[i],
        ) by {
            assert(Self::edge_kept(old_f, new_f, i));
            if !edge_ok(new_f.slots(), i as u32, new_f.edges_view()[i]) {
                assert(edge_ok(old_f.slots(), i as u32, old_f.edges_view()[i]));
                Self::lemma_edge_ok_grow(old_f.slots(), new_f.slots(), i as u32, old_f.edges_view()[i]);
            }
        }
    }

    /// The forest of a new e-graph: one empty slot, with a root edge.
    pub(crate) fn new() -> (r: Self)
        ensures
            r.inv(),
            r.len_spec() == 1,
    {
        let r = ProofForest {
            terms: vec![TermSlot::Empty],
            edges: vec![unused_root()],
            stack: Vec::new(),
            claims: Ghost(Set::empty()),
        };
        proof {
            assert(is_root_edge(r.edges@[0]));
            assert(entries_claimed(edge_diseqs(r.edges@[0]), r.claims()));
        }
        r
    }

    /// The number of slots.
    pub(crate) fn len(&self) -> (r: usize)
        requires
            self.inv(),
        ensures
            r == self.len_spec(),
    {
        self.terms.len()
    }

    /// Double the number of slots (`Vec::resize(len * 2, …)` on the slots and the edges). The
    /// new slots are empty, with root edges.
    pub(crate) fn grow(&mut self)
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).len_spec() == 2 * old(self).len_spec(),
    {
        let ghost f0 = *self;
        let l = self.terms.len();
        self.terms.reserve(l);
        let mut k: usize = 0;
        while k < l
            invariant
                0 <= k <= l,
                l == f0.terms@.len(),
                self.terms@.len() == l + k,
                forall|i: int| 0 <= i < l ==> #[trigger] self.terms@[i] == f0.terms@[i],
                self.edges@ == f0.edges@,
                self.stack@ == f0.stack@,
                self.claims@ == f0.claims@,
            decreases l - k,
        {
            self.terms.push(TermSlot::Empty);
            k = k + 1;
        }
        self.edges.reserve(l);
        let mut k: usize = 0;
        while k < l
            invariant
                0 <= k <= l,
                l == f0.edges@.len(),
                self.edges@.len() == l + k,
                forall|i: int| 0 <= i < l ==> #[trigger] self.edges@[i] == f0.edges@[i],
                forall|i: int| l <= i < l + k ==> is_root_edge(#[trigger] self.edges@[i]),
                forall|i: int| l <= i < l + k ==> edge_diseqs(#[trigger] self.edges@[i]) == Map::<
                    u32,
                    DisequalTerm,
                >::empty(),
                self.terms@.len() == 2 * l,
                forall|i: int| 0 <= i < l ==> #[trigger] self.terms@[i] == f0.terms@[i],
                self.stack@ == f0.stack@,
                self.claims@ == f0.claims@,
            decreases l - k,
        {
            self.edges.push(unused_root());
            k = k + 1;
        }
        proof {
            assert(slots_grow(f0.slots(), self.slots()));
            assert forall|i: int| 0 <= i < self.edges_view().len() implies #[trigger] Self::edge_kept(
                &f0,
                &*self,
                i,
            ) by {
                if i >= l {
                    assert(is_root_edge(self.edges@[i]));
                    assert(edge_diseqs(self.edges@[i]) == Map::<u32, DisequalTerm>::empty());
                } else {
                    Self::lemma_kept_same(&f0, &*self, i);
                }
            }
            Self::lemma_inv_frame(&f0, &*self);
        }
    }

    /// The slot of term `id`; panics if it is out of range.
    pub(crate) fn slot(&self, id: u32) -> (r: &TermSlot)
        requires
            self.inv(),
        ensures
            (id as int) < self.len_spec(),
            *r == self.slots()[id as int],
    {
        if (id as usize) >= self.terms.len() {
            no_node(id);
        }
        &self.terms[id as usize]
    }

    /// The edge of term `id`; panics if it is out of range.
    pub(crate) fn edge(&self, id: u32) -> (r: &ProofForestEdge)
        requires
            self.inv(),
        ensures
            (id as int) < self.len_spec(),
            *r == self.edges_view()[id as int],
    {
        if (id as usize) >= self.edges.len() {
            no_node(id);
        }
        &self.edges[id as usize]
    }

    /// All edges, indexed by term id.
    pub(crate) fn edges(&self) -> (r: &Vec<ProofForestEdge>)
        ensures
            r@ == self.edges_view(),
    {
        &self.edges
    }

    /// Register `slot` as term `id` with a fresh root edge, unless `id` is registered already;
    /// returns whether it was. Panics if `id` is out of range.
    pub(crate) fn try_register(&mut self, id: u32, slot: TermSlot) -> (already: bool)
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).len_spec() == old(self).len_spec(),
            !already ==> final(self).slots()[id as int] == slot,
    {
        if (id as usize) >= self.terms.len() {
            no_node(id);
        }
        let empty = match &self.terms[id as usize] {
            TermSlot::Empty => true,
            _ => false,
        };
        if !empty {
            return true;
        }
        let ghost f0 = *self;
        self.terms[id as usize] = slot;
        self.edges[id as usize] = ProofForestEdge::Root {
            size: 1,
            disequalities: DeterministicHashMap::new(),
            child: 0,
            children: DeterministicHashSet::new(),
        };
        proof {
            assert(slots_grow(f0.slots(), self.slots())) by {
                assert forall|i: int| 0 <= i < f0.slots().len() && !(f0.slots()[i] is Empty) implies
                    #[trigger] self.slots()[i] == f0.slots()[i] by {
                    assert(i != id as int);
                }
            }
            assert forall|i: int| 0 <= i < self.edges_view().len() implies #[trigger] Self::edge_kept(
                &f0,
                &*self,
                i,
            ) by {
                if i == id as int {
                    assert(is_root_edge(self.edges_view()[i]));
                    assert(entries_claimed(edge_diseqs(self.edges_view()[i]), self.claims()));
                } else {
                    assert(self.edges_view()[i] == f0.edges_view()[i]);
                    Self::lemma_kept_same(&f0, &*self, i);
                }
            }
            Self::lemma_inv_frame(&f0, &*self);
        }
        false
    }

    proof fn lemma_label_eq_refl(e: ProofForestEdge)
        ensures
            label_eq(e, e),
    {
    }

    /// FIND: the root of `x`'s tree. No path compression, so that explanations can walk the
    /// tree. Panics if `x` is out of range.
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn find(&self, x: u32) -> (r: u32)
        requires
            self.inv(),
        ensures
            self.is_root(r),
            (r as int) < self.len_spec(),
    {
        if (x as usize) >= self.edges.len() {
            no_node(x);
        }
        proof {
            self.lemma_edge(x);
        }
        match &self.edges[x as usize] {
            ProofForestEdge::Root { .. } => x,
            ProofForestEdge::Congruence { parent: p, .. } => self.find(*p),
            ProofForestEdge::Equality { parent: p, .. } => self.find(*p),
        }
    }

    /// FIND, also returning the highest level (and its hash) of the edges on the way, if it is
    /// above `highest_level`.
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn find_with_level(&self, x: u32, highest_level: usize, highest_hash: u32) -> (r: (
        u32,
        usize,
        u32,
    ))
        requires
            self.inv(),
        ensures
            self.is_root(r.0),
            (r.0 as int) < self.len_spec(),
    {
        if (x as usize) >= self.edges.len() {
            no_node(x);
        }
        proof {
            self.lemma_edge(x);
        }
        match &self.edges[x as usize] {
            ProofForestEdge::Root { .. } => (x, highest_level, highest_hash),
            ProofForestEdge::Congruence { parent: p, level, hash, .. } => {
                let (l, h) = if *level > highest_level {
                    (*level, *hash)
                } else {
                    (highest_level, highest_hash)
                };
                self.find_with_level(*p, l, h)
            },
            ProofForestEdge::Equality { parent: p, level, hash, .. } => {
                let (l, h) = if *level > highest_level {
                    (*level, *hash)
                } else {
                    (highest_level, highest_hash)
                };
                self.find_with_level(*p, l, h)
            },
        }
    }

    /// Swap `d` with the disequalities of node `x` (labels are unchanged). The entries put in
    /// must carry recorded claims.
    fn swap_diseqs(&mut self, x: u32, d: &mut DeterministicHashMap<u32, DisequalTerm>)
        requires
            old(self).inv(),
            (x as int) < old(self).len_spec(),
            entries_claimed(old(d)@, old(self).claims()),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
            final(self).claims() == old(self).claims(),
            final(self).stack_view() == old(self).stack_view(),
            final(d)@ == edge_diseqs(old(self).edges_view()[x as int]),
            edge_diseqs(final(self).edges_view()[x as int]) == old(d)@,
            entries_claimed(final(d)@, final(self).claims()),
    {
        let ghost f0 = *self;
        let ghost d0 = d@;
        match &mut self.edges[x as usize] {
            ProofForestEdge::Root { disequalities, .. } => std::mem::swap(disequalities, d),
            ProofForestEdge::Equality { disequalities, .. } => std::mem::swap(disequalities, d),
            ProofForestEdge::Congruence { disequalities, .. } => std::mem::swap(disequalities, d),
        }
        proof {
            assert(label_eq(f0.edges_view()[x as int], self.edges_view()[x as int]));
            assert(f0.diseqs_claimed());
            assert(entries_claimed(edge_diseqs(f0.edges_view()[x as int]), f0.claims()));
            assert forall|i: int| 0 <= i < self.edges_view().len() implies #[trigger] Self::edge_kept(
                &f0,
                &*self,
                i,
            ) by {
                if i != x as int {
                    assert(self.edges_view()[i] == f0.edges_view()[i]);
                    Self::lemma_kept_same(&f0, &*self, i);
                } else {
                    assert(entries_claimed(edge_diseqs(self.edges_view()[i]), self.claims()));
                }
            }
            Self::lemma_inv_frame(&f0, &*self);
        }
    }

    /// Record the claim `c` (no run-time effect).
    #[inline(always)]
    #[allow(unused_variables)]
    fn add_claim(&mut self, c: Ghost<(i32, u32, u32)>)
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
            final(self).edges_view() == old(self).edges_view(),
            final(self).stack_view() == old(self).stack_view(),
            final(self).claims() == old(self).claims().insert(c@),
    {
        let ghost f0 = *self;
        self.claims = Ghost(self.claims@.insert(c@));
        proof {
            assert forall|i: int| 0 <= i < self.edges_view().len() implies #[trigger] Self::edge_kept(
                &f0,
                &*self,
                i,
            ) by {
                Self::lemma_kept_same(&f0, &*self, i);
            }
            Self::lemma_inv_frame(&f0, &*self);
        }
    }

    /// Record the claim that the literal `lit` implies `t1 ≠ t2` (`Egraph::assert_disequal`;
    /// no run-time effect).
    #[inline(always)]
    #[allow(unused_variables)]
    pub(crate) fn note_diseq(&mut self, lit: i32, t1: u32, t2: u32)
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
            final(self).claims() == old(self).claims().insert((lit, t1, t2)),
    {
        self.add_claim(Ghost((lit, t1, t2)));
    }

    /// Store `d` among the disequalities of node `x` under `key`, unless a valid entry is
    /// there already (`add_disequality_to`). Records `d`'s claim. Panics if `x` is out of range.
    fn insert_diseq(&mut self, x: u32, key: u32, d: DisequalTerm, predecessor_level: &[u32])
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
            final(self).claims() == old(self).claims().insert(claim_of(d)),
    {
        if (x as usize) >= self.edges.len() {
            no_node(x);
        }
        let ghost f0 = *self;
        self.add_claim(Ghost(claim_of(d)));
        let ghost f1 = *self;
        let mut m: DeterministicHashMap<u32, DisequalTerm> = DeterministicHashMap::new();
        self.swap_diseqs(x, &mut m);
        let ghost f2 = *self;
        let ghost m0 = m@;
        let replace = match m.get(&key) {
            Some(cur) => !hash_valid(cur.hash, cur.level, predecessor_level),
            None => true,
        };
        if replace {
            m.insert(key, d);
        }
        proof {
            assert forall|k: u32| #[trigger] m@.contains_key(k) implies self.claims().contains(
                claim_of(m@[k]),
            ) by {
                if !(replace && k == key) {
                    assert(m0.contains_key(k));
                }
            }
        }
        self.swap_diseqs(x, &mut m);
        proof {
            f0.lemma_grows_trans(&f1, &f2);
            f0.lemma_grows_trans(&f2, &*self);
        }
    }

    /// Store the disequality `t1 ≠ t2` (`pair`), asserted by `lit`, at the roots
    /// `(t1_root, t2_root)` (`roots`) of the two classes, each keyed by the other root
    /// (`Egraph::add_disequality`). Records its claim.
    pub(crate) fn add_disequality(
        &mut self,
        roots: (u32, u32),
        pair: (u32, u32),
        lit: i32,
        level: usize,
        hash: u32,
        predecessor_level: &[u32],
    )
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
            final(self).claims() == old(self).claims().insert((lit, pair.0, pair.1)),
    {
        let (t1_root, t2_root) = roots;
        let (t1, t2) = pair;
        let ghost f0 = *self;
        let d1 = DisequalTerm { term: t2_root, diseq_lit: lit, level, hash, original_disequality: (t1, t2) };
        let d2 = DisequalTerm { term: t1_root, diseq_lit: lit, level, hash, original_disequality: (t1, t2) };
        self.insert_diseq(t1_root, t2_root, d1, predecessor_level);
        let ghost f1 = *self;
        self.insert_diseq(t2_root, t1_root, d2, predecessor_level);
        proof {
            f0.lemma_grows_trans(&f1, &*self);
            assert(self.claims() =~= f0.claims().insert((lit, t1, t2)));
        }
    }

    /// Copy the disequality of node `y` under `key`, if any, to node `x`, with the level and
    /// hash `level` / `hash` (the class merge of `cc_union`).
    pub(crate) fn copy_diseq(&mut self, x: u32, y: u32, key: u32, level: usize, hash: u32)
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
            final(self).claims() == old(self).claims(),
    {
        if (x as usize) >= self.edges.len() {
            no_node(x);
        }
        if (y as usize) >= self.edges.len() {
            no_node(y);
        }
        proof {
            assert(entries_claimed(edge_diseqs(self.edges_view()[y as int]), self.claims()));
        }
        let entry = match diseq_map(&self.edges[y as usize]).get(&key) {
            Some(v) => Some(
                DisequalTerm {
                    term: v.term,
                    diseq_lit: v.diseq_lit,
                    level,
                    hash,
                    original_disequality: v.original_disequality,
                },
            ),
            None => None,
        };
        if let Some(nv) = entry {
            let ghost f0 = *self;
            let mut m: DeterministicHashMap<u32, DisequalTerm> = DeterministicHashMap::new();
            self.swap_diseqs(x, &mut m);
            let ghost f1 = *self;
            let ghost m0 = m@;
            m.insert(key, nv);
            proof {
                assert forall|k: u32| #[trigger] m@.contains_key(k) implies self.claims().contains(
                    claim_of(m@[k]),
                ) by {
                    if k != key {
                        assert(m0.contains_key(k));
                    }
                }
            }
            self.swap_diseqs(x, &mut m);
            proof {
                f0.lemma_grows_trans(&f1, &*self);
            }
        }
    }

    /// The claim of the disequality of node `x` under `key`, if there is one.
    pub(crate) fn diseq_claim(&self, x: u32, key: u32) -> (r: Option<(i32, u32, u32)>)
        requires
            self.inv(),
        ensures
            r matches Some(c) ==> self.claims().contains(c),
    {
        if (x as usize) >= self.edges.len() {
            return None;
        }
        proof {
            assert(entries_claimed(edge_diseqs(self.edges_view()[x as int]), self.claims()));
        }
        match diseq_map(&self.edges[x as usize]).get(&key) {
            Some(v) => Some((v.diseq_lit, v.original_disequality.0, v.original_disequality.1)),
            None => None,
        }
    }

    /// The argument pairs of `a` and `b`, as far as both go (`zip`); empty unless both are
    /// registered terms.
    pub(crate) fn congruence_pairs(&self, a: u32, b: u32) -> (r: Vec<(u32, u32)>)
        requires
            self.inv(),
        ensures
            r@ == arg_pairs(self.slots(), a, b),
    {
        let ea = if (a as usize) < self.terms.len() {
            match &self.terms[a as usize] {
                TermSlot::Term(e) => Some(e),
                _ => None,
            }
        } else {
            None
        };
        let eb = if (b as usize) < self.terms.len() {
            match &self.terms[b as usize] {
                TermSlot::Term(e) => Some(e),
                _ => None,
            }
        } else {
            None
        };
        match (ea, eb) {
            (Some(ea), Some(eb)) => {
                let la = children_len(&ea.children);
                let lb = children_len(&eb.children);
                let n = if la <= lb {
                    la
                } else {
                    lb
                };
                let mut pairs: Vec<(u32, u32)> = Vec::with_capacity(n);
                let mut i: usize = 0;
                while i < n
                    invariant
                        0 <= i <= n,
                        n as int == zip_seq(children_seq(ea.children), children_seq(eb.children)).len(),
                        la == children_seq(ea.children).len(),
                        lb == children_seq(eb.children).len(),
                        pairs@ == zip_seq(children_seq(ea.children), children_seq(eb.children)).take(
                            i as int,
                        ),
                    decreases n - i,
                {
                    let ca = child_at(&ea.children, i);
                    let cb = child_at(&eb.children, i);
                    pairs.push((ca, cb));
                    i = i + 1;
                    proof {
                        assert(pairs@ =~= zip_seq(
                            children_seq(ea.children),
                            children_seq(eb.children),
                        ).take(i as int));
                    }
                }
                proof {
                    assert(pairs@ =~= zip_seq(children_seq(ea.children), children_seq(eb.children)));
                }
                pairs
            },
            _ => Vec::new(),
        }
    }

    /// The edge of a union for `reason`, from `y` to `x` (the endpoints of `reason`, in some
    /// order).
    fn reason_edge(&self, reason: UnionReason, x: u32, y: u32, level: usize, hash: u32) -> (r:
        ProofForestEdge)
        requires
            self.inv(),
            (x as int) < self.len_spec(),
            (y as int) < self.len_spec(),
            match reason {
                UnionReason::Equality(t1, t2) => (x == t1 && y == t2) || (x == t2 && y == t1),
                UnionReason::Congruence(a, b) => ((x == a && y == b) || (x == b && y == a))
                    && cong_ok(self.slots(), a, b),
            },
        ensures
            edge_ok(self.slots(), y, r),
            !is_root_edge(r),
            edge_parent(r) == x,
            edge_child(r) == y,
    {
        match reason {
            UnionReason::Equality(t1, t2) => ProofForestEdge::Equality {
                size: 0,
                term: Some((t1, t2)),
                parent: x,
                child: y,
                disequalities: DeterministicHashMap::new(),
                level,
                hash,
                children: DeterministicHashSet::new(),
            },
            UnionReason::Congruence(a, b) => {
                let pairs = self.congruence_pairs(a, b);
                ProofForestEdge::Congruence {
                    size: 0,
                    pairs,
                    parent: x,
                    child: y,
                    disequalities: DeterministicHashMap::new(),
                    level,
                    hash,
                    children: DeterministicHashSet::new(),
                }
            },
        }
    }

    /// Merge the classes of the endpoints of `reason`: add the edge from `y` to `x`, re-rooting
    /// `y`'s tree at `y` first. `(x, y)` is `reason`'s endpoints, swapped if `swapped`; `y_root`
    /// is the root of `y`'s class, and `level`/`hash` stamp the edge. Unions above level 0 are
    /// logged for backtracking.
    ///
    /// Call-site obligation (unverified caller `cc_union`): for a congruence, `cong_ok(a, b)`,
    /// from the signature table (module doc).
    pub(crate) fn link(&mut self, reason: UnionReason, swapped: bool, level: usize, hash: u32, y_root: u32)
        requires
            old(self).inv(),
            reason matches UnionReason::Congruence(a, b) ==> cong_ok(old(self).slots(), a, b),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
    {
        let (t1, t2) = match reason {
            UnionReason::Equality(a, b) => (a, b),
            UnionReason::Congruence(a, b) => (a, b),
        };
        let (x, y) = if swapped {
            (t2, t1)
        } else {
            (t1, t2)
        };
        if (x as usize) >= self.edges.len() {
            no_node(x);
        }
        if (y as usize) >= self.edges.len() {
            no_node(y);
        }
        if (y_root as usize) >= self.edges.len() {
            no_node(y_root);
        }
        let ghost f0 = *self;
        if level > 0 {
            let logged = self.reason_edge(reason, x, y, level, hash);
            let saved = root_snapshot(&self.edges[y_root as usize]);
            self.stack.push((level, logged, y_root, saved));
            proof {
                assert forall|j: int| 0 <= j < self.stack_view().len() implies stack_entry_ok(
                    self.slots().len() as int,
                    #[trigger] self.stack_view()[j],
                ) by {
                    if j < f0.stack_view().len() {
                        assert(self.stack_view()[j] == f0.stack_view()[j]);
                    }
                }
                assert(self.edges_view() == f0.edges_view());
            }
        }
        let e = self.reason_edge(reason, x, y, level, hash);
        let ghost f1 = *self;
        self.make_root(y, e);
        proof {
            f0.lemma_grows_trans(&f1, &*self);
        }
    }

    /// Make `vertex` the root of its tree by reversing the edges on its path to the old root,
    /// then give it the edge `e` (with `vertex`'s disequalities). Each node keeps its own
    /// disequalities.
    #[verifier::exec_allows_no_decreases_clause]
    #[allow(unused_variables)]  // `child` is used in proofs only
    fn make_root(&mut self, vertex: u32, e: ProofForestEdge)
        requires
            old(self).inv(),
            (vertex as int) < old(self).len_spec(),
            edge_ok(old(self).slots(), vertex, e),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
            final(self).stack_view() == old(self).stack_view(),
    {
        let ghost f0 = *self;
        proof {
            self.lemma_edge(vertex);
        }
        // The edge at `vertex` is replaced by `e` at the end; until then it is a placeholder
        // root, so the walk below never reads it again.
        let mut old_edge = unused_root();
        std::mem::swap(&mut self.edges[vertex as usize], &mut old_edge);
        let ghost f1 = *self;
        proof {
            assert(old_edge == f0.edges_view()[vertex as int]);
            assert(entries_claimed(edge_diseqs(f1.edges_view()[vertex as int]), f1.claims()));
            Self::lemma_replace_root(&f0, &f1, vertex);
        }
        let disequalities = match old_edge {
            ProofForestEdge::Root { disequalities, .. } => disequalities,
            ProofForestEdge::Congruence {
                size: _,
                pairs,
                parent,
                child,
                disequalities,
                level,
                hash,
                children,
            } => {
                proof {
                    assert(child == vertex);
                }
                let reversed = ProofForestEdge::Congruence {
                    size: 0,
                    pairs,
                    parent: vertex,
                    child: parent,
                    disequalities: DeterministicHashMap::new(),
                    level,
                    hash,
                    children,
                };
                self.make_root(parent, reversed);
                disequalities
            },
            ProofForestEdge::Equality {
                size: _,
                term,
                parent,
                child,
                disequalities,
                level,
                hash,
                children,
            } => {
                proof {
                    assert(child == vertex);
                }
                let reversed = ProofForestEdge::Equality {
                    size: 0,
                    term,
                    parent: vertex,
                    child: parent,
                    disequalities: DeterministicHashMap::new(),
                    level,
                    hash,
                    children,
                };
                self.make_root(parent, reversed);
                disequalities
            },
        };
        let ghost f2 = *self;
        proof {
            f0.lemma_grows_trans(&f1, &f2);
            assert(disequalities@ == edge_diseqs(f0.edges_view()[vertex as int]));
            assert(entries_claimed(edge_diseqs(f0.edges_view()[vertex as int]), f0.claims()));
        }
        let mut e = e;
        let mut d = disequalities;
        swap_edge_diseqs(&mut e, &mut d);
        self.edges[vertex as usize] = e;
        proof {
            assert forall|i: int| 0 <= i < self.edges_view().len() implies #[trigger] Self::edge_kept(
                &f2,
                &*self,
                i,
            ) by {
                if i != vertex as int {
                    assert(self.edges_view()[i] == f2.edges_view()[i]);
                    Self::lemma_kept_same(&f2, &*self, i);
                } else {
                    assert(self.slots() == f0.slots());
                    assert(edge_diseqs(self.edges_view()[i]) == edge_diseqs(
                        f0.edges_view()[vertex as int],
                    ));
                    assert forall|k: u32| #[trigger] edge_diseqs(self.edges_view()[i]).contains_key(
                        k,
                    ) implies self.claims().contains(claim_of(edge_diseqs(self.edges_view()[i])[k])) by {
                        assert(f0.claims().contains(claim_of(edge_diseqs(self.edges_view()[i])[k])));
                    }
                }
            }
            Self::lemma_inv_frame(&f2, &*self);
            f0.lemma_grows_trans(&f2, &*self);
        }
    }

    /// Replacing an edge by a root keeps the invariant.
    proof fn lemma_replace_root(f0: &ProofForest, f1: &ProofForest, n: u32)
        requires
            f0.inv(),
            (n as int) < f0.len_spec(),
            f1.slots() == f0.slots(),
            f1.stack_view() == f0.stack_view(),
            f1.edges_view() == f0.edges_view().update(n as int, f1.edges_view()[n as int]),
            is_root_edge(f1.edges_view()[n as int]),
            f1.claims() == f0.claims(),
            entries_claimed(edge_diseqs(f1.edges_view()[n as int]), f1.claims()),
        ensures
            f0.grows_to(f1),
    {
        assert forall|i: int| 0 <= i < f1.edges_view().len() implies #[trigger] Self::edge_kept(
            f0,
            f1,
            i,
        ) by {
            if i != n as int {
                Self::lemma_kept_same(f0, f1, i);
            }
        }
        Self::lemma_inv_frame(f0, f1);
    }

    /// The number of logged unions.
    pub(crate) fn stack_len(&self) -> (r: usize)
        ensures
            r == self.stack_view().len(),
    {
        self.stack.len()
    }

    /// Forget the logged unions (backtracking to level 0 keeps every remaining edge).
    pub(crate) fn clear_stack(&mut self)
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
    {
        let ghost f0 = *self;
        self.stack = Vec::new();
        proof {
            assert forall|i: int| 0 <= i < self.edges_view().len() implies #[trigger] Self::edge_kept(
                &f0,
                &*self,
                i,
            ) by {
                Self::lemma_kept_same(&f0, &*self, i);
            }
            Self::lemma_inv_frame(&f0, &*self);
        }
    }

    /// Undo the last logged union if it was made above `level`. Returns the root of the class
    /// it belonged to (before the undo) and the root `y` it restores, or `None` if there is no
    /// such union. `predecessor_level` decides which disequalities are still in force.
    pub(crate) fn pop_union_above(&mut self, level: usize, predecessor_level: &[u32]) -> (r: Option<
        (u32, u32),
    >)
        requires
            old(self).inv(),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
    {
        let n = self.stack.len();
        if n == 0 {
            return None;
        }
        if self.stack[n - 1].0 <= level {
            return None;
        }
        let ghost f0 = *self;
        let top = self.stack.pop();
        match top {
            None => None,
            Some((_, equality, y, y_parent)) => {
                proof {
                    assert(f0.stack_view()[n - 1] == (top.unwrap()));
                    assert(stack_entry_ok(f0.slots().len() as int, f0.stack_view()[n - 1]));
                    assert forall|j: int| 0 <= j < self.stack_view().len() implies stack_entry_ok(
                        self.slots().len() as int,
                        #[trigger] self.stack_view()[j],
                    ) by {
                        assert(self.stack_view()[j] == f0.stack_view()[j]);
                    }
                    assert forall|i: int| 0 <= i < self.edges_view().len() implies #[trigger] Self::edge_kept(
                        &f0,
                        &*self,
                        i,
                    ) by {
                        Self::lemma_kept_same(&f0, &*self, i);
                    }
                    Self::lemma_inv_frame(&f0, &*self);
                }
                let ghost f1 = *self;
                let class_root = self.undo_union(&equality, y, y_parent, predecessor_level);
                proof {
                    f0.lemma_grows_trans(&f1, &*self);
                }
                Some((class_root, y))
            },
        }
    }

    /// Undo one union (`equality`, which merged the class rooted at `y`, whose root edge was
    /// `y_parent`): cut the edge, wherever re-rooting has left it, and make `y` a root again.
    /// Returns the root of the merged class, before the cut.
    fn undo_union(
        &mut self,
        equality: &ProofForestEdge,
        y: u32,
        y_parent: ProofForestEdge,
        predecessor_level: &[u32],
    ) -> (class_root: u32)
        requires
            old(self).inv(),
            stack_entry_ok(old(self).len_spec(), (0, *equality, y, y_parent)),
        ensures
            old(self).grows_to(&*final(self)),
            final(self).slots() == old(self).slots(),
    {
        let ghost f0 = *self;
        let (child, parent) = match equality {
            ProofForestEdge::Root { .. } => (0, 0),  // not a logged edge
            ProofForestEdge::Equality { child, parent, .. } => (*child, *parent),
            ProofForestEdge::Congruence { child, parent, .. } => (*child, *parent),
        };
        if self.find(child) != self.find(parent) {
            bad_backtrack();
        }
        // Re-rooting may have reversed the edge: then it is stored at `parent`.
        let cut = if !same_edge(&self.edges[child as usize], equality) {
            match &self.edges[parent as usize] {
                ProofForestEdge::Root { .. } => {
                    bad_backtrack();
                },
                ProofForestEdge::Equality { parent: pp, child: pc, .. } => {
                    if *pp != child || *pc != parent {
                        bad_backtrack();
                    }
                },
                ProofForestEdge::Congruence { parent: pp, child: pc, .. } => {
                    if *pp != child || *pc != parent {
                        bad_backtrack();
                    }
                },
            }
            parent
        } else {
            child
        };
        let childs_child = match &self.edges[cut as usize] {
            ProofForestEdge::Root { child, .. } => *child,
            ProofForestEdge::Equality { child, .. } => *child,
            ProofForestEdge::Congruence { child, .. } => *child,
        };
        let class_root = self.find(cut);
        // The cut edge's disequalities that are still in force move to the new root.
        let mut new_disequalities: DeterministicHashMap<u32, DisequalTerm> = DeterministicHashMap::new();
        self.swap_diseqs(cut, &mut new_disequalities);
        let ghost fs = *self;
        let ghost m0 = new_disequalities@;
        drop_stale(&mut new_disequalities, predecessor_level);
        self.edges[cut as usize] = ProofForestEdge::Root {
            size: 0,
            child: childs_child,
            disequalities: new_disequalities,
            children: DeterministicHashSet::new(),
        };
        let ghost f1 = *self;
        proof {
            assert forall|k: u32| #[trigger] edge_diseqs(f1.edges_view()[cut as int]).contains_key(k)
                implies f1.claims().contains(claim_of(edge_diseqs(f1.edges_view()[cut as int])[k])) by {
                assert(m0.contains_key(k));
            }
            Self::lemma_replace_root(&fs, &f1, cut);
            f0.lemma_grows_trans(&fs, &f1);
        }
        self.make_root(y, y_parent);
        proof {
            f0.lemma_grows_trans(&f1, &*self);
        }
        class_root
    }
}

/// The number of arguments (`Children::len`).
fn children_len(c: &Children) -> (r: usize)
    ensures
        r == children_seq(*c).len(),
{
    match c {
        Children::Arity0 => 0,
        Children::Arity1(_) => 1,
        Children::Arity2(_) => 2,
        Children::Arity3(_) => 3,
        Children::Arity4(_) => 4,
        Children::Arity5(_) => 5,
        Children::Arity6(_) => 6,
        Children::ArityN(v) => v.len(),
    }
}

/// Argument `i` (`Children::as_slice()[i]`).
fn child_at(c: &Children, i: usize) -> (r: u32)
    requires
        i < children_seq(*c).len(),
    ensures
        r == children_seq(*c)[i as int],
{
    match c {
        Children::Arity0 => 0,  // unreachable: no arguments
        Children::Arity1(a) => a[i],
        Children::Arity2(a) => a[i],
        Children::Arity3(a) => a[i],
        Children::Arity4(a) => a[i],
        Children::Arity5(a) => a[i],
        Children::Arity6(a) => a[i],
        Children::ArityN(v) => v[i],
    }
}

/// The root edge of a slot that holds no term yet (`Egraph::new`, `ensure_capacity`).
fn unused_root() -> (r: ProofForestEdge)
    ensures
        is_root_edge(r),
        edge_diseqs(r) == Map::<u32, DisequalTerm>::empty(),
{
    ProofForestEdge::Root {
        size: 1000,
        child: 0,
        disequalities: DeterministicHashMap::new(),
        children: DeterministicHashSet::new(),
    }
}

/// A copy of the root edge `e`, saved when its class is merged into another (`Clone` of a
/// root). Any other edge is copied into a root with the same fields.
fn root_snapshot(e: &ProofForestEdge) -> (r: ProofForestEdge)
    ensures
        is_root_edge(r),
{
    match e {
        ProofForestEdge::Root { size, child, disequalities, children } => ProofForestEdge::Root {
            size: *size,
            child: *child,
            disequalities: disequalities.clone(),
            children: children.clone(),
        },
        ProofForestEdge::Equality { size, child, disequalities, children, .. } => {
            ProofForestEdge::Root {
                size: *size,
                child: *child,
                disequalities: disequalities.clone(),
                children: children.clone(),
            }
        },
        ProofForestEdge::Congruence { size, child, disequalities, children, .. } => {
            ProofForestEdge::Root {
                size: *size,
                child: *child,
                disequalities: disequalities.clone(),
                children: children.clone(),
            }
        },
    }
}

/// Swap `d` with the disequalities of `e` (`set_disequalities`); the label is unchanged.
fn swap_edge_diseqs(e: &mut ProofForestEdge, d: &mut DeterministicHashMap<u32, DisequalTerm>)
    ensures
        label_eq(*old(e), *final(e)),
        forall|t: Seq<TermSlot>, n: u32| edge_ok(t, n, *old(e)) ==> edge_ok(t, n, *final(e)),
        edge_diseqs(*final(e)) == old(d)@,
        final(d)@ == edge_diseqs(*old(e)),
{
    match e {
        ProofForestEdge::Root { disequalities, .. } => std::mem::swap(disequalities, d),
        ProofForestEdge::Equality { disequalities, .. } => std::mem::swap(disequalities, d),
        ProofForestEdge::Congruence { disequalities, .. } => std::mem::swap(disequalities, d),
    }
}

/// `PartialEq` of edges: roots compare their `child`, equality edges their pair, parent and
/// child, congruence edges their parent and child.
fn same_edge(a: &ProofForestEdge, b: &ProofForestEdge) -> (r: bool) {
    match (a, b) {
        (ProofForestEdge::Root { child: c1, .. }, ProofForestEdge::Root { child: c2, .. }) => *c1
            == *c2,
        (
            ProofForestEdge::Equality { term: t1, parent: p1, child: c1, .. },
            ProofForestEdge::Equality { term: t2, parent: p2, child: c2, .. },
        ) => {
            let same_term = match (t1, t2) {
                (None, None) => true,
                (Some((a1, b1)), Some((a2, b2))) => *a1 == *a2 && *b1 == *b2,
                _ => false,
            };
            same_term && *p1 == *p2 && *c1 == *c2
        },
        (
            ProofForestEdge::Congruence { parent: p1, child: c1, .. },
            ProofForestEdge::Congruence { parent: p2, child: c2, .. },
        ) => *p1 == *p2 && *c1 == *c2,
        _ => false,
    }
}

/// The disequalities stored with `e`.
fn diseq_map(e: &ProofForestEdge) -> (r: &DeterministicHashMap<u32, DisequalTerm>)
    ensures
        r@ == edge_diseqs(*e),
{
    match e {
        ProofForestEdge::Root { disequalities, .. } => disequalities,
        ProofForestEdge::Equality { disequalities, .. } => disequalities,
        ProofForestEdge::Congruence { disequalities, .. } => disequalities,
    }
}

/// Whether a disequality with this hash and level is still in force (`valid_hash`). Which
/// disequalities are kept carries no claim, so this needs no specification.
#[verifier::external_body]
fn hash_valid(hash: u32, level: usize, predecessor_level: &[u32]) -> bool {
    valid_hash(hash, level, predecessor_level)
}

/// The keys of the disequalities of `m` that are no longer in force. Which ones are dropped
/// carries no claim, so this needs no specification.
#[verifier::external_body]
fn stale_keys(m: &DeterministicHashMap<u32, DisequalTerm>, predecessor_level: &[u32]) -> Vec<u32> {
    stale_disequalities(m, predecessor_level)
}

/// Drop the disequalities of `m` that are no longer in force: what is left is part of `m`.
fn drop_stale(m: &mut DeterministicHashMap<u32, DisequalTerm>, predecessor_level: &[u32])
    ensures
        forall|k: u32| #[trigger] final(m)@.contains_key(k) ==> old(m)@.contains_key(k) && final(m)@[k]
            == old(m)@[k],
{
    let ghost m0 = m@;
    let stale = stale_keys(m, predecessor_level);
    let mut i: usize = 0;
    while i < stale.len()
        invariant
            i <= stale@.len(),
            forall|k: u32| #[trigger] m@.contains_key(k) ==> m0.contains_key(k) && m@[k] == m0[k],
        decreases stale@.len() - i,
    {
        m.remove(&stale[i]);
        i = i + 1;
    }
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn no_node(id: u32)
    ensures
        false,
{
    panic!("e-graph term id {} out of range", id)
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn bad_backtrack()
    ensures
        false,
{
    panic!("proof forest: the logged union is not in the forest")
}

} // verus!

impl ProofForest {
    /// The roots that the logged unions from position `mark` on merged into another class.
    pub(crate) fn absorbed_since(&self, mark: usize) -> Vec<u32> {
        self.stack[mark..]
            .iter()
            .map(|(_, _, y_root, _)| *y_root)
            .collect()
    }
}
