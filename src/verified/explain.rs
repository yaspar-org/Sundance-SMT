// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Explanations of e-graph equalities (verified): [`explain`] is the body of
//! `Egraph::leastcommonancestor`, which conflict clauses are built from.
//!
//! An explanation of `u = v` is a list of pairs of e-graph ids, the equality labels it met on
//! the proof-forest paths. The claim is `implied`: every valuation of the e-graph ids that
//! respects congruence over the term slots (`congruent`) and makes every pair of the list
//! equal makes `u` and `v` equal. So the claim needs no fact about which literals are on the
//! trail, only the labelling invariant of the proof forest (`ProofForest::inv`). Reading it
//! as a statement about terms is the job of `euf.rs`.
//!
//! The walk is a depth-first search over the pairs that need explaining: a pair's path gives
//! its equality labels and the argument pairs of its congruence edges, which are explained in
//! turn, each once. A pair is *closed* (marked explained) only after the pairs it needs are,
//! which is what makes the claim hold: the search stack keeps every open pair below the pairs
//! it waits for. A pair that is needed while it is open is reported ([`Explanation::Circular`]);
//! nothing is claimed then, and the caller panics, as before. Termination is not proved (a
//! cyclic forest makes a path walk diverge).

use crate::egraphs::basic::proofforest::ProofForestEdge;
#[cfg(verus_only)]
use crate::egraphs::basic::repr::TermSlot;
use crate::utils::FastDeterministicHashSet;
use crate::verified::proof_forest::*;
#[cfg(verus_only)]
use sundance_spec::semantics::Value;
use vstd::prelude::*;

verus! {

broadcast use {
    crate::verified::collections_spec::group_collections_axioms,
    vstd::std_specs::hash::group_hash_axioms,
};

/// The pairs `ps` hold under the valuation `val` of e-graph ids.
pub(crate) open spec fn pairs_hold(val: spec_fn(u32) -> Value, ps: Seq<(u32, u32)>) -> bool {
    forall|i: int| #![trigger ps[i]] 0 <= i < ps.len() ==> val(ps[i].0) == val(ps[i].1)
}

/// The valuation `val` respects congruence over the term slots: two applications of the same
/// congruence operator with the same arity and equal arguments are equal.
pub(crate) open spec fn congruent(terms: Seq<TermSlot>, val: spec_fn(u32) -> Value) -> bool {
    forall|a: u32, b: u32|
        #[trigger] cong_ok(terms, a, b) && pairs_hold(val, arg_pairs(terms, a, b)) ==> val(a)
            == val(b)
}

/// The pairs `hyps` imply `a = b`, by congruence over `terms`.
pub(crate) open spec fn implied(terms: Seq<TermSlot>, hyps: Seq<(u32, u32)>, a: u32, b: u32) -> bool {
    forall|val: spec_fn(u32) -> Value|
        #[trigger] congruent(terms, val) && pairs_hold(val, hyps) ==> val(a) == val(b)
}

/// Every pair of `small` is in `big`.
pub(crate) open spec fn covers(big: Seq<(u32, u32)>, small: Seq<(u32, u32)>) -> bool {
    forall|i: int| #![trigger small[i]] 0 <= i < small.len() ==> big.contains(small[i])
}

/// The key of a pair in a hash set of pairs: `a` in the high half, `b` in the low half.
pub(crate) open spec fn key_of(a: u32, b: u32) -> u64 {
    ((a as u64) << 32u64) | (b as u64)
}

/// The unordered pair `{a, b}`, smaller id first (the key of a pair being explained).
pub(crate) open spec fn norm(a: u32, b: u32) -> (u32, u32) {
    if a < b {
        (a, b)
    } else {
        (b, a)
    }
}

/// The node `n` and its edge on a path: `n` is not a root.
pub(crate) open spec fn on_path(edges: Seq<ProofForestEdge>, n: u32) -> bool {
    (n as int) < edges.len() && !is_root_edge(edges[n as int])
}

/// `ns` is the path from `s` up to `e`: each node's parent is the next one, and the last
/// node's parent is `e` (`s == e` for an empty path).
pub(crate) open spec fn chain(edges: Seq<ProofForestEdge>, ns: Seq<u32>, s: u32, e: u32) -> bool {
    &&& ns.len() == 0 ==> s == e
    &&& ns.len() > 0 ==> ns[0] == s && edge_parent(edges[ns.last() as int]) == e
    &&& forall|k: int|
        #![trigger ns[k]]
        0 <= k < ns.len() ==> on_path(edges, ns[k]) && (k + 1 < ns.len() ==> edge_parent(
            edges[ns[k] as int],
        ) == ns[k + 1])
}

/// The label of `n`'s edge is among `hyps`: its pair for an equality edge, all its argument
/// pairs for a congruence edge.
pub(crate) open spec fn step_in(edges: Seq<ProofForestEdge>, n: u32, hyps: Seq<(u32, u32)>) -> bool {
    match edges[n as int] {
        ProofForestEdge::Root { .. } => false,
        ProofForestEdge::Equality { term, .. } => term matches Some(p) && hyps.contains(p),
        ProofForestEdge::Congruence { pairs, .. } => covers(hyps, pairs@),
    }
}

/// A step of the search (`Egraph::leastcommonancestor`): explain `a = b`, or close the pair
/// `(a, b)` (smaller id first) once the argument pairs `cps` of its path are explained.
pub(crate) enum Step {
    Explain(u32, u32),
    Close(u32, u32, Ghost<Seq<(u32, u32)>>),
}

/// The labels of a path explanation: the pairs of its equality edges, and the argument pairs
/// of its congruence edges.
pub(crate) type PathLabels = (Vec<(u32, u32)>, Vec<(u32, u32)>);

/// The result of [`explain`].
pub(crate) enum Explanation {
    /// `u = v` follows from these pairs (`implied`).
    Equal(Vec<(u32, u32)>),
    /// `u` and `v` are not in one class.
    Unrelated,
    /// Explaining `u = v` needs `a = b` while `a = b` is being explained.
    Circular(u32, u32),
    /// A congruence edge on the way has arguments `a`, `b` that are not in one class.
    Unexplained(u32, u32),
}

/// `step` will explain or close the pair `p` (up to order).
pub(crate) open spec fn pending(step: Step, p: (u32, u32)) -> bool {
    match step {
        Step::Explain(x, y) => norm(x, y) == norm(p.0, p.1),
        Step::Close(x, y, _) => (x, y) == norm(p.0, p.1),
    }
}

/// `step` closes the pair `p`.
pub(crate) open spec fn is_close_of(step: Step, p: (u32, u32)) -> bool {
    match step {
        Step::Close(a, b, _) => (a, b) == p,
        Step::Explain(..) => false,
    }
}

/// Some step above position `i` of `work` will explain or close `p`.
pub(crate) open spec fn has_pending(work: Seq<Step>, i: int, p: (u32, u32)) -> bool {
    exists|j: int| #![trigger work[j]] i < j < work.len() && pending(work[j], p)
}

/// The search invariant at position `i`: a close step's pair follows from the proof so far and
/// its argument pairs, each of which follows from the proof so far or waits above `i`.
pub(crate) open spec fn close_ok(terms: Seq<TermSlot>, proof: Seq<(u32, u32)>, work: Seq<Step>, i: int) -> bool {
    match work[i] {
        Step::Explain(..) => true,
        Step::Close(a, b, cps) => {
            &&& implied(terms, proof + cps@, a, b)
            &&& forall|m: int|
                #![trigger cps@[m]]
                0 <= m < cps@.len() ==> implied(terms, proof, cps@[m].0, cps@[m].1) || has_pending(
                    work,
                    i,
                    cps@[m],
                )
        },
    }
}

pub(crate) open spec fn all_close_ok(terms: Seq<TermSlot>, proof: Seq<(u32, u32)>, work: Seq<Step>) -> bool {
    forall|i: int| #![trigger work[i]] 0 <= i < work.len() ==> close_ok(terms, proof, work, i)
}

/// `key_of` is injective.
pub(crate) proof fn lemma_key_of(a: u32, b: u32, c: u32, d: u32)
    ensures
        key_of(a, b) == key_of(c, d) ==> a == c && b == d,
{
    assert((((a as u64) << 32u64) | (b as u64)) == (((c as u64) << 32u64) | (d as u64)) ==> a
        == c && b == d) by (bit_vector);
}

/// More hypotheses imply more.
pub(crate) proof fn lemma_implied_mono(
    terms: Seq<TermSlot>,
    h1: Seq<(u32, u32)>,
    h2: Seq<(u32, u32)>,
    a: u32,
    b: u32,
)
    requires
        implied(terms, h1, a, b),
        covers(h2, h1),
    ensures
        implied(terms, h2, a, b),
{
    assert forall|val: spec_fn(u32) -> Value| #[trigger]
        congruent(terms, val) && pairs_hold(val, h2) implies val(a) == val(b) by {
        assert forall|i: int| #![trigger h1[i]] 0 <= i < h1.len() implies val(h1[i].0) == val(
            h1[i].1,
        ) by {
            let j = choose|j: int| 0 <= j < h2.len() && h2[j] == h1[i];
            assert(h2[j] == h1[i]);
        }
        assert(pairs_hold(val, h1));
    }
}

/// `implied` is symmetric.
pub(crate) proof fn lemma_implied_symm(terms: Seq<TermSlot>, h: Seq<(u32, u32)>, a: u32, b: u32)
    requires
        implied(terms, h, a, b),
    ensures
        implied(terms, h, b, a),
{
    assert forall|val: spec_fn(u32) -> Value| #[trigger]
        congruent(terms, val) && pairs_hold(val, h) implies val(b) == val(a) by {
        assert(val(a) == val(b));
    }
}

/// `implied` of a pair and of its normal form are the same.
pub(crate) proof fn lemma_implied_norm(terms: Seq<TermSlot>, h: Seq<(u32, u32)>, a: u32, b: u32)
    ensures
        implied(terms, h, a, b) == implied(terms, h, norm(a, b).0, norm(a, b).1),
{
    if !(a < b) {
        if implied(terms, h, a, b) {
            lemma_implied_symm(terms, h, a, b);
        }
        if implied(terms, h, b, a) {
            lemma_implied_symm(terms, h, b, a);
        }
    }
}

/// `implied` is transitive.
pub(crate) proof fn lemma_implied_trans(terms: Seq<TermSlot>, h: Seq<(u32, u32)>, a: u32, b: u32, c: u32)
    requires
        implied(terms, h, a, b),
        implied(terms, h, b, c),
    ensures
        implied(terms, h, a, c),
{
    assert forall|val: spec_fn(u32) -> Value| #[trigger]
        congruent(terms, val) && pairs_hold(val, h) implies val(a) == val(c) by {
        assert(val(a) == val(b));
        assert(val(b) == val(c));
    }
}

/// Every pair implies itself.
pub(crate) proof fn lemma_implied_refl(terms: Seq<TermSlot>, h: Seq<(u32, u32)>, a: u32)
    ensures
        implied(terms, h, a, a),
{
}

/// Cut: if `a = b` follows from `h + cs`, and each pair of `cs` follows from `h`, then `a = b`
/// follows from `h`.
pub(crate) proof fn lemma_implied_cut(
    terms: Seq<TermSlot>,
    h: Seq<(u32, u32)>,
    cs: Seq<(u32, u32)>,
    a: u32,
    b: u32,
)
    requires
        implied(terms, h + cs, a, b),
        forall|m: int| #![trigger cs[m]] 0 <= m < cs.len() ==> implied(terms, h, cs[m].0, cs[m].1),
    ensures
        implied(terms, h, a, b),
{
    assert forall|val: spec_fn(u32) -> Value| #[trigger]
        congruent(terms, val) && pairs_hold(val, h) implies val(a) == val(b) by {
        let hc = h + cs;
        assert forall|i: int| #![trigger hc[i]] 0 <= i < hc.len() implies val(hc[i].0) == val(
            hc[i].1,
        ) by {
            if i < h.len() {
                assert(hc[i] == h[i]);
            } else {
                assert(hc[i] == cs[i - h.len()]);
                assert(implied(terms, h, cs[i - h.len()].0, cs[i - h.len()].1));
            }
        }
        assert(pairs_hold(val, hc));
    }
}

/// One edge: if the label of `n`'s edge is among `h`, then `n = parent(n)` follows from `h`.
pub(crate) proof fn lemma_step(f: &ProofForest, n: u32, h: Seq<(u32, u32)>)
    requires
        f.inv(),
        on_path(f.edges_view(), n),
        step_in(f.edges_view(), n, h),
    ensures
        implied(f.slots(), h, n, edge_parent(f.edges_view()[n as int])),
{
    let terms = f.slots();
    let e = f.edges_view()[n as int];
    f.lemma_edge(n);
    let p = edge_parent(e);
    assert forall|val: spec_fn(u32) -> Value| #[trigger]
        congruent(terms, val) && pairs_hold(val, h) implies val(n) == val(p) by {
        match e {
            ProofForestEdge::Equality { term, .. } => {
                let pr = term->Some_0;
                let j = choose|j: int| 0 <= j < h.len() && h[j] == pr;
                assert(h[j] == pr);
            },
            ProofForestEdge::Congruence { pairs, .. } => {
                let ps = pairs@;
                assert forall|i: int| #![trigger ps[i]] 0 <= i < ps.len() implies val(ps[i].0)
                    == val(ps[i].1) by {
                    assert(h.contains(ps[i]));
                    let j = choose|j: int| 0 <= j < h.len() && h[j] == ps[i];
                    assert(h[j] == ps[i]);
                }
                assert(pairs_hold(val, ps));
                if cong_pairs(terms, n, p, ps) {
                    assert(cong_ok(terms, n, p));
                } else {
                    assert(cong_ok(terms, p, n));
                }
            },
            ProofForestEdge::Root { .. } => {},
        }
    }
}

/// A path: if every edge label on the path from `s` to `e` is among `h`, then `s = e` follows
/// from `h`.
pub(crate) proof fn lemma_chain(f: &ProofForest, ns: Seq<u32>, s: u32, e: u32, h: Seq<(u32, u32)>)
    requires
        f.inv(),
        chain(f.edges_view(), ns, s, e),
        forall|k: int| #![trigger ns[k]] 0 <= k < ns.len() ==> step_in(f.edges_view(), ns[k], h),
    ensures
        implied(f.slots(), h, s, e),
    decreases ns.len(),
{
    let edges = f.edges_view();
    if ns.len() == 0 {
        lemma_implied_refl(f.slots(), h, s);
    } else {
        let last = ns.last();
        let init = ns.drop_last();
        assert(ns[ns.len() - 1] == last);
        assert(on_path(edges, last));
        assert(step_in(edges, last, h));
        lemma_step(f, last, h);
        assert(chain(edges, init, s, last)) by {
            if init.len() > 0 {
                assert(init[0] == ns[0]);
                assert(init.last() == ns[ns.len() - 2]);
                assert(on_path(edges, ns[ns.len() - 2]));
            }
            assert forall|k: int| #![trigger init[k]] 0 <= k < init.len() implies on_path(
                edges,
                init[k],
            ) && (k + 1 < init.len() ==> edge_parent(edges[init[k] as int]) == init[k + 1]) by {
                assert(init[k] == ns[k]);
                assert(on_path(edges, ns[k]));
                if k + 1 < init.len() {
                    assert(init[k + 1] == ns[k + 1]);
                }
            }
        }
        assert forall|k: int| #![trigger init[k]] 0 <= k < init.len() implies step_in(
            edges,
            init[k],
            h,
        ) by {
            assert(init[k] == ns[k]);
            assert(step_in(edges, ns[k], h));
        }
        lemma_chain(f, init, s, last, h);
        lemma_implied_trans(f.slots(), h, s, last, e);
    }
}

/// A prefix of a path is a path to the next node.
pub(crate) proof fn lemma_chain_take(edges: Seq<ProofForestEdge>, ns: Seq<u32>, s: u32, e: u32, i: int)
    requires
        chain(edges, ns, s, e),
        0 <= i < ns.len(),
    ensures
        chain(edges, ns.take(i), s, ns[i]),
{
    let t = ns.take(i);
    assert(ns[0] == s);
    if i > 0 {
        assert(t[0] == ns[0]);
        assert(t.last() == ns[i - 1]);
        assert(on_path(edges, ns[i - 1]));
    }
    assert forall|k: int| #![trigger t[k]] 0 <= k < t.len() implies on_path(edges, t[k]) && (k + 1
        < t.len() ==> edge_parent(edges[t[k] as int]) == t[k + 1]) by {
        assert(t[k] == ns[k]);
        assert(on_path(edges, ns[k]));
        if k + 1 < t.len() {
            assert(t[k + 1] == ns[k + 1]);
        }
    }
}

/// The edge of `n` is not a root (`ProofForestEdge::Root`).
fn is_root_at(f: &ProofForest, n: u32) -> (r: bool)
    requires
        f.inv(),
    ensures
        (n as int) < f.len_spec(),
        r == is_root_edge(f.edges_view()[n as int]),
{
    match f.edge(n) {
        ProofForestEdge::Root { .. } => true,
        _ => false,
    }
}

/// The parent of the non-root `n` (`ProofForestEdge::get_parent`).
fn parent_at(f: &ProofForest, n: u32) -> (r: u32)
    requires
        f.inv(),
        on_path(f.edges_view(), n),
    ensures
        r == edge_parent(f.edges_view()[n as int]),
        (r as int) < f.len_spec(),
{
    proof {
        f.lemma_edge(n);
    }
    match f.edge(n) {
        ProofForestEdge::Equality { parent, .. } => *parent,
        ProofForestEdge::Congruence { parent, .. } => *parent,
        ProofForestEdge::Root { .. } => 0,  // unreachable: `n` is not a root
    }
}

/// Append the label of `n`'s edge: its pair to `eqs` (equality edge) or its argument pairs to
/// `cps` (congruence edge).
fn push_label(f: &ProofForest, n: u32, eqs: &mut Vec<(u32, u32)>, cps: &mut Vec<(u32, u32)>)
    requires
        f.inv(),
        on_path(f.edges_view(), n),
    ensures
        final(eqs)@.take(old(eqs)@.len() as int) == old(eqs)@,
        final(cps)@.take(old(cps)@.len() as int) == old(cps)@,
        final(eqs)@.len() >= old(eqs)@.len(),
        final(cps)@.len() >= old(cps)@.len(),
        step_in(f.edges_view(), n, final(eqs)@ + final(cps)@),
{
    let ghost e0 = eqs@;
    let ghost c0 = cps@;
    proof {
        f.lemma_edge(n);
    }
    match f.edge(n) {
        ProofForestEdge::Congruence { pairs, .. } => {
            let mut k: usize = 0;
            while k < pairs.len()
                invariant
                    0 <= k <= pairs@.len(),
                    eqs@ == e0,
                    cps@ == c0 + pairs@.take(k as int),
                decreases pairs@.len() - k,
            {
                cps.push(pairs[k]);
                k = k + 1;
                proof {
                    assert(cps@ =~= c0 + pairs@.take(k as int));
                }
            }
            proof {
                assert(pairs@.take(k as int) =~= pairs@);
                assert(cps@.take(c0.len() as int) =~= c0);
                let h = eqs@ + cps@;
                assert forall|i: int| #![trigger pairs@[i]] 0 <= i < pairs@.len() implies h.contains(
                    pairs@[i],
                ) by {
                    assert(h[e0.len() + c0.len() + i] == pairs@[i]);
                }
            }
        },
        ProofForestEdge::Equality { term, .. } => {
            if let Some(p) = term {
                eqs.push(*p);
                proof {
                    assert(eqs@.take(e0.len() as int) =~= e0);
                    let h = eqs@ + cps@;
                    assert(h[e0.len() as int] == *p);
                }
            }
        },
        ProofForestEdge::Root { .. } => {},
    }
}

/// Labels only accumulate: a step whose label is among the pairs stays so as more pairs are
/// appended.
proof fn lemma_step_in_grow(
    edges: Seq<ProofForestEdge>,
    n: u32,
    e0: Seq<(u32, u32)>,
    c0: Seq<(u32, u32)>,
    e1: Seq<(u32, u32)>,
    c1: Seq<(u32, u32)>,
)
    requires
        step_in(edges, n, e0 + c0),
        e1.take(e0.len() as int) == e0,
        c1.take(c0.len() as int) == c0,
        e1.len() >= e0.len(),
        c1.len() >= c0.len(),
    ensures
        step_in(edges, n, e1 + c1),
{
    lemma_covers_grow(e0, c0, e1, c1);
    let h0 = e0 + c0;
    let h1 = e1 + c1;
    match edges[n as int] {
        ProofForestEdge::Equality { term, .. } => {
            let p = term->Some_0;
            let j = choose|j: int| 0 <= j < h0.len() && h0[j] == p;
            assert(h0[j] == p);
            assert(h1.contains(h0[j]));
        },
        ProofForestEdge::Congruence { pairs, .. } => {
            assert forall|i: int| #![trigger pairs@[i]] 0 <= i < pairs@.len() implies h1.contains(
                pairs@[i],
            ) by {
                assert(h0.contains(pairs@[i]));
                let j = choose|j: int| 0 <= j < h0.len() && h0[j] == pairs@[i];
                assert(h0[j] == pairs@[i]);
                assert(h1.contains(h0[j]));
            }
        },
        ProofForestEdge::Root { .. } => {},
    }
}

/// `e1 + c1` contains every pair of `e0 + c0` when `e1`, `c1` extend `e0`, `c0`.
proof fn lemma_covers_grow(
    e0: Seq<(u32, u32)>,
    c0: Seq<(u32, u32)>,
    e1: Seq<(u32, u32)>,
    c1: Seq<(u32, u32)>,
)
    requires
        e1.take(e0.len() as int) == e0,
        c1.take(c0.len() as int) == c0,
        e1.len() >= e0.len(),
        c1.len() >= c0.len(),
    ensures
        covers(e1 + c1, e0 + c0),
{
    let h0 = e0 + c0;
    let h1 = e1 + c1;
    assert forall|i: int| #![trigger h0[i]] 0 <= i < h0.len() implies h1.contains(h0[i]) by {
        if i < e0.len() {
            assert(e1.take(e0.len() as int)[i] == e1[i]);
            assert(h1[i] == h0[i]);
        } else {
            let k = i - e0.len();
            assert(c1.take(c0.len() as int)[k] == c1[k]);
            assert(h1[e1.len() + k] == h0[i]);
        }
    }
}

/// A sequence covers its prefixes.
proof fn lemma_prefix_covers(p0: Seq<(u32, u32)>, p1: Seq<(u32, u32)>)
    requires
        p1.take(p0.len() as int) == p0,
        p1.len() >= p0.len(),
    ensures
        covers(p1, p0),
{
    assert forall|i: int| #![trigger p0[i]] 0 <= i < p0.len() implies p1.contains(p0[i]) by {
        assert(p1.take(p0.len() as int)[i] == p1[i]);
    }
}

/// Every edge label among `e0 + c0` stays among `e1 + c1` (for the first `n` nodes of `ns`).
proof fn lemma_steps_grow(
    edges: Seq<ProofForestEdge>,
    ns: Seq<u32>,
    n: int,
    e0: Seq<(u32, u32)>,
    c0: Seq<(u32, u32)>,
    e1: Seq<(u32, u32)>,
    c1: Seq<(u32, u32)>,
)
    requires
        0 <= n <= ns.len(),
        forall|k: int| #![trigger ns[k]] 0 <= k < n ==> step_in(edges, ns[k], e0 + c0),
        e1.take(e0.len() as int) == e0,
        c1.take(c0.len() as int) == c0,
        e1.len() >= e0.len(),
        c1.len() >= c0.len(),
    ensures
        forall|k: int| #![trigger ns[k]] 0 <= k < n ==> step_in(edges, ns[k], e1 + c1),
{
    assert forall|k: int| #![trigger ns[k]] 0 <= k < n implies step_in(edges, ns[k], e1 + c1) by {
        lemma_step_in_grow(edges, ns[k], e0, c0, e1, c1);
    }
}

/// The path explanation of `u = v` (`Egraph::leastcommonancestor_helper`): the equality
/// labels on the proof-forest paths from `u` and `v` to their lowest common ancestor, and the
/// argument pairs of the congruence edges there, in path order. `None` if `u` and `v` are not
/// in one tree.
#[verifier::exec_allows_no_decreases_clause]
fn path_explanation(f: &ProofForest, u: u32, v: u32) -> (r: Option<PathLabels>)
    requires
        f.inv(),
    ensures
        r matches Some((eqs, cps)) ==> implied(f.slots(), eqs@ + cps@, u, v),
{
    let ghost edges = f.edges_view();
    let mut visited: FastDeterministicHashSet<u32> = FastDeterministicHashSet::default();
    let mut path_from_u: Vec<u32> = Vec::new();
    let mut curr = u;
    visited.insert(curr);
    while !is_root_at(f, curr)
        invariant
            f.inv(),
            edges == f.edges_view(),
            chain(edges, path_from_u@, u, curr),
            forall|x: u32| #[trigger] visited@.contains(x) <==> (path_from_u@.contains(x) || x == curr),
    {
        let ghost p0 = path_from_u@;
        let ghost c0 = curr;
        path_from_u.push(curr);
        curr = parent_at(f, curr);
        visited.insert(curr);
        proof {
            let p1 = path_from_u@;
            assert(p1.last() == c0);
            assert forall|k: int| #![trigger p1[k]] 0 <= k < p1.len() implies on_path(edges, p1[k])
                && (k + 1 < p1.len() ==> edge_parent(edges[p1[k] as int]) == p1[k + 1]) by {
                if k < p0.len() {
                    assert(p1[k] == p0[k]);
                    if k + 1 < p0.len() {
                        assert(p1[k + 1] == p0[k + 1]);
                    } else if k + 1 < p1.len() {
                        assert(p0.last() == p0[k]);
                    }
                }
            }
            if p0.len() > 0 {
                assert(p1[0] == p0[0]);
            }
            assert(p1[p0.len() as int] == c0);
            assert forall|x: u32| #[trigger] visited@.contains(x) <==> (p1.contains(x) || x
                == curr) by {
                if p0.contains(x) {
                    let j = choose|j: int| 0 <= j < p0.len() && p0[j] == x;
                    assert(p1[j] == x);
                }
                if p1.contains(x) && x != c0 {
                    let j = choose|j: int| 0 <= j < p1.len() && p1[j] == x;
                    assert(j < p0.len());
                    assert(p0[j] == x);
                }
            }
        }
    }
    let ghost root_u = curr;
    let mut path_from_v: Vec<u32> = Vec::new();
    curr = v;
    while !visited.contains(&curr)
        invariant
            f.inv(),
            edges == f.edges_view(),
            chain(edges, path_from_v@, v, curr),
            chain(edges, path_from_u@, u, root_u),
            forall|x: u32| #[trigger] visited@.contains(x) <==> (path_from_u@.contains(x) || x == root_u),
    {
        if is_root_at(f, curr) {
            return None;
        }
        let ghost p0 = path_from_v@;
        let ghost c0 = curr;
        path_from_v.push(curr);
        curr = parent_at(f, curr);
        proof {
            let p1 = path_from_v@;
            assert forall|k: int| #![trigger p1[k]] 0 <= k < p1.len() implies on_path(edges, p1[k])
                && (k + 1 < p1.len() ==> edge_parent(edges[p1[k] as int]) == p1[k + 1]) by {
                if k < p0.len() {
                    assert(p1[k] == p0[k]);
                    if k + 1 < p0.len() {
                        assert(p1[k + 1] == p0[k + 1]);
                    } else if k + 1 < p1.len() {
                        assert(p0.last() == p0[k]);
                    }
                }
            }
            if p0.len() > 0 {
                assert(p1[0] == p0[0]);
            }
            assert(p1[p0.len() as int] == c0);
        }
    }
    let lca = curr;
    proof {
        assert(visited@.contains(lca));
    }

    let mut eqs: Vec<(u32, u32)> = Vec::new();
    let mut cps: Vec<(u32, u32)> = Vec::new();
    let mut i: usize = 0;
    while i < path_from_u.len() && path_from_u[i] != lca
        invariant
            f.inv(),
            edges == f.edges_view(),
            chain(edges, path_from_u@, u, root_u),
            path_from_u@.contains(lca) || lca == root_u,
            chain(edges, path_from_v@, v, lca),
            0 <= i <= path_from_u@.len(),
            forall|k: int| #![trigger path_from_u@[k]] 0 <= k < i ==> path_from_u@[k] != lca,
            forall|k: int|
                #![trigger path_from_u@[k]]
                0 <= k < i ==> step_in(edges, path_from_u@[k], eqs@ + cps@),
        decreases path_from_u@.len() - i,
    {
        let n = path_from_u[i];
        let ghost (e0, c0) = (eqs@, cps@);
        proof {
            assert(on_path(edges, path_from_u@[i as int]));
        }
        push_label(f, n, &mut eqs, &mut cps);
        proof {
            lemma_steps_grow(edges, path_from_u@, i as int, e0, c0, eqs@, cps@);
        }
        i = i + 1;
    }
    let ghost pu = path_from_u@.take(i as int);
    proof {
        if i < path_from_u.len() {
            lemma_chain_take(edges, path_from_u@, u, root_u, i as int);
        } else {
            assert(path_from_u@.take(i as int) =~= path_from_u@);
            if path_from_u@.contains(lca) {
                let j = choose|j: int| 0 <= j < path_from_u@.len() && path_from_u@[j] == lca;
                assert(path_from_u@[j] != lca);
            }
            assert(lca == root_u);
        }
        assert(chain(edges, pu, u, lca));
    }
    let ghost (eu, cu) = (eqs@, cps@);
    let mut j: usize = 0;
    while j < path_from_v.len()
        invariant
            f.inv(),
            edges == f.edges_view(),
            chain(edges, path_from_v@, v, lca),
            0 <= j <= path_from_v@.len(),
            eqs@.take(eu.len() as int) == eu,
            cps@.take(cu.len() as int) == cu,
            eqs@.len() >= eu.len(),
            cps@.len() >= cu.len(),
            forall|k: int|
                #![trigger path_from_v@[k]]
                0 <= k < j ==> step_in(edges, path_from_v@[k], eqs@ + cps@),
        decreases path_from_v@.len() - j,
    {
        let n = path_from_v[j];
        let ghost (e0, c0) = (eqs@, cps@);
        proof {
            assert(on_path(edges, path_from_v@[j as int]));
        }
        push_label(f, n, &mut eqs, &mut cps);
        proof {
            lemma_steps_grow(edges, path_from_v@, j as int, e0, c0, eqs@, cps@);
            assert(eqs@.take(eu.len() as int) =~= eu) by {
                assert(eqs@.take(e0.len() as int) == e0);
                assert(eqs@.take(eu.len() as int) =~= e0.take(eu.len() as int));
            }
            assert(cps@.take(cu.len() as int) =~= cu) by {
                assert(cps@.take(c0.len() as int) == c0);
                assert(cps@.take(cu.len() as int) =~= c0.take(cu.len() as int));
            }
        }
        j = j + 1;
    }
    proof {
        let h = eqs@ + cps@;
        assert forall|k: int| #![trigger pu[k]] 0 <= k < pu.len() implies step_in(edges, pu[k], h) by {
            assert(pu[k] == path_from_u@[k]);
            assert(step_in(edges, path_from_u@[k], eu + cu));
            lemma_step_in_grow(edges, path_from_u@[k], eu, cu, eqs@, cps@);
        }
        lemma_chain(f, pu, u, lca, h);
        lemma_chain(f, path_from_v@, v, lca, h);
        lemma_implied_symm(f.slots(), h, v, lca);
        lemma_implied_trans(f.slots(), h, u, lca, v);
    }
    Some((eqs, cps))
}

/// The hash-set key of `(a, b)` (`key_of`).
fn pair_key(a: u32, b: u32) -> (r: u64)
    ensures
        r == key_of(a, b),
{
    ((a as u64) << 32u64) | (b as u64)
}

/// Popping a step that does not close `p`, or closes it after proving it, keeps a close step's
/// argument pair accounted for.
proof fn lemma_close_ok_pop(terms: Seq<TermSlot>, proof: Seq<(u32, u32)>, w0: Seq<Step>, i: int)
    requires
        0 <= i < w0.len() - 1,
        close_ok(terms, proof, w0, i),
        match w0.last() {
            Step::Close(a, b, _) => implied(terms, proof, a, b),
            Step::Explain(a, b) => implied(terms, proof, norm(a, b).0, norm(a, b).1),
        },
    ensures
        close_ok(terms, proof, w0.drop_last(), i),
{
    let w1 = w0.drop_last();
    assert(w1[i] == w0[i]);
    match w0[i] {
        Step::Close(a, b, cps) => {
            assert forall|m: int| #![trigger cps@[m]] 0 <= m < cps@.len() implies implied(
                terms,
                proof,
                cps@[m].0,
                cps@[m].1,
            ) || has_pending(w1, i, cps@[m]) by {
                let p = cps@[m];
                if !implied(terms, proof, p.0, p.1) {
                    assert(has_pending(w0, i, p));
                    let j = choose|j: int| #![trigger w0[j]] i < j < w0.len() && pending(w0[j], p);
                    if j == w0.len() - 1 {
                        lemma_implied_norm(terms, proof, p.0, p.1);
                        match w0.last() {
                            Step::Close(x, y, _) => {
                                assert((x, y) == norm(p.0, p.1));
                            },
                            Step::Explain(x, y) => {
                                assert(norm(x, y) == norm(p.0, p.1));
                            },
                        }
                    } else {
                        assert(w1[j] == w0[j]);
                    }
                }
            }
        },
        Step::Explain(..) => {},
    }
}

/// Pushing a step keeps the steps below accounted for.
proof fn lemma_close_ok_push(terms: Seq<TermSlot>, proof: Seq<(u32, u32)>, w0: Seq<Step>, s: Step, i: int)
    requires
        0 <= i < w0.len(),
        close_ok(terms, proof, w0, i),
    ensures
        close_ok(terms, proof, w0.push(s), i),
{
    let w1 = w0.push(s);
    assert(w1[i] == w0[i]);
    match w0[i] {
        Step::Close(a, b, cps) => {
            assert forall|m: int| #![trigger cps@[m]] 0 <= m < cps@.len() implies implied(
                terms,
                proof,
                cps@[m].0,
                cps@[m].1,
            ) || has_pending(w1, i, cps@[m]) by {
                let p = cps@[m];
                if !implied(terms, proof, p.0, p.1) {
                    let j = choose|j: int| #![trigger w0[j]] i < j < w0.len() && pending(w0[j], p);
                    assert(w1[j] == w0[j]);
                }
            }
        },
        Step::Explain(..) => {},
    }
}

/// Replacing the top step `Explain(x, y)` by the step `Close(norm(x, y))` keeps the steps below
/// accounted for.
proof fn lemma_close_ok_replace(
    terms: Seq<TermSlot>,
    proof: Seq<(u32, u32)>,
    w0: Seq<Step>,
    s: Step,
    i: int,
)
    requires
        0 <= i < w0.len() - 1,
        close_ok(terms, proof, w0, i),
        w0.last() matches Step::Explain(x, y) ==> is_close_of(s, norm(x, y)),
        w0.last() is Explain,
    ensures
        close_ok(terms, proof, w0.drop_last().push(s), i),
{
    let w1 = w0.drop_last().push(s);
    assert(w1[i] == w0[i]);
    match w0[i] {
        Step::Close(a, b, cps) => {
            assert forall|m: int| #![trigger cps@[m]] 0 <= m < cps@.len() implies implied(
                terms,
                proof,
                cps@[m].0,
                cps@[m].1,
            ) || has_pending(w1, i, cps@[m]) by {
                let p = cps@[m];
                if !implied(terms, proof, p.0, p.1) {
                    let j = choose|j: int| #![trigger w0[j]] i < j < w0.len() && pending(w0[j], p);
                    if j == w0.len() - 1 {
                        assert(w1[j] == s);
                    } else {
                        assert(w1[j] == w0[j]);
                    }
                }
            }
        },
        Step::Explain(..) => {},
    }
}

/// A bigger proof keeps every close step accounted for.
proof fn lemma_close_ok_grow(
    terms: Seq<TermSlot>,
    p0: Seq<(u32, u32)>,
    p1: Seq<(u32, u32)>,
    work: Seq<Step>,
    i: int,
)
    requires
        0 <= i < work.len(),
        close_ok(terms, p0, work, i),
        p1.take(p0.len() as int) == p0,
        p1.len() >= p0.len(),
    ensures
        close_ok(terms, p1, work, i),
{
    match work[i] {
        Step::Close(a, b, cps) => {
            assert(cps@.take(cps@.len() as int) =~= cps@);
            lemma_covers_grow(p0, cps@, p1, cps@);
            lemma_implied_mono(terms, p0 + cps@, p1 + cps@, a, b);
            lemma_prefix_covers(p0, p1);
            assert forall|m: int| #![trigger cps@[m]] 0 <= m < cps@.len() implies implied(
                terms,
                p1,
                cps@[m].0,
                cps@[m].1,
            ) || has_pending(work, i, cps@[m]) by {
                if implied(terms, p0, cps@[m].0, cps@[m].1) {
                    lemma_implied_mono(terms, p0, p1, cps@[m].0, cps@[m].1);
                }
            }
        },
        Step::Explain(..) => {},
    }
}

/// Explain `u = v` (`Egraph::leastcommonancestor`): the equality labels on the proof-forest
/// paths that make `u` and `v` equal, each once, in the order of a depth-first search that
/// visits the argument pairs of congruence edges in order.
#[verifier::exec_allows_no_decreases_clause]
pub(crate) fn explain(f: &ProofForest, u: u32, v: u32) -> (r: Explanation)
    requires
        f.inv(),
    ensures
        r matches Explanation::Equal(eqs) ==> implied(f.slots(), eqs@, u, v),
{
    let ghost terms = f.slots();
    let mut explained: FastDeterministicHashSet<u64> = FastDeterministicHashSet::default();
    let mut open: FastDeterministicHashSet<u64> = FastDeterministicHashSet::default();
    let mut work: Vec<Step> = Vec::new();
    work.push(Step::Explain(u, v));
    let mut final_proof: Vec<(u32, u32)> = Vec::new();
    let mut in_proof: FastDeterministicHashSet<u64> = FastDeterministicHashSet::default();
    let mut first = true;
    let ghost uv = norm(u, v);
    while work.len() > 0
        invariant
            f.inv(),
            terms == f.slots(),
            forall|a: u32, b: u32| #[trigger]
                explained@.contains(key_of(a, b)) ==> implied(terms, final_proof@, a, b),
            forall|a: u32, b: u32| #[trigger]
                in_proof@.contains(key_of(a, b)) ==> final_proof@.contains((a, b)),
            all_close_ok(terms, final_proof@, work@),
            uv == norm(u, v),
            first ==> work@ == seq![Step::Explain(u, v)],
            first ==> explained@ == Set::<u64>::empty(),
            !first ==> explained@.contains(key_of(uv.0, uv.1)) || (work@.len() > 0 && is_close_of(work@[0], uv)),
    {
        let ghost w0 = work@;
        let ghost p0 = final_proof@;
        let step = work.pop().unwrap();
        let ghost w1 = work@;
        proof {
            assert(w1 =~= w0.drop_last());
            assert(step == w0.last());
        }
        let (a, b) = match step {
            Step::Explain(a, b) => (a, b),
            Step::Close(a, b, _g) => {
                let ghost cps = _g@;
                let key = pair_key(a, b);
                open.remove(&key);
                explained.insert(key);
                proof {
                    let t = w0.len() - 1;
                    assert(close_ok(terms, p0, w0, t));
                    assert forall|m: int| #![trigger cps[m]] 0 <= m < cps.len() implies implied(
                        terms,
                        p0,
                        cps[m].0,
                        cps[m].1,
                    ) by {
                        if !implied(terms, p0, cps[m].0, cps[m].1) {
                            assert(has_pending(w0, t, cps[m]));
                        }
                    }
                    lemma_implied_cut(terms, p0, cps, a, b);
                    assert forall|x: u32, y: u32| #[trigger]
                        explained@.contains(key_of(x, y)) implies implied(terms, p0, x, y) by {
                        lemma_key_of(x, y, a, b);
                    }
                    assert forall|i: int| #![trigger w1[i]] 0 <= i < w1.len() implies close_ok(
                        terms,
                        p0,
                        w1,
                        i,
                    ) by {
                        assert(w1[i] == w0[i]);
                        lemma_close_ok_pop(terms, p0, w0, i);
                    }
                    if !first && t == 0 {
                        assert(w0[0] == step);
                    }
                    if !first && t > 0 {
                        assert(w1[0] == w0[0]);
                    }
                }
                continue;
            },
        };
        let (lo, hi) = if a < b {
            (a, b)
        } else {
            (b, a)
        };
        let key = pair_key(lo, hi);
        if explained.contains(&key) {
            proof {
                let t = w0.len() - 1;
                assert(implied(terms, p0, lo, hi));
                assert forall|i: int| #![trigger w1[i]] 0 <= i < w1.len() implies close_ok(
                    terms,
                    p0,
                    w1,
                    i,
                ) by {
                    assert(w1[i] == w0[i]);
                    lemma_close_ok_pop(terms, p0, w0, i);
                }
                if !first && t > 0 {
                    assert(w1[0] == w0[0]);
                }
                if !first && t == 0 {
                    assert(w0[0] == step);
                }
            }
            continue;
        }
        if !open.insert(key) {
            return Explanation::Circular(a, b);
        }
        let path = path_explanation(f, a, b);
        let (equalities, congruence_pairs) = match path {
            None => {
                if first {
                    return Explanation::Unrelated;
                }
                return Explanation::Unexplained(a, b);
            },
            Some(p) => p,
        };
        let ghost eqs = equalities@;
        let ghost cps = congruence_pairs@;
        let mut k: usize = 0;
        while k < equalities.len()
            invariant
                f.inv(),
                terms == f.slots(),
                eqs == equalities@,
                0 <= k <= eqs.len(),
                final_proof@.take(p0.len() as int) == p0,
                final_proof@.len() >= p0.len(),
                forall|x: u32, y: u32| #[trigger]
                    in_proof@.contains(key_of(x, y)) ==> final_proof@.contains((x, y)),
                forall|m: int| #![trigger eqs[m]] 0 <= m < k ==> final_proof@.contains(eqs[m]),
                forall|x: u32, y: u32| #[trigger]
                    explained@.contains(key_of(x, y)) ==> implied(terms, p0, x, y),
                all_close_ok(terms, p0, w0),
                w1 == w0.drop_last(),
                work@ == w1,
                w0.len() > 0,
                w0.last() == Step::Explain(a, b),
                (lo, hi) == norm(a, b),
                first ==> w0 == seq![Step::Explain(u, v)],
                first ==> explained@ == Set::<u64>::empty(),
                !first ==> explained@.contains(key_of(uv.0, uv.1)) || (w0.len() > 0 && is_close_of(w0[0], uv)),
                implied(terms, eqs + cps, a, b),
            decreases eqs.len() - k,
        {
            let e = equalities[k];
            let ghost q0 = final_proof@;
            if in_proof.insert(pair_key(e.0, e.1)) {
                final_proof.push(e);
            }
            proof {
                let q1 = final_proof@;
                assert(q1.take(q0.len() as int) =~= q0);
                assert(q1.take(p0.len() as int) =~= q0.take(p0.len() as int));
                assert forall|x: u32, y: u32| #[trigger] in_proof@.contains(key_of(x, y)) implies q1.contains(
                    (x, y),
                ) by {
                    lemma_key_of(x, y, e.0, e.1);
                    if q0.contains((x, y)) {
                        let j = choose|j: int| 0 <= j < q0.len() && q0[j] == (x, y);
                        assert(q1[j] == (x, y));
                    }
                    if key_of(x, y) == key_of(e.0, e.1) && q1.len() > q0.len() {
                        assert(q1[q0.len() as int] == (x, y));
                    }
                }
                assert forall|m: int| #![trigger eqs[m]] 0 <= m < k + 1 implies q1.contains(eqs[m]) by {
                    if m < k {
                        let j = choose|j: int| 0 <= j < q0.len() && q0[j] == eqs[m];
                        assert(q1[j] == eqs[m]);
                    } else {
                        assert(eqs[m] == e);
                        if q1.len() > q0.len() {
                            assert(q1[q0.len() as int] == e);
                        } else {
                            assert(in_proof@.contains(key_of(e.0, e.1)));
                        }
                    }
                }
            }
            k = k + 1;
        }
        let ghost p1 = final_proof@;
        proof {
            // The pair follows from the bigger proof and its argument pairs.
            let h0 = eqs + cps;
            let h1 = p1 + cps;
            assert forall|i: int| #![trigger h0[i]] 0 <= i < h0.len() implies h1.contains(h0[i]) by {
                if i < eqs.len() {
                    assert(h0[i] == eqs[i]);
                    let j = choose|j: int| 0 <= j < p1.len() && p1[j] == eqs[i];
                    assert(h1[j] == eqs[i]);
                } else {
                    assert(h0[i] == cps[i - eqs.len()]);
                    assert(h1[p1.len() + i - eqs.len()] == cps[i - eqs.len()]);
                }
            }
            lemma_implied_mono(terms, h0, h1, a, b);
            lemma_implied_norm(terms, h1, a, b);
            // The proof grew: everything explained stays explained.
            lemma_prefix_covers(p0, p1);
            assert forall|x: u32, y: u32| #[trigger] explained@.contains(key_of(x, y)) implies implied(
                terms,
                p1,
                x,
                y,
            ) by {
                lemma_implied_mono(terms, p0, p1, x, y);
            }
        }
        let ghost wb = work@;
        work.push(Step::Close(lo, hi, Ghost(cps)));
        let ghost wc = work@;
        proof {
            let t = w0.len() - 1;
            assert(wc =~= w0.drop_last().push(Step::Close(lo, hi, Ghost(cps))));
            assert forall|i: int| #![trigger wc[i]] 0 <= i < t implies close_ok(terms, p1, wc, i) by {
                lemma_close_ok_replace(terms, p0, w0, Step::Close(lo, hi, Ghost(cps)), i);
                lemma_close_ok_grow(terms, p0, p1, wc, i);
            }
        }
        // Push the argument pairs so that the first is explained first.
        let mut m = congruence_pairs.len();
        while m > 0
            invariant
                f.inv(),
                terms == f.slots(),
                cps == congruence_pairs@,
                0 <= m <= cps.len(),
                work@.len() == wc.len() + (cps.len() - m),
                work@.take(wc.len() as int) == wc,
                forall|n: int|
                    #![trigger cps[n]]
                    m <= n < cps.len() ==> work@[wc.len() + cps.len() - 1 - n] == Step::Explain(
                        cps[n].0,
                        cps[n].1,
                    ),
                forall|i: int|
                    #![trigger work@[i]]
                    0 <= i < wc.len() - 1 ==> close_ok(terms, p1, work@, i),
            decreases m,
        {
            m = m - 1;
            let c = congruence_pairs[m];
            let ghost wk = work@;
            work.push(Step::Explain(c.0, c.1));
            proof {
                assert(work@.take(wc.len() as int) =~= wk.take(wc.len() as int));
                assert forall|n: int| #![trigger cps[n]] m <= n < cps.len() implies work@[wc.len()
                    + cps.len() - 1 - n] == Step::Explain(cps[n].0, cps[n].1) by {
                    if n > m {
                        assert(work@[wc.len() + cps.len() - 1 - n] == wk[wc.len() + cps.len() - 1 - n]);
                    }
                }
                assert forall|i: int| #![trigger work@[i]] 0 <= i < wc.len() - 1 implies close_ok(
                    terms,
                    p1,
                    work@,
                    i,
                ) by {
                    assert(close_ok(terms, p1, wk, i));
                    lemma_close_ok_push(terms, p1, wk, Step::Explain(c.0, c.1), i);
                    assert(wk.push(Step::Explain(c.0, c.1)) == work@);
                }
            }
        }
        proof {
            let t = wc.len() - 1;
            let w = work@;
            assert(w[t] == wc[t]);
            assert(w[t] == Step::Close(lo, hi, Ghost(cps)));
            assert(close_ok(terms, p1, w, t)) by {
                assert forall|n: int| #![trigger cps[n]] 0 <= n < cps.len() implies implied(
                    terms,
                    p1,
                    cps[n].0,
                    cps[n].1,
                ) || has_pending(w, t, cps[n]) by {
                    let j = wc.len() + cps.len() - 1 - n;
                    assert(w[j] == Step::Explain(cps[n].0, cps[n].1));
                    assert(pending(w[j], cps[n]));
                }
            }
            assert forall|i: int| #![trigger w[i]] 0 <= i < w.len() implies close_ok(terms, p1, w, i) by {
                if i > t {
                    assert(w[i] matches Step::Explain(..)) by {
                        let n = wc.len() + cps.len() - 1 - i;
                        assert(w[wc.len() + cps.len() - 1 - n] == Step::Explain(cps[n].0, cps[n].1));
                    }
                }
            }
            assert(w[0] == wc[0]);
            if first {
                assert(w0[0] == Step::Explain(u, v));
                assert(t == 0);
                assert(w0.last() == w0[0]);
                assert(w0.last() == Step::Explain(a, b));
                assert(a == u && b == v);
                assert(wc[0] == Step::Close(lo, hi, Ghost(cps)));
                assert(is_close_of(w[0], uv));
            } else if t == 0 {
                assert(w0[0] == step);
                assert(!is_close_of(w0[0], uv));
                assert(explained@.contains(key_of(uv.0, uv.1)));
            } else {
                assert(wc[0] == w0[0]);
                assert(w[0] == w0[0]);
            }
        }
        first = false;
    }
    proof {
        if first {
            assert(work@ == seq![Step::Explain(u, v)]);
        }
        assert(explained@.contains(key_of(uv.0, uv.1)));
        assert(implied(terms, final_proof@, uv.0, uv.1));
        lemma_implied_norm(terms, final_proof@, u, v);
    }
    Explanation::Equal(final_proof)
}

} // verus!
