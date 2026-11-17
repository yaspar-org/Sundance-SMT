// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! E-graph conflicts (verified): what the e-graph reports when a merge or a disequality is
//! inconsistent, together with the facts the conflict clause is proved from.
//!
//! An [`EufConflict`] holds an explanation `eqs` of `a = b` (`implied` over the term slots, as
//! in `explain.rs`), and says how the clause ends ([`Tail`]):
//! * [`Tail::Eq`]: an asserted disequality whose sides are already in one class
//!   (`Egraph::assert_disequal`); the clause is `¬eqs ∨ (= a b)`;
//! * [`Tail::Lit`]`(l)`: a disequality asserted by the literal `l`, which the e-graph recorded
//!   as the claim `(l, a, b)` ("`l` implies `a ≠ b`", `ProofForest::claims`): a stored
//!   disequality violated by a merge (`cc_union`), or a pair of a `distinct` atom that is
//!   already equal (`assert_distinct`); the clause is `¬eqs ∨ ¬l`;
//! * [`Tail::Clash`]: `a` and `b` are two distinct constants (registered as `Op::Constant`); the
//!   clause is `¬eqs`. This covers the `true`/`false` clash.
//!
//! The constructors are the only way to build a conflict, and the fields are private, so
//! `wf()` holds of every conflict (the encapsulation argument S2). `euf::conflict_clause` reads
//! the conflict as a valid clause about terms.

use crate::egraphs::basic::repr::{Op, TermSlot};
use crate::verified::explain::*;
use crate::verified::proof_forest::*;
use vstd::prelude::*;

verus! {

/// How a conflict clause ends, after the negated equations of the explanation.
pub enum Tail {
    /// The equation of the explained pair.
    Eq,
    /// The negation of the literal that asserted the pair's disequality.
    Lit(i32),
    /// Nothing: the pair is two distinct constants.
    Clash,
}

/// The slot of `e` holds a constant (`Egraph::is_constant`).
pub(crate) open spec fn const_slot(terms: Seq<TermSlot>, e: u32) -> bool {
    slot_entry(terms, e) matches Some(en) && en.op is Constant
}

/// `a` and `b` are distinct ids of constants.
pub(crate) open spec fn const_pair(terms: Seq<TermSlot>, a: u32, b: u32) -> bool {
    a != b && const_slot(terms, a) && const_slot(terms, b)
}

/// A conflict of the e-graph (see the module doc).
pub struct EufConflict {
    eqs: Vec<(u32, u32)>,
    a: u32,
    b: u32,
    tail: Tail,
    /// The term slots the explanation was found in.
    slots: Ghost<Seq<TermSlot>>,
    /// The e-graph's disequality claims at that time.
    claims: Ghost<Set<(i32, u32, u32)>>,
}

impl EufConflict {
    pub(crate) closed spec fn eqs(&self) -> Seq<(u32, u32)> {
        self.eqs@
    }

    pub(crate) closed spec fn a(&self) -> u32 {
        self.a
    }

    pub(crate) closed spec fn b(&self) -> u32 {
        self.b
    }

    pub(crate) closed spec fn tail(&self) -> Tail {
        self.tail
    }

    pub(crate) closed spec fn slots(&self) -> Seq<TermSlot> {
        self.slots@
    }

    pub(crate) closed spec fn claims(&self) -> Set<(i32, u32, u32)> {
        self.claims@
    }

    pub(crate) open spec fn wf(&self) -> bool {
        &&& implied(self.slots(), self.eqs(), self.a(), self.b())
        &&& match self.tail() {
            Tail::Eq => true,
            Tail::Lit(l) => self.claims().contains((l, self.a(), self.b())),
            Tail::Clash => const_pair(self.slots(), self.a(), self.b()),
        }
    }

    /// The explanation: pairs of e-graph ids whose equations imply `a = b`.
    pub(crate) fn equalities(&self) -> (r: &Vec<(u32, u32)>)
        ensures
            r@ == self.eqs(),
    {
        &self.eqs
    }

    /// The explained pair `(a, b)`.
    pub(crate) fn disequality(&self) -> (r: (u32, u32))
        ensures
            r == (self.a(), self.b()),
    {
        (self.a, self.b)
    }

    /// The literal that asserted the pair's disequality, for [`Tail::Lit`].
    pub(crate) fn diseq_lit(&self) -> (r: Option<i32>)
        ensures
            r == (match self.tail() {
                Tail::Lit(l) => Some(l),
                _ => None,
            }),
    {
        match self.tail {
            Tail::Lit(l) => Some(l),
            _ => None,
        }
    }

    /// How the clause ends.
    pub(crate) fn tail_ref(&self) -> (r: &Tail)
        ensures
            *r == self.tail(),
    {
        &self.tail
    }
}

/// The result of a conflict check.
pub(crate) enum Check {
    /// No conflict.
    Consistent,
    Conflict(EufConflict),
    /// The explanation of `u = v` failed (`Unrelated`, `Circular` or `Unexplained`); the
    /// e-graph panics.
    Failed(Explanation, u32, u32),
    /// The disequality to explain is not stored; the e-graph panics.
    Missing,
}

/// The slot of `e` holds a constant. Panics if `e` is out of range.
fn is_const(f: &ProofForest, e: u32) -> (r: bool)
    requires
        f.inv(),
    ensures
        r == const_slot(f.slots(), e),
{
    match f.slot(e) {
        TermSlot::Term(en) => match en.op {
            Op::Constant(_) => true,
            _ => false,
        },
        _ => false,
    }
}

/// Append `src` to `dst`.
fn append_pairs(dst: &mut Vec<(u32, u32)>, src: &Vec<(u32, u32)>)
    ensures
        final(dst)@ == old(dst)@ + src@,
{
    let ghost d0 = dst@;
    let mut i: usize = 0;
    while i < src.len()
        invariant
            i <= src@.len(),
            dst@ == d0 + src@.take(i as int),
        decreases src@.len() - i,
    {
        dst.push(src[i]);
        i = i + 1;
        proof {
            assert(dst@ =~= d0 + src@.take(i as int));
        }
    }
    proof {
        assert(src@.take(src@.len() as int) =~= src@);
    }
}

/// A sequence covers its prefixes and its suffixes.
proof fn lemma_covers_concat(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>)
    ensures
        covers(a + b, a),
        covers(a + b, b),
{
    let ab = a + b;
    assert forall|i: int| #![trigger a[i]] 0 <= i < a.len() implies ab.contains(a[i]) by {
        assert(ab[i] == a[i]);
    }
    assert forall|i: int| #![trigger b[i]] 0 <= i < b.len() implies ab.contains(b[i]) by {
        assert(ab[a.len() + i] == b[i]);
    }
}

/// `covers` is transitive.
proof fn lemma_covers_trans(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>, c: Seq<(u32, u32)>)
    requires
        covers(a, b),
        covers(b, c),
    ensures
        covers(a, c),
{
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies a.contains(c[i]) by {
        let j = choose|j: int| 0 <= j < b.len() && b[j] == c[i];
        assert(b[j] == c[i]);
    }
}

/// A hypothesis is implied.
proof fn lemma_implied_hyp(terms: Seq<TermSlot>, h: Seq<(u32, u32)>, i: int)
    requires
        0 <= i < h.len(),
    ensures
        implied(terms, h, h[i].0, h[i].1),
{
    assert forall|val: spec_fn(u32) -> sundance_spec::semantics::Value| #[trigger]
        congruent(terms, val) && pairs_hold(val, h) implies val(h[i].0) == val(h[i].1) by {
    }
}

/// Congruence: if the argument pairs of the congruent applications `a` and `b` are implied,
/// so is `a = b`.
proof fn lemma_implied_cong(terms: Seq<TermSlot>, h: Seq<(u32, u32)>, a: u32, b: u32)
    requires
        cong_ok(terms, a, b),
        forall|m: int|
            #![trigger arg_pairs(terms, a, b)[m]]
            0 <= m < arg_pairs(terms, a, b).len() ==> implied(
                terms,
                h,
                arg_pairs(terms, a, b)[m].0,
                arg_pairs(terms, a, b)[m].1,
            ),
    ensures
        implied(terms, h, a, b),
{
    let ps = arg_pairs(terms, a, b);
    assert forall|val: spec_fn(u32) -> sundance_spec::semantics::Value| #[trigger]
        congruent(terms, val) && pairs_hold(val, h) implies val(a) == val(b) by {
        assert forall|m: int| #![trigger ps[m]] 0 <= m < ps.len() implies val(ps[m].0) == val(
            ps[m].1,
        ) by {
            assert(implied(terms, h, ps[m].0, ps[m].1));
        }
        assert(pairs_hold(val, ps));
    }
}

/// An asserted disequality `t1 ≠ t2` (`Egraph::assert_disequal`): records the claim that
/// `lit` implies it, and reports a conflict if `t1` and `t2` are already in one class. The
/// conflict ends with `¬lit` for a pair of a `distinct` atom, and with the equation `(= t1 t2)`
/// otherwise.
pub(crate) fn diseq_conflict(f: &mut ProofForest, t1: u32, t2: u32, lit: i32, distinct: bool) -> (r:
    Check)
    requires
        old(f).inv(),
    ensures
        old(f).grows_to(&*final(f)),
        final(f).slots() == old(f).slots(),
        final(f).claims() == old(f).claims().insert((lit, t1, t2)),
        r matches Check::Conflict(c) ==> c.wf(),
{
    f.note_diseq(lit, t1, t2);
    match explain(f, t1, t2) {
        Explanation::Equal(eqs) => {
            let tail = if distinct {
                Tail::Lit(lit)
            } else {
                Tail::Eq
            };
            Check::Conflict(
                EufConflict {
                    eqs,
                    a: t1,
                    b: t2,
                    tail,
                    slots: Ghost(f.slots()),
                    claims: Ghost(f.claims()),
                },
            )
        },
        Explanation::Unrelated => Check::Consistent,
        e => Check::Failed(e, t1, t2),
    }
}

/// A stored disequality that a merge violated (`cc_union`): the entry of `root`'s
/// disequalities under `key`, whose two sides are now in one class.
pub(crate) fn stored_conflict(f: &ProofForest, root: u32, key: u32) -> (r: Check)
    requires
        f.inv(),
    ensures
        r matches Check::Conflict(c) ==> c.wf(),
{
    match f.diseq_claim(root, key) {
        None => Check::Missing,
        Some((lit, a, b)) => match explain(f, a, b) {
            Explanation::Equal(eqs) => Check::Conflict(
                EufConflict {
                    eqs,
                    a,
                    b,
                    tail: Tail::Lit(lit),
                    slots: Ghost(f.slots()),
                    claims: Ghost(f.claims()),
                },
            ),
            e => Check::Failed(e, a, b),
        },
    }
}

/// A merge of two classes whose roots are distinct constants (`cc_union`, before the union):
/// the explanation is the path from `x` to its root, the reason for the merge (the pair itself
/// for an equality, the explanations of the argument pairs for a congruence), and the path from
/// `y` to its root, where `(x, y)` are the endpoints of `reason`. `Consistent` if the roots are
/// not distinct constants.
///
/// Call-site obligation (unverified caller `cc_union`), as for `ProofForest::link`: for a
/// congruence, `cong_ok(a, b)`, from the signature table.
pub(crate) fn clash_conflict(f: &ProofForest, reason: UnionReason) -> (r: Check)
    requires
        f.inv(),
        reason matches UnionReason::Congruence(a, b) ==> cong_ok(f.slots(), a, b),
    ensures
        r matches Check::Conflict(c) ==> c.wf(),
{
    let ghost terms = f.slots();
    let (x, y) = match reason {
        UnionReason::Equality(a, b) => (a, b),
        UnionReason::Congruence(a, b) => (a, b),
    };
    let x_root = f.find(x);
    let y_root = f.find(y);
    if x_root == y_root || !is_const(f, x_root) || !is_const(f, y_root) {
        return Check::Consistent;
    }
    let mut eqs: Vec<(u32, u32)> = Vec::new();
    // The path from `x` to its root.
    if x != x_root {
        match explain(f, x, x_root) {
            Explanation::Equal(path) => {
                append_pairs(&mut eqs, &path);
                proof {
                    lemma_covers_concat(Seq::empty(), path@);
                    assert(Seq::<(u32, u32)>::empty() + path@ =~= path@);
                }
            },
            e => {
                return Check::Failed(e, x, x_root);
            },
        }
    }
    let ghost e1 = eqs@;
    proof {
        if x != x_root {
            lemma_implied_mono(terms, e1, e1, x, x_root);
        } else {
            lemma_implied_refl(terms, e1, x);
        }
        lemma_implied_symm(terms, e1, x, x_root);
        assert(implied(terms, e1, x_root, x));
    }
    // The reason for the merge.
    match reason {
        UnionReason::Equality(t1, t2) => {
            eqs.push((t1, t2));
            proof {
                lemma_implied_hyp(terms, eqs@, e1.len() as int);
                assert(eqs@[e1.len() as int] == (t1, t2));
            }
        },
        UnionReason::Congruence(a, b) => {
            let pairs = f.congruence_pairs(a, b);
            let mut k: usize = 0;
            while k < pairs.len()
                invariant
                    f.inv(),
                    terms == f.slots(),
                    k <= pairs@.len(),
                    pairs@ == arg_pairs(terms, a, b),
                    eqs@.take(e1.len() as int) == e1,
                    eqs@.len() >= e1.len(),
                    forall|m: int|
                        #![trigger pairs@[m]]
                        0 <= m < k ==> implied(terms, eqs@, pairs@[m].0, pairs@[m].1),
                decreases pairs@.len() - k,
            {
                let (p, q) = pairs[k];
                let ghost e0 = eqs@;
                match explain(f, p, q) {
                    Explanation::Equal(path) => {
                        append_pairs(&mut eqs, &path);
                        proof {
                            lemma_covers_concat(e0, path@);
                            lemma_implied_mono(terms, path@, eqs@, p, q);
                            assert forall|m: int| #![trigger pairs@[m]] 0 <= m < k + 1 implies implied(
                                terms,
                                eqs@,
                                pairs@[m].0,
                                pairs@[m].1,
                            ) by {
                                if m < k {
                                    lemma_implied_mono(terms, e0, eqs@, pairs@[m].0, pairs@[m].1);
                                }
                            }
                            assert(eqs@.take(e1.len() as int) =~= e1);
                        }
                    },
                    e => {
                        return Check::Failed(e, p, q);
                    },
                }
                k = k + 1;
            }
            proof {
                lemma_implied_cong(terms, eqs@, a, b);
            }
        },
    }
    let ghost e2 = eqs@;
    proof {
        assert(implied(terms, e2, x, y));
        assert(e2.take(e1.len() as int) =~= e1);
        lemma_covers_concat(e1, e2.skip(e1.len() as int));
        assert(e1 + e2.skip(e1.len() as int) =~= e2);
        lemma_implied_mono(terms, e1, e2, x_root, x);
    }
    // The path from `y` to its root.
    if y != y_root {
        match explain(f, y, y_root) {
            Explanation::Equal(path) => {
                append_pairs(&mut eqs, &path);
                proof {
                    lemma_covers_concat(e2, path@);
                    lemma_implied_mono(terms, path@, eqs@, y, y_root);
                }
            },
            e => {
                return Check::Failed(e, y, y_root);
            },
        }
    }
    proof {
        let h = eqs@;
        if y != y_root {
            lemma_covers_concat(e2, h.skip(e2.len() as int));
            assert(e2 + h.skip(e2.len() as int) =~= h);
            lemma_implied_mono(terms, e2, h, x_root, x);
            lemma_implied_mono(terms, e2, h, x, y);
        } else {
            lemma_implied_refl(terms, h, y);
        }
        lemma_implied_trans(terms, h, x_root, x, y);
        lemma_implied_trans(terms, h, x_root, y, y_root);
    }
    Check::Conflict(
        EufConflict {
            eqs,
            a: x_root,
            b: y_root,
            tail: Tail::Clash,
            slots: Ghost(f.slots()),
            claims: Ghost(f.claims()),
        },
    )
}

} // verus!

impl std::fmt::Debug for EufConflict {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "EufConflict {{ equalities: {:?}, disequality: ({}, {}) }}",
            self.eqs, self.a, self.b
        )
    }
}
