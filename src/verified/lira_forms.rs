// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The affine forms of the incremental arithmetic backend's `VarId`s, and the relation each
//! pushed constraint becomes (verified).
//!
//! The backend (`incremental_solver/lira.rs`) reads every `VarId` as an affine form over its
//! internal [`Var`]s ([`Affine`]): a free `VarId` is a fresh variable, a `VarId` registered with a
//! definition is that definition with every `VarId` replaced by its form, `(div a n)` by a
//! non-zero constant `n` is a quotient variable, `(mod a n)` is `a − n·(div a n)`, and any other
//! `div` / `mod` is an opaque variable. A pushed constraint `lhs ⋈ rhs` becomes the relation
//! `Σ terms(lhs − rhs) ⋈ −constant(lhs − rhs)`. [`Forms`] owns the forms, the allocator of the
//! internal variables ([`VarAlloc`]) and the quotient and opaque caches.
//!
//! **What is verified.** Let `w` be values of the `VarId`s that satisfy their definitions in an
//! interpretation `I` (`wdefs_hold`; the translator's values `ArithTranslator::val(I)` do), and
//! value each internal variable by what it stands for (`ival`, the values `lira_val` gives every
//! variable that is not a slack). Then:
//! * each `VarId`'s form has the value `w(v)` (`aff_ok`): by induction on registration, since a
//!   quotient variable is `(div w(a) n)` as `I` has it, and `(mod w(a) n) = w(a) − n·(div w(a) n)`
//!   (`lemma_quotient_row`);
//! * the relation of a pushed constraint holds whenever the constraint does (`link_ok`). Every
//!   relation built is recorded with its literal and the constraint's view (`links`), and
//!   `Forms::lemma_link_val` states it for `lira_val`;
//! * the two relations of every quotient row, `lower ≤ Σ terms ≤ upper` for `0 ≤ a − n·q ≤ |n| − 1`
//!   with `a`'s constant moved to the bounds, hold (`perm_ok`, also by `lemma_quotient_row`). They
//!   are recorded as the permanent relations (`perms`), and `Forms::lemma_perms_val` states it
//!   for `lira_val`. The backend asserts a row's permanent bounds only with the relations
//!   `QuotRow::bound_rels` builds, which are exactly those recorded.
//!
//! The caches are opaque ([`Caches`], wrappers that promise nothing); a variable they return is
//! checked against its origin before it is used.

use crate::arithmetic::incremental_solver::{ArithConstraint, ArithExpr, VarId};
use crate::arithmetic::lia::linear_system::{Constraint, Mon, Rel};
use crate::arithmetic::lia::solver_result::SolverResult;
use crate::arithmetic::lia::types::Rational;
use crate::arithmetic::lia::variables::{Var, VarType};
use crate::utils::DeterministicHashMap;
#[cfg(verus_only)]
use crate::verified::basis::*;
use crate::verified::basis::{NormRel, copy_terms, solver_error};
use crate::verified::dashu_spec::*;
use crate::verified::linear_rel::var_cmp;
#[cfg(verus_only)]
use crate::verified::linear_rel::*;
use crate::verified::lira_vars::*;
#[cfg(verus_only)]
use crate::verified::translation::*;
#[cfg(verus_only)]
use crate::verified::valuation::*;
use dashu::integer::IBig;
use dashu::rational::RBig;
use std::cmp::Ordering;
use sundance_spec::lin::*;
#[cfg(verus_only)]
use sundance_spec::rat::*;
use sundance_spec::rel::RelV;
#[cfg(verus_only)]
use sundance_spec::rel::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
use vstd::prelude::*;

verus! {

broadcast use group_dashu_axioms;

// ---------------------------------------------------------------------------
// Values
// ---------------------------------------------------------------------------

/// `Σ cᵢ·y(xᵢ)` over the first `n` terms.
pub open spec fn asum(y: spec_fn(Var) -> int, ts: Seq<(Var, IBig)>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        asum(y, ts, n - 1) + ibig_val(ts[n - 1].1) * y(ts[n - 1].0)
    }
}

/// The value of each internal variable in `I`, where the `VarId`s have the values `w`: the value
/// of what it stands for (`origin_val`). On every allocated variable that is not a slack, this
/// is the value `lira_val` gives it.
pub open spec fn ival(I: Interp, w: spec_fn(nat) -> int, o: Map<usize, Origin>) -> spec_fn(Var) -> int {
    |v: Var| origin_val(I, w, o[v.id])
}

/// The rational valuation of an integer valuation.
pub open spec fn ratv(y: spec_fn(Var) -> int) -> spec_fn(Var) -> Rat {
    |v: Var| rat(y(v))
}

/// `v` is an allocated `Int` variable that is not a slack: a free variable, a quotient or an
/// opaque `div` / `mod`.
pub open spec fn var_ok(o: Map<usize, Origin>, v: Var) -> bool {
    &&& v.typ == VarType::Int
    &&& o.contains_key(v.id)
    &&& !(o[v.id] is Slack)
}

/// `o2` keeps every origin of `o1` (the allocator only allocates).
pub open spec fn o_grows(o1: Map<usize, Origin>, o2: Map<usize, Origin>) -> bool {
    forall|id: usize| #[trigger] o1.contains_key(id) ==> o2.contains_key(id) && o2[id] == o1[id]
}

/// The values `w` of the `VarId`s satisfy every definition `vdefs` holds.
pub open spec fn wdefs_hold(I: Interp, vdefs: Seq<Option<Lin>>, w: spec_fn(nat) -> int) -> bool {
    forall|v: int| 0 <= v < vdefs.len() ==> (#[trigger] vdefs[v] matches Some(d) ==> lin_val(I, d, w) == w(v as nat))
}

/// Every variable of the relation is `var_ok`.
pub open spec fn rel_vars_ok(o: Map<usize, Origin>, r: RelV<Var>) -> bool {
    forall|i: int| 0 <= i < r.terms.len() ==> var_ok(o, (#[trigger] r.terms[i]).0)
}

/// A pushed literal, the view of its constraint, and the relation it became.
pub type Link = (i32, Con, RelV<Var>);

/// **The relation of a pushed constraint holds whenever the constraint does**, for values of the
/// `VarId`s that satisfy their definitions.
pub open spec fn link_ok(o: Map<usize, Origin>, vdefs: Seq<Option<Lin>>, l: Link) -> bool {
    &&& rel_vars_ok(o, l.2)
    &&& forall|I: Interp, w: spec_fn(nat) -> int|
        #[trigger] wdefs_hold(I, vdefs, w) && con_holds(I, l.1, w) ==> rel_holds(ratv(ival(I, w, o)), l.2)
}

/// No slack of `defs` is a `var_ok` variable: each one is allocated as a slack, or not by the
/// allocator at all.
pub open spec fn slacks_ok(defs: Seq<Def>, o: Map<usize, Origin>) -> bool {
    forall|k: int| 0 <= k < defs.len() ==> (o.contains_key((#[trigger] defs[k]).0.id) ==> o[defs[k].0.id] is Slack)
}

proof fn lemma_asum_prefix(y: spec_fn(Var) -> int, s: Seq<(Var, IBig)>, t: Seq<(Var, IBig)>, n: int)
    requires
        0 <= n <= s.len(),
        n <= t.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] s[j] == t[j],
    ensures
        asum(y, s, n) == asum(y, t, n),
    decreases n,
{
    if n > 0 {
        lemma_asum_prefix(y, s, t, n - 1);
    }
}

/// Appending a term adds its value.
proof fn lemma_asum_push(y: spec_fn(Var) -> int, s: Seq<(Var, IBig)>, x: (Var, IBig))
    ensures
        asum(y, s.push(x), s.len() + 1int) == asum(y, s, s.len() as int) + ibig_val(x.1) * y(x.0),
{
    lemma_asum_prefix(y, s, s.push(x), s.len() as int);
}

/// A sum depends only on the values of its variables.
proof fn lemma_asum_agree(y1: spec_fn(Var) -> int, y2: spec_fn(Var) -> int, ts: Seq<(Var, IBig)>, n: int)
    requires
        n <= ts.len(),
        forall|i: int| 0 <= i < ts.len() ==> y1((#[trigger] ts[i]).0) == y2(ts[i].0),
    ensures
        asum(y1, ts, n) == asum(y2, ts, n),
    decreases n,
{
    if n > 0 {
        lemma_asum_agree(y1, y2, ts, n - 1);
        assert(y1(ts[n - 1].0) == y2(ts[n - 1].0));
    }
}

/// `ival` of a `var_ok` variable does not change as the allocator allocates more.
proof fn lemma_ival_mono(I: Interp, w: spec_fn(nat) -> int, o1: Map<usize, Origin>, o2: Map<usize, Origin>, v: Var)
    requires
        var_ok(o1, v),
        o_grows(o1, o2),
    ensures
        var_ok(o2, v),
        ival(I, w, o1)(v) == ival(I, w, o2)(v),
{
    assert(o1[v.id] == o2[v.id]);
}

/// The definitions of a prefix hold whenever those of the whole do.
pub proof fn lemma_wdefs_prefix(I: Interp, vd1: Seq<Option<Lin>>, vd2: Seq<Option<Lin>>, w: spec_fn(nat) -> int)
    requires
        vd1.is_prefix_of(vd2),
        wdefs_hold(I, vd2, w),
    ensures
        wdefs_hold(I, vd1, w),
{
    assert forall|v: int| 0 <= v < vd1.len() implies (#[trigger] vd1[v] matches Some(d) ==> lin_val(I, d, w) == w(v as nat)) by {
        assert(vd2[v] == vd1[v]);
    }
}

/// A dashu rational equal to an integer is that integer, as a pair (it is reduced).
proof fn lemma_rbig_exact(r: RBig, n: int)
    requires
        req(rbig_view(r), rat(n)),
    ensures
        rbig_view(r) == rat(n),
{
    let x = rbig_view(r);
    axiom_rbig_reduced(r);
    assert(x.num == n * x.den);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n, x.den);
    assert(ris_int(x));
    lemma_reduced_int(x);
}

/// The sum of the monomials of a form, over `ratv(y)`, is the form's integer sum.
proof fn lemma_rsum_mons(y: spec_fn(Var) -> int, ms: Seq<Mon<RBig>>, ts: Seq<(Var, IBig)>, n: int)
    requires
        0 <= n <= ms.len(),
        ms.len() == ts.len(),
        forall|i: int| 0 <= i < ms.len() ==> (#[trigger] ms[i]).var == ts[i].0 && rbig_view(ms[i].coeff) == rat(ibig_val(ts[i].1)),
    ensures
        rsum(ratv(y), mons_view(ms), n) == rat(asum(y, ts, n)),
    decreases n,
{
    if n > 0 {
        lemma_rsum_mons(y, ms, ts, n - 1);
        let m = ms[n - 1];
        assert(mons_view(ms)[n - 1] == mon_view(m));
        let s = asum(y, ts, n - 1);
        let c = ibig_val(ts[n - 1].1);
        let x = y(ts[n - 1].0);
        assert(sundance_spec::rel::tval(ratv(y), mons_view(ms)[n - 1]) == rmul(rat(c), rat(x)));
        let b = rmul(rat(c), rat(x));
        assert(b.num == c * x);
        assert(b.den == 1) by (nonlinear_arith)
            requires
                b.den == 1int * 1int,
        ;
        let sum = radd(rat(s), b);
        assert(sum.num == s * b.den + b.num * 1);
        assert(sum.num == s + c * x) by (nonlinear_arith)
            requires
                sum.num == s * b.den + b.num * 1,
                b.den == 1,
                b.num == c * x,
        ;
        assert(sum.den == 1) by (nonlinear_arith)
            requires
                sum.den == 1 * b.den,
                b.den == 1,
        ;
        assert(sum == rat(s + c * x));
    }
}

// ---------------------------------------------------------------------------
// Affine forms
// ---------------------------------------------------------------------------

/// An affine form `Σ cᵢ·xᵢ + constant` over internal variables. The terms are kept sorted by
/// variable, with no zero coefficient, as the `BTreeMap` this replaces kept them (not part of
/// the proof: a unit test checks it).
pub struct Affine {
    terms: Vec<(Var, IBig)>,
    constant: IBig,
}

impl Affine {
    pub closed spec fn ts(&self) -> Seq<(Var, IBig)> {
        self.terms@
    }

    pub closed spec fn k(&self) -> int {
        ibig_val(self.constant)
    }

    /// The value of the form under `y`.
    pub open spec fn aval(&self, y: spec_fn(Var) -> int) -> int {
        self.k() + asum(y, self.ts(), self.ts().len() as int)
    }

    /// Every variable of the form is `var_ok`.
    pub open spec fn vars_ok(&self, o: Map<usize, Origin>) -> bool {
        forall|i: int| 0 <= i < self.ts().len() ==> var_ok(o, (#[trigger] self.ts()[i]).0)
    }

    /// The value and the variables do not change as the allocator allocates more.
    proof fn lemma_mono(&self, I: Interp, w: spec_fn(nat) -> int, o1: Map<usize, Origin>, o2: Map<usize, Origin>)
        requires
            self.vars_ok(o1),
            o_grows(o1, o2),
        ensures
            self.vars_ok(o2),
            self.aval(ival(I, w, o1)) == self.aval(ival(I, w, o2)),
    {
        assert forall|i: int| 0 <= i < self.ts().len() implies var_ok(o2, (#[trigger] self.ts()[i]).0)
            && ival(I, w, o1)(self.ts()[i].0) == ival(I, w, o2)(self.ts()[i].0) by {
            lemma_ival_mono(I, w, o1, o2, self.ts()[i].0);
        }
        lemma_asum_agree(ival(I, w, o1), ival(I, w, o2), self.ts(), self.ts().len() as int);
    }

    /// The constant `c`.
    fn constant(c: IBig) -> (r: Affine)
        ensures
            r.ts() == Seq::<(Var, IBig)>::empty(),
            r.k() == ibig_val(c),
    {
        Affine { terms: Vec::new(), constant: c }
    }

    /// The variable `v`.
    fn var(v: Var) -> (r: Affine)
        ensures
            forall|y: spec_fn(Var) -> int| #[trigger] r.aval(y) == y(v),
            forall|o: Map<usize, Origin>| var_ok(o, v) ==> #[trigger] r.vars_ok(o),
    {
        let mut terms: Vec<(Var, IBig)> = Vec::new();
        terms.push((v, ibig_one()));
        let r = Affine { terms, constant: ibig_zero() };
        assert forall|y: spec_fn(Var) -> int| #[trigger] r.aval(y) == y(v) by {
            assert(asum(y, r.ts(), 1) == asum(y, r.ts(), 0) + ibig_val(r.ts()[0].1) * y(v));
        }
        r
    }

    /// The form has no variables.
    pub fn is_constant(&self) -> (r: bool)
        ensures
            r == (self.ts().len() == 0),
    {
        self.terms.len() == 0
    }

    /// `self += k·other`: the terms are merged in variable order, and a coefficient that becomes
    /// zero is dropped.
    fn add_scaled(&mut self, other: &Affine, k: &IBig, Ghost(o): Ghost<Map<usize, Origin>>)
        requires
            old(self).vars_ok(o),
            other.vars_ok(o),
        ensures
            final(self).vars_ok(o),
            forall|y: spec_fn(Var) -> int| #[trigger] final(self).aval(y) == old(self).aval(y) + ibig_val(*k) * other.aval(y),
    {
        let ghost a = self.terms@;
        let ghost b = other.terms@;
        let ghost kv = ibig_val(*k);
        let alen = self.terms.len();
        let blen = other.terms.len();
        let mut out: Vec<(Var, IBig)> = Vec::new();
        let mut i: usize = 0;
        let mut j: usize = 0;
        proof {
            assert forall|t: int| 0 <= t < a.len() implies var_ok(o, (#[trigger] a[t]).0) by {
                assert(old(self).ts()[t] == a[t]);
            }
            assert forall|t: int| 0 <= t < b.len() implies var_ok(o, (#[trigger] b[t]).0) by {
                assert(other.ts()[t] == b[t]);
            }
        }
        while i < alen || j < blen
            invariant
                self.terms@ == a,
                other.terms@ == b,
                alen == a.len(),
                blen == b.len(),
                kv == ibig_val(*k),
                i <= alen,
                j <= blen,
                forall|t: int| 0 <= t < a.len() ==> var_ok(o, (#[trigger] a[t]).0),
                forall|t: int| 0 <= t < b.len() ==> var_ok(o, (#[trigger] b[t]).0),
                forall|t: int| 0 <= t < out@.len() ==> var_ok(o, (#[trigger] out@[t]).0),
                forall|y: spec_fn(Var) -> int| #[trigger] asum(y, out@, out@.len() as int) == asum(y, a, i as int) + kv * asum(y, b, j as int),
            decreases alen - i + blen - j,
        {
            let ord = if i < alen && j < blen {
                var_cmp(&self.terms[i].0, &other.terms[j].0)
            } else if i < alen {
                Ordering::Less
            } else {
                Ordering::Greater
            };
            let ghost out0 = out@;
            match ord {
                Ordering::Less => {
                    let v = self.terms[i].0;
                    let c = ibig_clone(&self.terms[i].1);
                    push_term(&mut out, v, c, Ghost(o));
                    proof {
                        assert forall|y: spec_fn(Var) -> int| #[trigger] asum(y, out@, out@.len() as int) == asum(y, a, i + 1) + kv * asum(y, b, j as int) by {
                            assert(asum(y, out0, out0.len() as int) == asum(y, a, i as int) + kv * asum(y, b, j as int));
                        }
                    }
                    i = i + 1;
                },
                Ordering::Greater => {
                    let v = other.terms[j].0;
                    let c = ibig_mul(k, &other.terms[j].1);
                    push_term(&mut out, v, c, Ghost(o));
                    proof {
                        assert forall|y: spec_fn(Var) -> int| #[trigger] asum(y, out@, out@.len() as int) == asum(y, a, i as int) + kv * asum(y, b, j + 1) by {
                            assert(asum(y, out0, out0.len() as int) == asum(y, a, i as int) + kv * asum(y, b, j as int));
                            let cb = ibig_val(b[j as int].1);
                            let x = y(v);
                            let sb = asum(y, b, j as int);
                            assert(kv * (sb + cb * x) == kv * sb + (kv * cb) * x) by (nonlinear_arith);
                        }
                    }
                    j = j + 1;
                },
                Ordering::Equal => {
                    let v = self.terms[i].0;
                    let c = ibig_add(&self.terms[i].1, &ibig_mul(k, &other.terms[j].1));
                    push_term(&mut out, v, c, Ghost(o));
                    proof {
                        assert(a[i as int].0 == b[j as int].0);
                        assert forall|y: spec_fn(Var) -> int| #[trigger] asum(y, out@, out@.len() as int) == asum(y, a, i + 1) + kv * asum(y, b, j + 1) by {
                            assert(asum(y, out0, out0.len() as int) == asum(y, a, i as int) + kv * asum(y, b, j as int));
                            let ca = ibig_val(a[i as int].1);
                            let cb = ibig_val(b[j as int].1);
                            let x = y(v);
                            let sb = asum(y, b, j as int);
                            assert((ca + kv * cb) * x == ca * x + kv * (cb * x)) by (nonlinear_arith);
                            assert(kv * (sb + cb * x) == kv * sb + kv * (cb * x)) by (nonlinear_arith);
                        }
                    }
                    i = i + 1;
                    j = j + 1;
                },
            }
        }
        let ghost k0 = self.k();
        let ghost kb = other.k();
        self.terms = out;
        self.constant = ibig_add(&self.constant, &ibig_mul(k, &other.constant));
        proof {
            assert forall|y: spec_fn(Var) -> int| #[trigger] self.aval(y) == old(self).aval(y) + kv * other.aval(y) by {
                let sa = asum(y, a, a.len() as int);
                let sb = asum(y, b, b.len() as int);
                assert(asum(y, self.ts(), self.ts().len() as int) == sa + kv * sb);
                assert(kv * (kb + sb) == kv * kb + kv * sb) by (nonlinear_arith);
            }
        }
    }

    /// `self += k·v`.
    fn add_term(&mut self, v: Var, k: &IBig, Ghost(o): Ghost<Map<usize, Origin>>)
        requires
            old(self).vars_ok(o),
            var_ok(o, v),
        ensures
            final(self).vars_ok(o),
            forall|y: spec_fn(Var) -> int| #[trigger] final(self).aval(y) == old(self).aval(y) + ibig_val(*k) * y(v),
    {
        let x = Affine::var(v);
        assert(x.vars_ok(o));
        self.add_scaled(&x, k, Ghost(o));
        assert forall|y: spec_fn(Var) -> int| #[trigger] self.aval(y) == old(self).aval(y) + ibig_val(*k) * y(v) by {
            assert(x.aval(y) == y(v));
        }
    }

    /// The terms as monomials with rational coefficients, in order.
    fn monomials(&self) -> (r: Vec<Mon<RBig>>)
        ensures
            r@.len() == self.ts().len(),
            forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).var == self.ts()[i].0 && rbig_view(r@[i].coeff) == rat(ibig_val(self.ts()[i].1)),
    {
        let mut out: Vec<Mon<RBig>> = Vec::new();
        let mut i: usize = 0;
        while i < self.terms.len()
            invariant
                i <= self.terms@.len(),
                out@.len() == i,
                forall|t: int| 0 <= t < i ==> (#[trigger] out@[t]).var == self.ts()[t].0 && rbig_view(out@[t].coeff) == rat(ibig_val(self.ts()[t].1)),
            decreases self.terms@.len() - i,
        {
            let c = rbig_from_ibig(ibig_clone(&self.terms[i].1));
            proof {
                lemma_rbig_exact(c, ibig_val(self.terms@[i as int].1));
            }
            out.push(Mon { var: self.terms[i].0, coeff: c });
            i = i + 1;
        }
        out
    }
}

/// Append `(v, c)` unless `c` is zero.
fn push_term(out: &mut Vec<(Var, IBig)>, v: Var, c: IBig, Ghost(o): Ghost<Map<usize, Origin>>)
    requires
        var_ok(o, v),
        forall|t: int| 0 <= t < old(out)@.len() ==> var_ok(o, (#[trigger] old(out)@[t]).0),
    ensures
        forall|t: int| 0 <= t < final(out)@.len() ==> var_ok(o, (#[trigger] final(out)@[t]).0),
        forall|y: spec_fn(Var) -> int| #[trigger] asum(y, final(out)@, final(out)@.len() as int) == asum(y, old(out)@, old(out)@.len() as int) + ibig_val(c) * y(v),
{
    let ghost cv = ibig_val(c);
    if ibig_eq(&c, &ibig_zero()) {
        assert forall|y: spec_fn(Var) -> int| #[trigger] asum(y, out@, out@.len() as int) == asum(y, old(out)@, old(out)@.len() as int) + cv * y(v) by {
            assert(cv * y(v) == 0);
        }
        return;
    }
    let ghost s = out@;
    out.push((v, c));
    proof {
        assert forall|y: spec_fn(Var) -> int| #[trigger] asum(y, out@, out@.len() as int) == asum(y, s, s.len() as int) + cv * y(v) by {
            lemma_asum_push(y, s, (v, c));
        }
    }
}

// ---------------------------------------------------------------------------
// The caches (opaque)
// ---------------------------------------------------------------------------

/// The quotient and opaque `div` / `mod` caches. Opaque: the wrappers that read them promise
/// nothing, and every variable they return is checked against its origin.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCaches(Caches);

#[verifier::external_body]
fn caches_new() -> Caches {
    Caches::default()
}

#[verifier::external_body]
fn quot_get(c: &Caches, a: VarId, n: &IBig) -> Option<Var> {
    c.quotients.get(&(a, n.clone())).copied()
}

#[verifier::external_body]
fn quot_insert(c: &mut Caches, a: VarId, n: &IBig, q: Var) {
    c.quotients.insert((a, n.clone()), q);
}

#[verifier::external_body]
fn opaque_get(c: &Caches, is_mod: bool, a: VarId, b: VarId) -> Option<Var> {
    if is_mod { c.opaque_mods.get(&(a, b)) } else { c.opaque_divs.get(&(a, b)) }.copied()
}

#[verifier::external_body]
fn opaque_insert(c: &mut Caches, is_mod: bool, a: VarId, b: VarId, v: Var) {
    if is_mod {
        c.opaque_mods.insert((a, b), v);
    } else {
        c.opaque_divs.insert((a, b), v);
    }
}

// ---------------------------------------------------------------------------
// The forms
// ---------------------------------------------------------------------------

/// The definitional row `slack = Σ terms` of a new quotient `q = (div a n)`, with the bounds
/// `lower ≤ slack ≤ upper` (`0 ≤ a − n·q ≤ |n| − 1` with the constant part of `a` moved to the
/// bounds). The caller adds it to the basis, as a permanent row. Its two relations,
/// `lower ≤ Σ terms` and `Σ terms ≤ upper` (`lower_s`, `upper_s`), are over the terms, not the
/// slack; [`Forms`] records both as permanent relations (`perms`) when it builds the row.
pub struct QuotRow {
    slack: Var,
    terms: Vec<Mon<RBig>>,
    lower: RBig,
    upper: RBig,
}

impl QuotRow {
    /// `Σ terms ≥ lower`.
    pub closed spec fn lower_s(&self) -> RelV<Var> {
        RelV { kind: RKind::Ge, terms: mons_view(self.terms@), constant: rbig_view(self.lower) }
    }

    /// `Σ terms ≤ upper`.
    pub closed spec fn upper_s(&self) -> RelV<Var> {
        RelV { kind: RKind::Le, terms: mons_view(self.terms@), constant: rbig_view(self.upper) }
    }

    /// The row's slack.
    pub closed spec fn slack_s(&self) -> Var {
        self.slack
    }

    /// The row's slack.
    pub fn slack(&self) -> (r: Var)
        ensures
            r == self.slack_s(),
    {
        self.slack
    }

    /// The row's terms (the slack's definition), as relation terms.
    pub closed spec fn terms_s(&self) -> Seq<(Var, Rat)> {
        mons_view(self.terms@)
    }

    /// The row's terms (the slack's definition).
    pub fn terms(&self) -> (r: &Vec<Mon<RBig>>)
        ensures
            mons_view(r@) == self.terms_s(),
    {
        &self.terms
    }

    /// The relations of the two permanent bounds, `Σ terms ≥ lower` and `Σ terms ≤ upper`,
    /// each bounded as it is ([`NormRel::exact`]).
    pub fn bound_rels(&self) -> (r: (NormRel, NormRel))
        ensures
            r.0.raw_s() == self.lower_s(),
            r.1.raw_s() == self.upper_s(),
    {
        let ge = Rel { constraint_type: Constraint::Ge, terms: copy_terms(&self.terms), constant: rbig_clone(&self.lower) };
        let le = Rel { constraint_type: Constraint::Le, terms: copy_terms(&self.terms), constant: rbig_clone(&self.upper) };
        (NormRel::exact(ge), NormRel::exact(le))
    }
}

/// `v` is allocated as a slack.
pub open spec fn slack_alloc(o: Map<usize, Origin>, v: Var) -> bool {
    o.contains_key(v.id) && o[v.id] is Slack
}

/// Both relations of every row are in `perms`, and its slack is allocated as a slack.
pub open spec fn rows_ok(rows: Seq<QuotRow>, perms: Set<RelV<Var>>, o: Map<usize, Origin>) -> bool {
    forall|i: int|
        0 <= i < rows.len() ==> perms.contains((#[trigger] rows[i]).lower_s()) && perms.contains(rows[i].upper_s()) && slack_alloc(
            o,
            rows[i].slack_s(),
        )
}

/// `rows_ok` survives more permanent relations and more allocated variables.
pub proof fn lemma_rows_ok_mono(rows: Seq<QuotRow>, p1: Set<RelV<Var>>, p2: Set<RelV<Var>>, o1: Map<usize, Origin>, o2: Map<usize, Origin>)
    requires
        rows_ok(rows, p1, o1),
        p1.subset_of(p2),
        o_grows(o1, o2),
    ensures
        rows_ok(rows, p2, o2),
{
    assert forall|i: int| 0 <= i < rows.len() implies p2.contains((#[trigger] rows[i]).lower_s()) && p2.contains(rows[i].upper_s()) && slack_alloc(
        o2,
        rows[i].slack_s(),
    ) by {
        assert(o1.contains_key(rows[i].slack_s().id));
    }
}

/// **A permanent relation holds** for values of the `VarId`s that satisfy their definitions.
pub open spec fn perm_ok(o: Map<usize, Origin>, vdefs: Seq<Option<Lin>>, r: RelV<Var>) -> bool {
    &&& rel_vars_ok(o, r)
    &&& forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vdefs, w) ==> rel_holds(ratv(ival(I, w, o)), r)
}

/// The `v`-th form has the value `w(v)` whenever `w` satisfies the definitions.
pub open spec fn aff_ok(o: Map<usize, Origin>, vdefs: Seq<Option<Lin>>, a: Affine, v: int) -> bool {
    &&& a.vars_ok(o)
    &&& forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vdefs, w) ==> a.aval(ival(I, w, o)) == w(v as nat)
}

proof fn lemma_aff_ok_mono(o1: Map<usize, Origin>, o2: Map<usize, Origin>, vd1: Seq<Option<Lin>>, vd2: Seq<Option<Lin>>, a: Affine, v: int)
    requires
        aff_ok(o1, vd1, a, v),
        o_grows(o1, o2),
        vd1.is_prefix_of(vd2),
    ensures
        aff_ok(o2, vd2, a, v),
{
    assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd2, w) implies a.aval(ival(I, w, o2)) == w(v as nat) by {
        lemma_wdefs_prefix(I, vd1, vd2, w);
        a.lemma_mono(I, w, o1, o2);
    }
    a.lemma_mono(arbitrary(), arbitrary(), o1, o2);
}

/// A relation over `var_ok` variables keeps its variables and its value as the allocator
/// allocates more.
proof fn lemma_rel_mono(I: Interp, w: spec_fn(nat) -> int, o1: Map<usize, Origin>, o2: Map<usize, Origin>, r: RelV<Var>)
    requires
        rel_vars_ok(o1, r),
        o_grows(o1, o2),
    ensures
        rel_vars_ok(o2, r),
        rel_holds(ratv(ival(I, w, o1)), r) == rel_holds(ratv(ival(I, w, o2)), r),
{
    let ts = r.terms;
    assert forall|i: int| 0 <= i < ts.len() implies var_ok(o2, (#[trigger] ts[i]).0) && ratv(ival(I, w, o1))(ts[i].0) == ratv(ival(I, w, o2))(
        ts[i].0,
    ) by {
        lemma_ival_mono(I, w, o1, o2, ts[i].0);
    }
    lemma_rsum_agree(ratv(ival(I, w, o1)), ratv(ival(I, w, o2)), ts, ts.len() as int);
}

proof fn lemma_link_ok_mono(o1: Map<usize, Origin>, o2: Map<usize, Origin>, vd1: Seq<Option<Lin>>, vd2: Seq<Option<Lin>>, l: Link)
    requires
        link_ok(o1, vd1, l),
        o_grows(o1, o2),
        vd1.is_prefix_of(vd2),
    ensures
        link_ok(o2, vd2, l),
{
    lemma_rel_mono(arbitrary(), arbitrary(), o1, o2, l.2);
    assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd2, w) && con_holds(I, l.1, w) implies rel_holds(
        ratv(ival(I, w, o2)),
        l.2,
    ) by {
        lemma_wdefs_prefix(I, vd1, vd2, w);
        lemma_rel_mono(I, w, o1, o2, l.2);
    }
}

proof fn lemma_perm_ok_mono(o1: Map<usize, Origin>, o2: Map<usize, Origin>, vd1: Seq<Option<Lin>>, vd2: Seq<Option<Lin>>, r: RelV<Var>)
    requires
        perm_ok(o1, vd1, r),
        o_grows(o1, o2),
        vd1.is_prefix_of(vd2),
    ensures
        perm_ok(o2, vd2, r),
{
    lemma_rel_mono(arbitrary(), arbitrary(), o1, o2, r);
    assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd2, w) implies rel_holds(ratv(ival(I, w, o2)), r) by {
        lemma_wdefs_prefix(I, vd1, vd2, w);
        lemma_rel_mono(I, w, o1, o2, r);
    }
}

/// A relation over `var_ok` variables has the same value under `lira_val` as under `ival`, for
/// definitions none of whose slacks is `var_ok`.
proof fn lemma_rel_lira_val(I: Interp, w: spec_fn(nat) -> int, o: Map<usize, Origin>, defs: Seq<Def>, r: RelV<Var>)
    requires
        rel_vars_ok(o, r),
        defs_ord(defs),
        defs_int(defs),
        slacks_ok(defs, o),
    ensures
        rel_holds(lira_val(I, w, o, defs), r) == rel_holds(ratv(ival(I, w, o)), r),
{
    let ts = r.terms;
    let y = lira_val(I, w, o, defs);
    lemma_lira_val(I, w, o, defs);
    assert forall|i: int| 0 <= i < ts.len() implies ratv(ival(I, w, o))((#[trigger] ts[i]).0) == y(ts[i].0) by {
        let v = ts[i].0;
        assert(var_ok(o, v));
        if is_slack(defs, v) {
            let j = choose|j: int| 0 <= j < defs.len() && (#[trigger] defs[j]).0 == v;
            assert(o.contains_key(defs[j].0.id));
        }
    }
    lemma_rsum_agree(ratv(ival(I, w, o)), y, ts, ts.len() as int);
}

/// The backend's `VarId` forms, the allocator of its internal variables, and the caches; with,
/// as ghost state, the definition each `VarId` was registered with, every relation built from a
/// pushed constraint, and the relations of every quotient row built (the permanent relations).
pub struct Forms {
    vars: VarAlloc,
    /// `VarId` → its affine form.
    defs: Vec<Affine>,
    caches: Caches,
    /// The definition each `VarId` was registered with (`None`: a free variable).
    vdefs: Ghost<Seq<Option<Lin>>>,
    /// Every relation built for a pushed constraint, with its literal and the constraint.
    links: Ghost<Seq<Link>>,
    /// The two relations of every quotient row built.
    perms: Ghost<Set<RelV<Var>>>,
}

// `lit` only builds the ghost record of `relation`.
#[allow(unused_variables)]
impl Forms {
    /// What each allocated internal variable stands for.
    pub closed spec fn origins(&self) -> Map<usize, Origin> {
        self.vars.origins()
    }

    /// The form of each `VarId`.
    pub closed spec fn affs(&self) -> Seq<Affine> {
        self.defs@
    }

    /// The definition of each `VarId`, as the translator has it (`opt_view` of what it passed).
    pub closed spec fn vdefs(&self) -> Seq<Option<Lin>> {
        self.vdefs@
    }

    /// Every relation built for a pushed constraint.
    pub closed spec fn links(&self) -> Seq<Link> {
        self.links@
    }

    /// The relations of every quotient row built.
    pub closed spec fn perms(&self) -> Set<RelV<Var>> {
        self.perms@
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.vars.wf()
        &&& self.defs@.len() == self.vdefs@.len()
        &&& forall|v: int| 0 <= v < self.defs@.len() ==> #[trigger] aff_ok(self.origins(), self.vdefs@, self.defs@[v], v)
        &&& forall|k: int| 0 <= k < self.links@.len() ==> #[trigger] link_ok(self.origins(), self.vdefs@, self.links@[k])
        &&& forall|r: RelV<Var>| #[trigger] self.perms@.contains(r) ==> perm_ok(self.origins(), self.vdefs@, r)
    }

    /// Only the allocator changed, and it only allocated.
    pub open spec fn frame(&self, old: Forms) -> bool {
        &&& o_grows(old.origins(), self.origins())
        &&& self.affs() == old.affs()
        &&& self.vdefs() == old.vdefs()
        &&& self.links() == old.links()
        &&& self.perms() == old.perms()
    }

    /// As [`Self::frame`], except that permanent relations may have been added.
    pub open spec fn grows(&self, old: Forms) -> bool {
        &&& o_grows(old.origins(), self.origins())
        &&& self.affs() == old.affs()
        &&& self.vdefs() == old.vdefs()
        &&& self.links() == old.links()
        &&& old.perms().subset_of(self.perms())
    }

    proof fn lemma_frame(a: Forms, b: Forms)
        requires
            a.inv(),
            b.frame(a),
            b.vars.wf(),
            b.defs@.len() == b.vdefs@.len(),
        ensures
            b.inv(),
    {
        assert forall|v: int| 0 <= v < b.defs@.len() implies #[trigger] aff_ok(b.origins(), b.vdefs@, b.defs@[v], v) by {
            assert(aff_ok(a.origins(), a.vdefs@, a.defs@[v], v));
            lemma_aff_ok_mono(a.origins(), b.origins(), a.vdefs@, b.vdefs@, a.defs@[v], v);
        }
        assert forall|k: int| 0 <= k < b.links@.len() implies #[trigger] link_ok(b.origins(), b.vdefs@, b.links@[k]) by {
            assert(link_ok(a.origins(), a.vdefs@, a.links@[k]));
            lemma_link_ok_mono(a.origins(), b.origins(), a.vdefs@, b.vdefs@, a.links@[k]);
        }
        assert forall|r: RelV<Var>| #[trigger] b.perms@.contains(r) implies perm_ok(b.origins(), b.vdefs@, r) by {
            assert(perm_ok(a.origins(), a.vdefs@, r));
            lemma_perm_ok_mono(a.origins(), b.origins(), a.vdefs@, b.vdefs@, r);
        }
    }

    /// Each `VarId` has a form and a definition.
    pub proof fn lemma_lens(&self)
        requires
            self.inv(),
        ensures
            self.affs().len() == self.vdefs().len(),
    {
    }

    /// Ids `0` and `1` are never allocated: they are left to the caller (the seed row).
    pub proof fn lemma_reserved(&self)
        requires
            self.inv(),
        ensures
            forall|id: usize| #[trigger] self.origins().contains_key(id) ==> id >= 2,
    {
        self.vars.lemma_reserved();
    }

    /// No `VarId`s yet. Internal ids 0 and 1 are left to the caller (the seed row).
    pub fn new() -> (r: Forms)
        ensures
            r.inv(),
            r.affs().len() == 0,
            r.links().len() == 0,
            r.vdefs().len() == 0,
            r.perms() == Set::<RelV<Var>>::empty(),
            r.origins() == Map::<usize, Origin>::empty(),
    {
        Forms {
            vars: VarAlloc::new(2),
            defs: Vec::new(),
            caches: caches_new(),
            vdefs: Ghost(Seq::empty()),
            links: Ghost(Seq::empty()),
            perms: Ghost(Set::empty()),
        }
    }

    /// The form of `v`, if it is registered.
    fn affine(&self, v: VarId) -> (r: Option<&Affine>)
        ensures
            r matches Some(a) ==> (v as int) < self.affs().len() && *a == self.affs()[v as int],
            r is None ==> (v as int) >= self.affs().len(),
    {
        if (v as usize) < self.defs.len() {
            Some(&self.defs[v as usize])
        } else {
            None
        }
    }

    /// A fresh slack variable.
    pub fn fresh_slack(&mut self) -> (r: SolverResult<Var>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).frame(*old(self)),
            r matches Ok(v) ==> final(self).origins() == old(self).origins().insert(v.id, Origin::Slack) && !old(self).origins().contains_key(v.id),
    {
        let r = self.vars.fresh_slack();
        proof {
            Self::lemma_frame(*old(self), *self);
        }
        r
    }

    /// The value of `b`'s form, if it is a non-zero constant.
    fn constant_divisor(&self, b: VarId) -> (r: Option<IBig>)
        requires
            (b as int) < self.affs().len(),
        ensures
            r matches Some(n) ==> self.affs()[b as int].ts().len() == 0 && ibig_val(n) == self.affs()[b as int].k() && ibig_val(n) != 0,
    {
        let d = &self.defs[b as usize];
        if d.is_constant() && !ibig_eq(&d.constant, &ibig_zero()) {
            Some(ibig_clone(&d.constant))
        } else {
            None
        }
    }

    /// The opaque variable for `(div a b)` (`is_mod` false) or `(mod a b)`, created on first use.
    fn opaque(&mut self, is_mod: bool, a: VarId, b: VarId) -> (r: SolverResult<Var>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).frame(*old(self)),
            r matches Ok(v) ==> var_ok(final(self).origins(), v) && final(self).origins()[v.id] == Origin::Opaque(is_mod, a, b),
    {
        if let Some(v) = opaque_get(&self.caches, is_mod, a, b) {
            let ok = match self.vars.origin_of(v.id) {
                Some(Origin::Opaque(m, a2, b2)) => matches!(v.typ, VarType::Int) && *m == is_mod && *a2 == a && *b2 == b,
                _ => false,
            };
            if ok {
                return Ok(v);
            }
            return Err(solver_error("lira-inc: an opaque div/mod cache entry with another origin"));
        }
        let ghost s0 = *self;
        let v = self.vars.fresh_opaque(is_mod, a, b);
        proof {
            Self::lemma_frame(s0, *self);
        }
        let v = v?;
        opaque_insert(&mut self.caches, is_mod, a, b, v);
        proof {
            Self::lemma_frame(s0, *self);
        }
        Ok(v)
    }

    /// The quotient variable `q = (div a n)`, `n` a non-zero constant, created on first use; a new
    /// one comes with its row `0 ≤ a − n·q ≤ |n| − 1`, pushed to `rows`, whose two relations
    /// become permanent relations.
    fn quotient(&mut self, a: VarId, n: &IBig, rows: &mut Vec<QuotRow>) -> (r: SolverResult<Var>)
        requires
            old(self).inv(),
            (a as int) < old(self).affs().len(),
            ibig_val(*n) != 0,
            rows_ok(old(rows)@, old(self).perms(), old(self).origins()),
        ensures
            final(self).inv(),
            final(self).grows(*old(self)),
            rows_ok(final(rows)@, final(self).perms(), final(self).origins()),
            r matches Ok(q) ==> var_ok(final(self).origins(), q) && (final(self).origins()[q.id] matches Origin::Quot(a2, n2) && a2 == a
                && ibig_val(n2) == ibig_val(*n)),
    {
        if let Some(q) = quot_get(&self.caches, a, n) {
            let ok = match self.vars.origin_of(q.id) {
                Some(Origin::Quot(a2, n2)) => matches!(q.typ, VarType::Int) && *a2 == a && ibig_eq(n2, n),
                _ => false,
            };
            if ok {
                return Ok(q);
            }
            return Err(solver_error("lira-inc: a quotient cache entry with another origin"));
        }
        let ghost s0 = *self;
        let q = self.vars.fresh_quotient(a, ibig_clone(n));
        proof {
            Self::lemma_frame(s0, *self);
        }
        let q = q?;
        let ghost o1 = self.origins();
        let ghost fa = s0.defs@[a as int];
        proof {
            assert(var_ok(o1, q));
            assert(aff_ok(s0.origins(), s0.vdefs@, fa, a as int));
            fa.lemma_mono(arbitrary(), arbitrary(), s0.origins(), o1);
        }
        // r = a − n·q; the row's slack is r minus its constant part.
        let mut r = Affine::constant(ibig_zero());
        r.add_scaled(&self.defs[a as usize], &ibig_one(), Ghost(o1));
        r.add_term(q, &ibig_neg(n), Ghost(o1));
        let abs_n = ibig_abs(n);
        let lower = rbig_from_ibig(ibig_neg(&r.constant));
        let upper = rbig_from_ibig(ibig_sub(&ibig_sub(&abs_n, &ibig_one()), &r.constant));
        proof {
            lemma_rbig_exact(lower, -r.k());
            lemma_rbig_exact(upper, ibig_val(abs_n) - 1 - r.k());
        }
        let ghost s1 = *self;
        let slack = self.vars.fresh_slack();
        proof {
            Self::lemma_frame(s1, *self);
        }
        let slack = slack?;
        let row = QuotRow { slack, terms: r.monomials(), lower, upper };
        quot_insert(&mut self.caches, a, n, q);
        let ghost s2 = *self;
        let ghost o = self.origins();
        proof {
            Self::lemma_frame(s1, s2);
            assert(o[q.id] == o1[q.id]);
            // Both relations hold: `Σ terms = (a − n·q) − k`, and `0 ≤ a − n·q ≤ |n| − 1`.
            let ms = row.terms@;
            let ts = r.ts();
            let nv = ibig_val(*n);
            let an = ibig_val(abs_n);
            let k = r.k();
            assert forall|i: int| 0 <= i < ms.len() implies var_ok(o, (#[trigger] mons_view(ms)[i]).0) by {
                assert(mons_view(ms)[i] == mon_view(ms[i]));
                assert(var_ok(o1, ts[i].0));
                lemma_ival_mono(arbitrary(), arbitrary(), o1, o, ts[i].0);
            }
            assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, s2.vdefs@, w) implies rel_holds(
                ratv(ival(I, w, o)),
                row.lower_s(),
            ) && rel_holds(ratv(ival(I, w, o)), row.upper_s()) by {
                let y1 = ival(I, w, o1);
                let y = ival(I, w, o);
                fa.lemma_mono(I, w, s0.origins(), o1);
                let wa = w(a as nat);
                assert(fa.aval(y1) == wa);
                let d = smt_div(I, wa, nv);
                assert(y1(q) == d);
                lemma_quotient_row(I, wa, nv);
                assert(r.aval(y1) == wa - nv * d) by (nonlinear_arith)
                    requires
                        r.aval(y1) == 0 + 1 * wa + (-nv) * d,
                ;
                let sum = asum(y1, ts, ts.len() as int);
                assert(0 <= k + sum <= an - 1);
                assert forall|i: int| 0 <= i < ts.len() implies y1((#[trigger] ts[i]).0) == y(ts[i].0) by {
                    lemma_ival_mono(I, w, o1, o, ts[i].0);
                }
                lemma_asum_agree(y1, y, ts, ts.len() as int);
                lemma_rsum_mons(y, ms, ts, ms.len() as int);
                assert(lsum(ratv(y), mons_view(ms)) == rat(sum));
                lemma_rat_int(-k, sum);
                lemma_rat_int(sum, an - 1 - k);
            }
        }
        rows.push(row);
        self.perms = Ghost(self.perms@.insert(row.lower_s()).insert(row.upper_s()));
        proof {
            assert forall|x: RelV<Var>| #[trigger] self.perms@.contains(x) implies perm_ok(self.origins(), self.vdefs@, x) by {
                if x != row.lower_s() && x != row.upper_s() {
                    assert(s2.perms@.contains(x));
                }
            }
            lemma_rows_ok_mono(old(rows)@, s0.perms(), s0.perms(), s0.origins(), o);
            assert forall|i: int| 0 <= i < rows@.len() implies self.perms@.contains((#[trigger] rows@[i]).lower_s()) && self.perms@.contains(
                rows@[i].upper_s(),
            ) && slack_alloc(self.origins(), rows@[i].slack_s()) by {
                if i < rows@.len() - 1 {
                    assert(rows@[i] == old(rows)@[i]);
                }
            }
        }
        Ok(q)
    }

    /// The form of `e`: each `VarId` replaced by its form, each `div` / `mod` by a quotient or
    /// an opaque variable. New quotients' rows are pushed to `rows`. An error if `e` mentions an
    /// unregistered `VarId`.
    fn expr_to_affine(&mut self, e: &ArithExpr, rows: &mut Vec<QuotRow>) -> (r: SolverResult<Affine>)
        requires
            old(self).inv(),
            rows_ok(old(rows)@, old(self).perms(), old(self).origins()),
        ensures
            final(self).inv(),
            final(self).grows(*old(self)),
            rows_ok(final(rows)@, final(self).perms(), final(self).origins()),
            r matches Ok(x) ==> {
                &&& x.vars_ok(final(self).origins())
                &&& lin_below(expr_view(*e), final(self).affs().len())
                &&& forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, final(self).vdefs(), w) ==> x.aval(ival(I, w, final(self).origins()))
                    == lin_val(I, expr_view(*e), w)
            },
    {
        let ghost ev = expr_view(*e);
        let ghost vd = self.vdefs@;
        let ghost len = self.defs@.len();
        let mut out = Affine::constant(ibig_clone(&e.constant));
        let mut i: usize = 0;
        while i < e.terms.len()
            invariant
                self.inv(),
                self.grows(*old(self)),
                rows_ok(rows@, self.perms(), self.origins()),
                vd == self.vdefs@,
                len == self.defs@.len(),
                ev == expr_view(*e),
                i <= e.terms@.len(),
                out.vars_ok(self.origins()),
                forall|t: int| 0 <= t < i ==> (#[trigger] e.terms@[t]).0 < len,
                forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd, w) ==> out.aval(ival(I, w, self.origins())) == ev.constant + tsum(ev.terms, w, i as int),
            decreases e.terms@.len() - i,
        {
            let v = e.terms[i].0;
            let ghost out0 = out;
            match self.affine(v) {
                None => {
                    return Err(solver_error("lira-inc: unregistered VarId"));
                },
                Some(d) => {
                    proof {
                        assert(aff_ok(self.origins(), vd, self.defs@[v as int], v as int));
                    }
                    out.add_scaled(d, &e.terms[i].1, Ghost(self.origins()));
                    proof {
                        assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd, w) implies out.aval(ival(I, w, self.origins()))
                            == ev.constant + tsum(ev.terms, w, i + 1) by {
                            assert(ev.terms[i as int] == (v as nat, ibig_val(e.terms@[i as int].1)));
                        }
                    }
                },
            }
            i = i + 1;
        }
        let mut j: usize = 0;
        while j < e.divs.len()
            invariant
                self.inv(),
                self.grows(*old(self)),
                rows_ok(rows@, self.perms(), self.origins()),
                vd == self.vdefs@,
                len == self.defs@.len(),
                ev == expr_view(*e),
                j <= e.divs@.len(),
                out.vars_ok(self.origins()),
                forall|t: int| 0 <= t < e.terms@.len() ==> (#[trigger] e.terms@[t]).0 < len,
                forall|t: int| 0 <= t < j ==> (#[trigger] e.divs@[t]).0 < len && e.divs@[t].1 < len,
                forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd, w) ==> out.aval(ival(I, w, self.origins())) == ev.constant + tsum(
                    ev.terms,
                    w,
                    ev.terms.len() as int,
                ) + dsum(I, ev.divs, w, false, j as int),
            decreases e.divs@.len() - j,
        {
            let a = e.divs[j].0;
            let b = e.divs[j].1;
            if (a as usize) >= self.defs.len() || (b as usize) >= self.defs.len() {
                return Err(solver_error("lira-inc: unregistered VarId"));
            }
            self.dm_step(&mut out, false, a, b, &e.divs[j].2, rows)?;
            proof {
                assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd, w) implies out.aval(ival(I, w, self.origins())) == ev.constant
                    + tsum(ev.terms, w, ev.terms.len() as int) + dsum(I, ev.divs, w, false, j + 1) by {
                    assert(ev.divs[j as int] == (a as nat, b as nat, ibig_val(e.divs@[j as int].2)));
                }
            }
            j = j + 1;
        }
        let mut m: usize = 0;
        while m < e.mods.len()
            invariant
                self.inv(),
                self.grows(*old(self)),
                rows_ok(rows@, self.perms(), self.origins()),
                vd == self.vdefs@,
                len == self.defs@.len(),
                ev == expr_view(*e),
                m <= e.mods@.len(),
                out.vars_ok(self.origins()),
                forall|t: int| 0 <= t < e.terms@.len() ==> (#[trigger] e.terms@[t]).0 < len,
                forall|t: int| 0 <= t < e.divs@.len() ==> (#[trigger] e.divs@[t]).0 < len && e.divs@[t].1 < len,
                forall|t: int| 0 <= t < m ==> (#[trigger] e.mods@[t]).0 < len && e.mods@[t].1 < len,
                forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd, w) ==> out.aval(ival(I, w, self.origins())) == ev.constant + tsum(
                    ev.terms,
                    w,
                    ev.terms.len() as int,
                ) + dsum(I, ev.divs, w, false, ev.divs.len() as int) + dsum(I, ev.mods, w, true, m as int),
            decreases e.mods@.len() - m,
        {
            let a = e.mods[m].0;
            let b = e.mods[m].1;
            if (a as usize) >= self.defs.len() || (b as usize) >= self.defs.len() {
                return Err(solver_error("lira-inc: unregistered VarId"));
            }
            self.dm_step(&mut out, true, a, b, &e.mods[m].2, rows)?;
            proof {
                assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd, w) implies out.aval(ival(I, w, self.origins())) == ev.constant
                    + tsum(ev.terms, w, ev.terms.len() as int) + dsum(I, ev.divs, w, false, ev.divs.len() as int) + dsum(I, ev.mods, w, true, m + 1) by {
                    assert(ev.mods[m as int] == (a as nat, b as nat, ibig_val(e.mods@[m as int].2)));
                }
            }
            m = m + 1;
        }
        proof {
            assert forall|t: int| 0 <= t < ev.terms.len() implies #[trigger] ev.terms[t].0 < len by {
                assert(e.terms@[t].0 < len);
            }
            assert forall|t: int| 0 <= t < ev.divs.len() implies #[trigger] ev.divs[t].0 < len && ev.divs[t].1 < len by {
                assert(e.divs@[t].0 < len && e.divs@[t].1 < len);
            }
            assert forall|t: int| 0 <= t < ev.mods.len() implies #[trigger] ev.mods[t].0 < len && ev.mods[t].1 < len by {
                assert(e.mods@[t].0 < len && e.mods@[t].1 < len);
            }
        }
        Ok(out)
    }

    /// `out += c·(div a b)` (`is_mod` false) or `out += c·(mod a b)`: by the quotient
    /// `q = (div a n)` if `b`'s form is a non-zero constant `n` (`mod` as `a − n·q`), by an opaque
    /// variable otherwise.
    fn dm_step(&mut self, out: &mut Affine, is_mod: bool, a: VarId, b: VarId, c: &IBig, rows: &mut Vec<QuotRow>) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
            (a as int) < old(self).affs().len(),
            (b as int) < old(self).affs().len(),
            old(out).vars_ok(old(self).origins()),
            rows_ok(old(rows)@, old(self).perms(), old(self).origins()),
        ensures
            final(self).inv(),
            final(self).grows(*old(self)),
            rows_ok(final(rows)@, final(self).perms(), final(self).origins()),
            r is Ok ==> {
                &&& final(out).vars_ok(final(self).origins())
                &&& forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, final(self).vdefs(), w) ==> final(out).aval(
                    ival(I, w, final(self).origins()),
                ) == old(out).aval(ival(I, w, old(self).origins())) + ibig_val(*c) * divmod(I, is_mod, w(a as nat), w(b as nat))
            },
    {
        let ghost o0 = self.origins();
        let ghost vd = self.vdefs@;
        let ghost out0 = *out;
        match self.constant_divisor(b) {
            None => {
                let v = self.opaque(is_mod, a, b)?;
                let ghost o1 = self.origins();
                proof {
                    out0.lemma_mono(arbitrary(), arbitrary(), o0, o1);
                }
                out.add_term(v, c, Ghost(o1));
                proof {
                    assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd, w) implies out.aval(ival(I, w, o1)) == out0.aval(
                        ival(I, w, o0),
                    ) + ibig_val(*c) * divmod(I, is_mod, w(a as nat), w(b as nat)) by {
                        out0.lemma_mono(I, w, o0, o1);
                    }
                }
            },
            Some(n) => {
                let q = self.quotient(a, &n, rows)?;
                let ghost o1 = self.origins();
                proof {
                    out0.lemma_mono(arbitrary(), arbitrary(), o0, o1);
                    assert(aff_ok(o1, vd, self.defs@[b as int], b as int));
                }
                if is_mod {
                    // mod(a, n) = a − n·q
                    proof {
                        assert(aff_ok(o1, vd, self.defs@[a as int], a as int));
                    }
                    out.add_scaled(&self.defs[a as usize], c, Ghost(o1));
                    out.add_term(q, &ibig_neg(&ibig_mul(c, &n)), Ghost(o1));
                    proof {
                        assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd, w) implies out.aval(ival(I, w, o1)) == out0.aval(
                            ival(I, w, o0),
                        ) + ibig_val(*c) * divmod(I, is_mod, w(a as nat), w(b as nat)) by {
                            out0.lemma_mono(I, w, o0, o1);
                            let nv = ibig_val(n);
                            let cv = ibig_val(*c);
                            let wa = w(a as nat);
                            assert(self.defs@[b as int].aval(ival(I, w, o1)) == w(b as nat));
                            assert(w(b as nat) == nv);
                            let d = smt_div(I, wa, nv);
                            assert(ival(I, w, o1)(q) == d);
                            lemma_quotient_row(I, wa, nv);
                            assert(cv * wa + (-(cv * nv)) * d == cv * (wa - nv * d)) by (nonlinear_arith);
                        }
                    }
                } else {
                    // div(a, n) = q
                    out.add_term(q, c, Ghost(o1));
                    proof {
                        assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd, w) implies out.aval(ival(I, w, o1)) == out0.aval(
                            ival(I, w, o0),
                        ) + ibig_val(*c) * divmod(I, is_mod, w(a as nat), w(b as nat)) by {
                            out0.lemma_mono(I, w, o0, o1);
                            assert(self.defs@[b as int].aval(ival(I, w, o1)) == w(b as nat));
                            assert(ival(I, w, o1)(q) == smt_div(I, w(a as nat), ibig_val(n)));
                        }
                    }
                }
            },
        }
        Ok(())
    }

    /// Register a `VarId` with the definition `def` (`None`: a free variable); it is the next
    /// one. New quotients' rows are pushed to `rows`. An error if `def` mentions an unregistered
    /// `VarId`.
    pub fn register(&mut self, def: Option<ArithExpr>, rows: &mut Vec<QuotRow>) -> (r: SolverResult<VarId>)
        requires
            old(self).inv(),
            rows_ok(old(rows)@, old(self).perms(), old(self).origins()),
        ensures
            final(self).inv(),
            rows_ok(final(rows)@, final(self).perms(), final(self).origins()),
            old(self).perms().subset_of(final(self).perms()),
            o_grows(old(self).origins(), final(self).origins()),
            final(self).links() == old(self).links(),
            r matches Ok(v) ==> v as int == old(self).affs().len() && final(self).vdefs() == old(self).vdefs().push(opt_view(def)),
            r is Err ==> final(self).vdefs() == old(self).vdefs(),
    {
        let len = self.defs.len();
        if len > u32::MAX as usize {
            return Err(solver_error("lira-inc: out of VarIds"));
        }
        let var_id = len as VarId;
        let ghost s0 = *self;
        let ghost vd = self.vdefs@;
        let ghost vd2 = vd.push(opt_view(def));
        let affine = match &def {
            Some(d) => self.expr_to_affine(d, rows)?,
            None => {
                let x = self.vars.fresh_free(var_id);
                proof {
                    Self::lemma_frame(s0, *self);
                }
                let x = x?;
                Affine::var(x)
            },
        };
        let ghost s1 = *self;
        let ghost o = self.origins();
        proof {
            // The new form has the value of its `VarId`.
            assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd2, w) implies affine.aval(ival(I, w, o)) == w(len as nat) by {
                lemma_wdefs_prefix(I, vd, vd2, w);
                assert(vd2[len as int] == opt_view(def));
            }
            assert(aff_ok(o, vd2, affine, len as int));
        }
        self.defs.push(affine);
        self.vdefs = Ghost(vd2);
        proof {
            assert forall|v: int| 0 <= v < self.defs@.len() implies #[trigger] aff_ok(self.origins(), self.vdefs@, self.defs@[v], v) by {
                if v < len {
                    assert(aff_ok(s1.origins(), vd, s1.defs@[v], v));
                    lemma_aff_ok_mono(o, o, vd, vd2, s1.defs@[v], v);
                }
            }
            assert forall|k: int| 0 <= k < self.links@.len() implies #[trigger] link_ok(self.origins(), self.vdefs@, self.links@[k]) by {
                assert(link_ok(o, vd, s1.links@[k]));
                lemma_link_ok_mono(o, o, vd, vd2, s1.links@[k]);
            }
            assert forall|x: RelV<Var>| #[trigger] self.perms@.contains(x) implies perm_ok(self.origins(), self.vdefs@, x) by {
                assert(perm_ok(o, vd, x));
                lemma_perm_ok_mono(o, o, vd, vd2, x);
            }
        }
        Ok(var_id)
    }

    /// The relation of the constraint `c` of literal `lit`: `Σ terms(lhs − rhs) ⋈ −constant(lhs −
    /// rhs)`, recorded in `links`. New quotients' rows are pushed to `rows`. An error if `c`
    /// mentions an unregistered `VarId`.
    pub fn relation(&mut self, c: &ArithConstraint, lit: i32, rows: &mut Vec<QuotRow>) -> (r: SolverResult<Rel<RBig>>)
        requires
            old(self).inv(),
            rows_ok(old(rows)@, old(self).perms(), old(self).origins()),
        ensures
            final(self).inv(),
            rows_ok(final(rows)@, final(self).perms(), final(self).origins()),
            old(self).perms().subset_of(final(self).perms()),
            o_grows(old(self).origins(), final(self).origins()),
            final(self).affs() == old(self).affs(),
            final(self).vdefs() == old(self).vdefs(),
            r matches Ok(rel) ==> final(self).links() == old(self).links().push((lit, con_view(*c), rel_view(rel))),
            r is Err ==> final(self).links() == old(self).links(),
    {
        let (lhs, rhs, kind) = match c {
            ArithConstraint::Leq(l, r) => (l, r, Constraint::Le),
            ArithConstraint::Lt(l, r) => (l, r, Constraint::Lt),
            ArithConstraint::Eq(l, r) => (l, r, Constraint::Eq),
        };
        let ghost vd = self.vdefs@;
        let mut diff = self.expr_to_affine(lhs, rows)?;
        let ghost o1 = self.origins();
        let ghost d1 = diff;
        let rhs_aff = self.expr_to_affine(rhs, rows)?;
        let ghost o = self.origins();
        proof {
            d1.lemma_mono(arbitrary(), arbitrary(), o1, o);
        }
        diff.add_scaled(&rhs_aff, &ibig_neg(&ibig_one()), Ghost(o));
        let cst = rbig_from_ibig(ibig_neg(&diff.constant));
        proof {
            lemma_rbig_exact(cst, -diff.k());
        }
        let rel = Rel { constraint_type: kind, terms: diff.monomials(), constant: cst };
        let ghost link = (lit, con_view(*c), rel_view(rel));
        proof {
            let rv = rel_view(rel);
            let ms = rel.terms@;
            assert forall|i: int| 0 <= i < rv.terms.len() implies var_ok(o, (#[trigger] rv.terms[i]).0) by {
                assert(rv.terms[i] == mon_view(ms[i]));
            }
            assert forall|I: Interp, w: spec_fn(nat) -> int| #[trigger] wdefs_hold(I, vd, w) && con_holds(I, link.1, w) implies rel_holds(
                ratv(ival(I, w, o)),
                rv,
            ) by {
                let y = ival(I, w, o);
                d1.lemma_mono(I, w, o1, o);
                let ll = lin_val(I, expr_view(*lhs), w);
                let lr = lin_val(I, expr_view(*rhs), w);
                assert(diff.aval(y) == ll + (-1) * lr);
                lemma_rsum_mons(y, ms, diff.ts(), ms.len() as int);
                let s = asum(y, diff.ts(), diff.ts().len() as int);
                assert(lsum(ratv(y), rv.terms) == rat(s));
                assert(rv.constant == rat(-diff.k()));
                lemma_rat_int(s, -diff.k());
            }
        }
        self.links = Ghost(self.links@.push(link));
        proof {
            assert forall|k: int| 0 <= k < self.links@.len() implies #[trigger] link_ok(self.origins(), self.vdefs@, self.links@[k]) by {
                if k < self.links@.len() - 1 {
                    assert(self.links@[k] == old(self).links@[k]);
                    assert(link_ok(o, vd, old(self).links@[k]));
                }
            }
        }
        Ok(rel)
    }

    /// **The literal → relation link.** For the `k`-th relation built, its literal `l` and its
    /// constraint `con`: in any interpretation `I`, under values `w` of the `VarId`s that satisfy
    /// their definitions and in which `con` holds, the relation holds under the valuation
    /// `lira_val` of the backend's variables, for any well-founded, integral definitions `defs`
    /// none of whose slacks is a free, quotient or opaque variable (`slacks_ok`).
    pub proof fn lemma_link_val(&self, k: int, I: Interp, w: spec_fn(nat) -> int, defs: Seq<Def>)
        requires
            self.inv(),
            0 <= k < self.links().len(),
            wdefs_hold(I, self.vdefs(), w),
            con_holds(I, self.links()[k].1, w),
            defs_ord(defs),
            defs_int(defs),
            slacks_ok(defs, self.origins()),
        ensures
            rel_holds(lira_val(I, w, self.origins(), defs), self.links()[k].2),
    {
        let l = self.links()[k];
        assert(link_ok(self.origins(), self.vdefs@, l));
        lemma_rel_lira_val(I, w, self.origins(), defs, l.2);
    }

    /// **The permanent relations hold.** Every relation of a quotient row built (any subset
    /// `perms` of them, such as a `Refutation`'s) holds under `lira_val`, in any interpretation
    /// `I` and under values `w` of the `VarId`s that satisfy their definitions, for definitions
    /// as in [`Self::lemma_link_val`].
    pub proof fn lemma_perms_val(&self, perms: Set<RelV<Var>>, I: Interp, w: spec_fn(nat) -> int, defs: Seq<Def>)
        requires
            self.inv(),
            perms.subset_of(self.perms()),
            wdefs_hold(I, self.vdefs(), w),
            defs_ord(defs),
            defs_int(defs),
            slacks_ok(defs, self.origins()),
        ensures
            perms_hold(perms, lira_val(I, w, self.origins(), defs)),
    {
        assert forall|r: RelV<Var>| #[trigger] perms.contains(r) implies rel_holds(lira_val(I, w, self.origins(), defs), r) by {
            assert(perm_ok(self.origins(), self.vdefs@, r));
            lemma_rel_lira_val(I, w, self.origins(), defs, r);
        }
    }
}

} // verus!

/// The opaque caches of [`Forms`]: `(numerator, divisor)` → the quotient variable of
/// `div(numerator, divisor)`, and `(numerator, divisor)` → the opaque variable of `div` / `mod`
/// whose divisor is not a nonzero constant.
#[derive(Debug, Default)]
pub struct Caches {
    quotients: DeterministicHashMap<(VarId, IBig), Var>,
    opaque_divs: DeterministicHashMap<(VarId, VarId), Var>,
    opaque_mods: DeterministicHashMap<(VarId, VarId), Var>,
}

impl Affine {
    /// The value of the form, reading each variable with `value` (the model path).
    pub fn eval(&self, value: impl Fn(&Var) -> Rational) -> Rational {
        let mut acc = Rational::from(self.constant.clone());
        for (v, c) in &self.terms {
            acc += Rational::from(c.clone()) * value(v);
        }
        acc
    }
}

impl std::fmt::Debug for Affine {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Affine")
            .field("terms", &self.terms)
            .field("constant", &self.constant)
            .finish()
    }
}

impl Forms {
    /// The form of `VarId` `v` (the model path); panics if it is not registered.
    pub fn form(&self, v: VarId) -> &Affine {
        &self.defs[v as usize]
    }

    /// No opaque `div` / `mod` variable exists, so every model the backend accepts gives each
    /// `div` / `mod` term its quotient.
    pub fn is_exact(&self) -> bool {
        self.caches.opaque_divs.is_empty() && self.caches.opaque_mods.is_empty()
    }
}

impl std::fmt::Debug for Forms {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Forms")
            .field("vars", &self.vars)
            .field("defs", &self.defs)
            .field("caches", &self.caches)
            .finish()
    }
}

impl std::fmt::Debug for QuotRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("QuotRow")
            .field("slack", &self.slack)
            .field("terms", &self.terms)
            .field("lower", &self.lower)
            .field("upper", &self.upper)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    /// The `BTreeMap` form this replaces: `self += k * other`, removing zero coefficients.
    fn reference_add_scaled(a: &mut BTreeMap<Var, IBig>, b: &BTreeMap<Var, IBig>, k: &IBig) {
        for (v, c) in b {
            let e = a.entry(*v).or_insert(IBig::ZERO);
            *e += k * c;
            if *e == IBig::ZERO {
                a.remove(v);
            }
        }
    }

    fn to_affine(m: &BTreeMap<Var, IBig>, c: i64) -> Affine {
        Affine {
            terms: m.iter().map(|(v, c)| (*v, c.clone())).collect(),
            constant: IBig::from(c),
        }
    }

    /// A small deterministic pseudo-random generator (xorshift).
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn small(&mut self, n: u64) -> i64 {
            (self.next() % (2 * n + 1)) as i64 - n as i64
        }
    }

    fn random_map(rng: &mut Rng) -> BTreeMap<Var, IBig> {
        let mut m = BTreeMap::new();
        for _ in 0..(rng.next() % 6) {
            let v = Var::int((rng.next() % 8) as usize);
            let c = rng.small(3);
            if c != 0 {
                m.insert(v, IBig::from(c));
            }
        }
        m
    }

    /// `add_scaled` gives the entries, in order, of the `BTreeMap` code, on random inputs
    /// (including cancellations and `k = 0`).
    #[test]
    fn add_scaled_matches_btree_map() {
        let mut rng = Rng(0x9e3779b97f4a7c15);
        for _ in 0..2000 {
            let mut a = random_map(&mut rng);
            let b = random_map(&mut rng);
            let k = IBig::from(rng.small(2));
            let mut x = to_affine(&a, 3);
            let y = to_affine(&b, -2);
            x.add_scaled(&y, &k, Ghost::assume_new());
            reference_add_scaled(&mut a, &b, &k);
            let expected: Vec<(Var, IBig)> = a.iter().map(|(v, c)| (*v, c.clone())).collect();
            assert_eq!(x.terms, expected);
            assert_eq!(x.constant, IBig::from(3) + &k * IBig::from(-2));
        }
    }

    /// A free `VarId` is its own variable, a `div` by a constant shares one quotient (with one
    /// row), and the relation of `x + div(x, 2) <= 5` has the merged terms.
    #[test]
    fn register_and_relation() {
        let mut f = Forms::new();
        let mut rows = Vec::new();
        let x = f.register(None, &mut rows).unwrap();
        let two = f.register(Some(ArithExpr::constant(2)), &mut rows).unwrap();
        assert_eq!(f.form(x).terms, vec![(Var::int(2), IBig::ONE)]);
        assert!(rows.is_empty());
        let lhs = ArithExpr {
            terms: vec![(x, IBig::ONE)],
            constant: IBig::ZERO,
            divs: vec![(x, two, IBig::ONE), (x, two, IBig::from(2))],
            mods: vec![],
        };
        let c = ArithConstraint::Leq(lhs, ArithExpr::constant(5));
        let rel = f.relation(&c, 7, &mut rows).unwrap();
        // One quotient (id 3) with its slack (id 4).
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].slack, Var::int(4));
        assert_eq!(
            rel.terms,
            vec![
                Mon::new(Rational::ONE, Var::int(2)),
                Mon::new(Rational::from(3), Var::int(3)),
            ]
        );
        assert_eq!(rel.constant, Rational::from(5));
        assert!(f.is_exact());
    }

    #[test]
    fn quot_row_bounds_move_the_constant() {
        // a = x + 3, q = (div a -3): the row is r = a + 3q = x + 3q + 3 with 0 ≤ r ≤ 2, so its
        // slack is x + 3q, bounded by -3 ≤ x + 3q ≤ -1.
        let mut f = Forms::new();
        let mut rows = Vec::new();
        let x = f.register(None, &mut rows).unwrap();
        let a = f
            .register(
                Some(ArithExpr::linear(vec![(x, IBig::ONE)], IBig::from(3))),
                &mut rows,
            )
            .unwrap();
        let n = f
            .register(Some(ArithExpr::constant(-3)), &mut rows)
            .unwrap();
        let d = ArithExpr {
            terms: vec![],
            constant: IBig::ZERO,
            divs: vec![(a, n, IBig::ONE)],
            mods: vec![],
        };
        f.register(Some(d), &mut rows).unwrap();
        assert_eq!(rows.len(), 1);
        let row = &rows[0];
        let terms = vec![
            Mon::new(Rational::ONE, Var::int(2)),
            Mon::new(Rational::from(3), Var::int(3)),
        ];
        assert_eq!(row.slack(), Var::int(4));
        assert_eq!(row.terms(), &terms);
        assert_eq!(row.lower, Rational::from(-3));
        assert_eq!(row.upper, Rational::from(-1));
        let (lower, upper) = row.bound_rels();
        assert_eq!(lower.terms(), &terms);
        assert_eq!(upper.terms(), &terms);
    }
}
