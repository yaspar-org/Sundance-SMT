// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The simplex tableau's rows as linear identities.
//!
//! A tableau row says `x_b = Σ_c a_c·y_c`: a basic variable is a linear combination of the
//! non-basic ones. The row is *sound* if it holds under every valuation that satisfies the
//! definitions it was derived from. The solver changes rows in two ways, and both keep them
//! sound:
//! * **pivoting** on a row `x_r = Σ a_c·y_c` and a column `k` with `a_k ≠ 0` swaps `x_r` and
//!   `y_k`; every row is rewritten by substituting `y_k = (x_r − Σ_{c≠k} a_c·y_c) / a_k`, which
//!   is `lemma_row_replace`: a row `x = Σ d_c·y_c` becomes `x = t·x_r + Σ_{c≠k} (d_c − a_c·t)·y_c`
//!   with `t = d_k / a_k`, and the pivot row itself is the case `d = e_k` (the identity
//!   `y_k = y_k`), with `t = 1 / a_k`;
//! * **adding a column** (a new non-basic variable) adds a zero coefficient to every row, which
//!   does not change its value (`lemma_sumr_zero_last`).
//!
//! The arithmetic is done over Verus's `real`s: `rv` is the value of a `Rat`, and it turns `req`
//! into `==` and the `Rat` operations into the field operations (`lemma_rv_req`, `lemma_rv_ops`),
//! so the identities are plain real arithmetic. `sumr` is a finite sum of reals, and `lsum` (the
//! value of the terms of a relation, `rel.rs`) is one (`lemma_lsum_rv`).

use crate::rat::*;
use crate::rel::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Rationals as reals
// ---------------------------------------------------------------------------

/// The value of a rational.
pub open spec fn rv(a: Rat) -> real {
    a.num as real / a.den as real
}

/// `as real` is a ring homomorphism.
pub proof fn lemma_cast(x: int, y: int)
    ensures
        (x * y) as real == (x as real) * (y as real),
        (x + y) as real == (x as real) + (y as real),
        (-x) as real == -(x as real),
{
    assert((x * y) as real == (x as real) * (y as real)) by (nonlinear_arith);
}

/// The operations on `Rat` are the field operations on values.
pub proof fn lemma_rv_ops(a: Rat, b: Rat)
    requires
        a.wf(),
        b.wf(),
    ensures
        rv(radd(a, b)) == rv(a) + rv(b),
        rv(rmul(a, b)) == rv(a) * rv(b),
        rv(rneg(a)) == -rv(a),
        rv(rsub(a, b)) == rv(a) - rv(b),
{
    let (an, ad, bn, bd) = (a.num as real, a.den as real, b.num as real, b.den as real);
    lemma_cast(a.num, b.den);
    lemma_cast(b.num, a.den);
    lemma_cast(a.num * b.den, b.num * a.den);
    lemma_cast(a.den, b.den);
    lemma_cast(a.num, b.num);
    lemma_cast(a.num, 0);
    lemma_cast(-b.num, a.den);
    lemma_cast(a.num * b.den, (-b.num) * a.den);
    lemma_cast(b.num, 0);
    assert(ad > 0real && bd > 0real);
    assert((an * bd + bn * ad) / (ad * bd) == an / ad + bn / bd) by (nonlinear_arith)
        requires
            ad > 0real,
            bd > 0real,
    ;
    assert((an * bd + (-bn) * ad) / (ad * bd) == an / ad - bn / bd) by (nonlinear_arith)
        requires
            ad > 0real,
            bd > 0real,
    ;
    assert((an * bn) / (ad * bd) == (an / ad) * (bn / bd)) by (nonlinear_arith)
        requires
            ad > 0real,
            bd > 0real,
    ;
    assert((-an) / ad == -(an / ad)) by (nonlinear_arith)
        requires
            ad > 0real,
    ;
}

/// Equality of values is equality of reals.
pub proof fn lemma_rv_req(a: Rat, b: Rat)
    requires
        a.wf(),
        b.wf(),
    ensures
        req(a, b) == (rv(a) == rv(b)),
{
    let (an, ad, bn, bd) = (a.num as real, a.den as real, b.num as real, b.den as real);
    lemma_cast(a.num, b.den);
    lemma_cast(b.num, a.den);
    assert((an * bd == bn * ad) == (an / ad == bn / bd)) by (nonlinear_arith)
        requires
            ad > 0real,
            bd > 0real,
    ;
}

/// The integers.
pub proof fn lemma_rv_int(n: int)
    ensures
        rv(rat(n)) == n as real,
        rv(rzero()) == 0real,
        rv(rone()) == 1real,
{
    let x = n as real;
    assert(x / 1real == x) by (nonlinear_arith);
    assert(0real / 1real == 0real) by (nonlinear_arith);
    assert(1real / 1real == 1real) by (nonlinear_arith);
}

// ---------------------------------------------------------------------------
// Finite sums of reals
// ---------------------------------------------------------------------------

/// `Σ_{c < n} f(c)`.
pub open spec fn sumr(f: spec_fn(int) -> real, n: int) -> real
    decreases n,
{
    if n <= 0 {
        0real
    } else {
        sumr(f, n - 1) + f(n - 1)
    }
}

/// A sum reads only `f(0..n)`.
pub proof fn lemma_sumr_ext(f: spec_fn(int) -> real, g: spec_fn(int) -> real, n: int)
    requires
        forall|c: int| 0 <= c < n ==> #[trigger] f(c) == g(c),
    ensures
        sumr(f, n) == sumr(g, n),
    decreases n,
{
    if n > 0 {
        lemma_sumr_ext(f, g, n - 1);
    }
}

/// A last term that is zero adds nothing.
pub proof fn lemma_sumr_zero_last(f: spec_fn(int) -> real, n: int)
    requires
        n >= 0,
        f(n) == 0real,
    ensures
        sumr(f, n + 1) == sumr(f, n),
{
}

/// `f` with `f(k)` replaced by `0`.
pub open spec fn zero_at(f: spec_fn(int) -> real, k: int) -> spec_fn(int) -> real {
    |c: int| if c == k { 0real } else { f(c) }
}

/// Splitting off one term: `Σ f == f(k) + Σ (f with f(k) = 0)`.
pub proof fn lemma_sumr_split(f: spec_fn(int) -> real, k: int, n: int)
    requires
        0 <= k < n,
    ensures
        sumr(f, n) == f(k) + sumr(zero_at(f, k), n),
    decreases n,
{
    if n - 1 == k {
        lemma_sumr_ext(f, zero_at(f, k), n - 1);
    } else {
        lemma_sumr_split(f, k, n - 1);
    }
}

/// `Σ (f − t·g) == Σ f − t·Σ g`.
pub proof fn lemma_sumr_lin(f: spec_fn(int) -> real, g: spec_fn(int) -> real, h: spec_fn(int) -> real, t: real, n: int)
    requires
        forall|c: int| 0 <= c < n ==> #[trigger] h(c) == f(c) - t * g(c),
    ensures
        sumr(h, n) == sumr(f, n) - t * sumr(g, n),
    decreases n,
{
    if n > 0 {
        lemma_sumr_lin(f, g, h, t, n - 1);
        let (sg, gn) = (sumr(g, n - 1), g(n - 1));
        assert(t * (sg + gn) == t * sg + t * gn) by (nonlinear_arith);
    } else {
        assert(t * 0real == 0real) by (nonlinear_arith);
    }
}

/// Changing one term changes the sum by the difference.
pub proof fn lemma_sumr_update(f: spec_fn(int) -> real, g: spec_fn(int) -> real, k: int, n: int)
    requires
        0 <= k < n,
        forall|c: int| 0 <= c < n && c != k ==> #[trigger] f(c) == g(c),
    ensures
        sumr(g, n) == sumr(f, n) - f(k) + g(k),
{
    lemma_sumr_split(f, k, n);
    lemma_sumr_split(g, k, n);
    lemma_sumr_ext(zero_at(f, k), zero_at(g, k), n);
}

/// Terms that are zero from `m` on add nothing: `Σ_{c < n} f == Σ_{c < m} f`.
pub proof fn lemma_sumr_zero_tail(f: spec_fn(int) -> real, m: int, n: int)
    requires
        0 <= m <= n,
        forall|c: int| m <= c < n ==> #[trigger] f(c) == 0real,
    ensures
        sumr(f, n) == sumr(f, m),
    decreases n - m,
{
    if n > m {
        lemma_sumr_zero_tail(f, m, n - 1);
    }
}

/// The value of the terms of a relation is a real sum.
pub open spec fn lsum_terms<V>(val: spec_fn(V) -> Rat, ts: Seq<(V, Rat)>) -> spec_fn(int) -> real {
    |i: int| rv(ts[i].1) * rv(val(ts[i].0))
}

pub proof fn lemma_rsum_rv<V>(val: spec_fn(V) -> Rat, ts: Seq<(V, Rat)>, n: int)
    requires
        val_wf(val),
        terms_wf(ts),
        0 <= n <= ts.len(),
    ensures
        rv(rsum(val, ts, n)) == sumr(lsum_terms(val, ts), n),
    decreases n,
{
    if n > 0 {
        lemma_rsum_rv(val, ts, n - 1);
        lemma_rsum_wf(val, ts, n - 1);
        assert(ts[n - 1].1.wf());
        assert(val(ts[n - 1].0).wf());
        lemma_tval_wf(val, ts[n - 1]);
        lemma_rv_ops(rsum(val, ts, n - 1), tval(val, ts[n - 1]));
        lemma_rv_ops(ts[n - 1].1, val(ts[n - 1].0));
    } else {
        lemma_rv_int(0);
    }
}

pub proof fn lemma_lsum_rv<V>(val: spec_fn(V) -> Rat, ts: Seq<(V, Rat)>)
    requires
        val_wf(val),
        terms_wf(ts),
    ensures
        rv(lsum(val, ts)) == sumr(lsum_terms(val, ts), ts.len() as int),
{
    lemma_rsum_rv(val, ts, ts.len() as int);
}

// ---------------------------------------------------------------------------
// Rows
// ---------------------------------------------------------------------------

/// The value of a row `Σ_{c < n} a(c)·v(c)`, with coefficients `a` and column values `v`.
pub open spec fn row_terms(a: spec_fn(int) -> real, v: spec_fn(int) -> real) -> spec_fn(int) -> real {
    |c: int| a(c) * v(c)
}

/// **Rewriting a row by a pivot.** Let `xr = Σ a(c)·v(c)` (the pivot row) with the pivot
/// column `k`, and let the new column values `v2` be `v` with `v2(k) = xr` (the basic variable
/// of the pivot row takes the column). A row `Σ d(c)·v(c)` rewritten with `t` such that
/// `t·a(k) = d(k)`, as `d2(k) = t` and `d2(c) = d(c) − a(c)·t` elsewhere, has the same value.
pub proof fn lemma_row_replace(
    a: spec_fn(int) -> real,
    d: spec_fn(int) -> real,
    d2: spec_fn(int) -> real,
    v: spec_fn(int) -> real,
    v2: spec_fn(int) -> real,
    n: int,
    k: int,
    xr: real,
    t: real,
)
    requires
        0 <= k < n,
        xr == sumr(row_terms(a, v), n),
        t * a(k) == d(k),
        d2(k) == t,
        forall|c: int| 0 <= c < n && c != k ==> #[trigger] d2(c) == d(c) - a(c) * t,
        v2(k) == xr,
        forall|c: int| 0 <= c < n && c != k ==> #[trigger] v2(c) == v(c),
    ensures
        sumr(row_terms(d2, v2), n) == sumr(row_terms(d, v), n),
{
    let fa = row_terms(a, v);
    let fd = row_terms(d, v);
    let f2 = row_terms(d2, v2);
    lemma_sumr_split(fa, k, n);
    lemma_sumr_split(fd, k, n);
    lemma_sumr_split(f2, k, n);
    // Off the pivot column, the new terms are the old ones minus `t` times the pivot row's.
    assert forall|c: int| 0 <= c < n implies #[trigger] zero_at(f2, k)(c) == zero_at(fd, k)(c) - t * zero_at(fa, k)(c) by {
        if c != k {
            let (dc, ac, vc) = (d(c), a(c), v(c));
            assert((dc - ac * t) * vc == dc * vc - t * (ac * vc)) by (nonlinear_arith);
        } else {
            assert(t * 0real == 0real) by (nonlinear_arith);
        }
    }
    lemma_sumr_lin(zero_at(fd, k), zero_at(fa, k), zero_at(f2, k), t, n);
    let (ak, vk, sa) = (a(k), v(k), sumr(zero_at(fa, k), n));
    assert(t * (ak * vk + sa) == (t * ak) * vk + t * sa) by (nonlinear_arith);
}

/// The unit row `e_k`: `Σ e_k(c)·v(c) == v(k)`.
pub open spec fn unit(k: int) -> spec_fn(int) -> real {
    |c: int| if c == k { 1real } else { 0real }
}

pub proof fn lemma_unit_row(v: spec_fn(int) -> real, k: int, n: int)
    requires
        0 <= k < n,
    ensures
        sumr(row_terms(unit(k), v), n) == v(k),
{
    let f = row_terms(unit(k), v);
    lemma_sumr_split(f, k, n);
    assert forall|c: int| 0 <= c < n implies #[trigger] zero_at(f, k)(c) == 0real by {
        if c != k {
            assert(0real * v(c) == 0real) by (nonlinear_arith);
        }
    }
    lemma_sumr_zeros(zero_at(f, k), n);
    assert(1real * v(k) == v(k)) by (nonlinear_arith);
}

/// A sum of zeros is zero.
pub proof fn lemma_sumr_zeros(f: spec_fn(int) -> real, n: int)
    requires
        forall|c: int| 0 <= c < n ==> #[trigger] f(c) == 0real,
    ensures
        sumr(f, n) == 0real,
    decreases n,
{
    if n > 0 {
        lemma_sumr_zeros(f, n - 1);
    }
}

} // verus!
