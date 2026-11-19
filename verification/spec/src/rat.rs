// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The rationals, as the meaning of the arithmetic solver's numbers.
//!
//! Verus has no built-in rational type, so a rational is a pair `num / den` with `den > 0`
//! (`Rat::wf`). A value has many representations, so equality and order are by value (`req`,
//! `rle`, `rlt`: cross-multiplication), and the operations (`radd`, `rmul`, …) return *a*
//! representation of the result, not necessarily the reduced one. Every operation respects
//! `req` (`lemma_radd_cong`, `lemma_rmul_cong`), and `rle` is a total order on values
//! (`lemma_rle_*`). `rfloor` / `rceil` are the integer floor and ceiling, which do not depend
//! on the representation (Verus's `/` on `int` is Euclidean, which is the floor for a positive
//! divisor).
//!
//! The solver's numbers (dashu `RBig`) are tied to `Rat` by the trusted view `rbig_view` in
//! the solver crate (T-D3).

use vstd::prelude::*;

verus! {

/// The rational `num / den`.
pub struct Rat {
    pub num: int,
    pub den: int,
}

impl Rat {
    /// A well-formed representation has a positive denominator.
    pub open spec fn wf(self) -> bool {
        self.den > 0
    }
}

/// The integer `n` as a rational.
pub open spec fn rat(n: int) -> Rat {
    Rat { num: n, den: 1 }
}

pub open spec fn rzero() -> Rat {
    rat(0)
}

pub open spec fn rone() -> Rat {
    rat(1)
}

/// Equality of values.
pub open spec fn req(a: Rat, b: Rat) -> bool {
    a.num * b.den == b.num * a.den
}

/// `a <= b` as values (for well-formed `a`, `b`).
pub open spec fn rle(a: Rat, b: Rat) -> bool {
    a.num * b.den <= b.num * a.den
}

/// `a < b` as values (for well-formed `a`, `b`).
pub open spec fn rlt(a: Rat, b: Rat) -> bool {
    a.num * b.den < b.num * a.den
}

pub open spec fn radd(a: Rat, b: Rat) -> Rat {
    Rat { num: a.num * b.den + b.num * a.den, den: a.den * b.den }
}

pub open spec fn rneg(a: Rat) -> Rat {
    Rat { num: -a.num, den: a.den }
}

pub open spec fn rsub(a: Rat, b: Rat) -> Rat {
    radd(a, rneg(b))
}

pub open spec fn rmul(a: Rat, b: Rat) -> Rat {
    Rat { num: a.num * b.num, den: a.den * b.den }
}

/// `a / b`, for `b` not zero (`b.num != 0`). The sign is moved to the numerator.
pub open spec fn rdiv(a: Rat, b: Rat) -> Rat {
    if b.num > 0 {
        Rat { num: a.num * b.den, den: a.den * b.num }
    } else {
        Rat { num: -(a.num * b.den), den: -(a.den * b.num) }
    }
}

/// The largest integer `<= a`.
pub open spec fn rfloor(a: Rat) -> int {
    a.num / a.den
}

/// The smallest integer `>= a`.
pub open spec fn rceil(a: Rat) -> int {
    -((-a.num) / a.den)
}

/// `a` is an integer.
pub open spec fn ris_int(a: Rat) -> bool {
    a.num % a.den == 0
}

/// `num / den` is in lowest terms: no `k > 1` divides both. dashu keeps its rationals reduced.
pub open spec fn rat_reduced(a: Rat) -> bool {
    &&& a.wf()
    &&& forall|k: int| #![trigger a.num % k, a.den % k] k > 1 ==> !(a.num % k == 0 && a.den % k == 0)
}

// ---------------------------------------------------------------------------
// Integer helpers (stated over plain variables, which nonlinear arithmetic handles well)
// ---------------------------------------------------------------------------

proof fn lemma_mul_pos(x: int, y: int)
    requires
        x > 0,
        y > 0,
    ensures
        x * y > 0,
{
    assert(x * y > 0) by (nonlinear_arith) requires x > 0, y > 0;
}

proof fn lemma_mul_neg(x: int, y: int)
    requires
        x > 0,
        y < 0,
    ensures
        x * y < 0,
{
    assert(x * y < 0) by (nonlinear_arith) requires x > 0, y < 0;
}

/// Multiplying by `k > 0` keeps `==`, `<=` and `<` (and nothing else).
proof fn lemma_cancel(x: int, y: int, k: int)
    requires
        k > 0,
    ensures
        (x * k == y * k) == (x == y),
        (x * k <= y * k) == (x <= y),
        (x * k < y * k) == (x < y),
{
    assert((x * k <= y * k) == (x <= y)) by (nonlinear_arith) requires k > 0;
    assert((x * k < y * k) == (x < y)) by (nonlinear_arith) requires k > 0;
}

/// Multiplying by `k >= 0` keeps `<=`; by `k <= 0` it reverses it.
proof fn lemma_mul_le(x: int, y: int, k: int)
    requires
        x <= y,
    ensures
        k >= 0 ==> x * k <= y * k,
        k <= 0 ==> y * k <= x * k,
{
    if k >= 0 {
        assert(x * k <= y * k) by (nonlinear_arith) requires x <= y, k >= 0;
    } else {
        assert(y * k <= x * k) by (nonlinear_arith) requires x <= y, k <= 0;
    }
}

/// Commutativity and associativity of four factors: `(x * y) * (z * w) == (x * z) * (y * w)`.
proof fn lemma_mul4(x: int, y: int, z: int, w: int)
    ensures
        (x * y) * (z * w) == (x * z) * (y * w),
        (x * y) * (z * w) == (x * w) * (y * z),
        (x * y) * z == (x * z) * y,
        (x * y) * z == x * (y * z),
{
    assert((x * y) * (z * w) == (x * z) * (y * w)) by (nonlinear_arith);
    assert((x * y) * (z * w) == (x * w) * (y * z)) by (nonlinear_arith);
    assert((x * y) * z == (x * z) * y) by (nonlinear_arith);
    assert((x * y) * z == x * (y * z)) by (nonlinear_arith);
}

proof fn lemma_distrib(x: int, y: int, z: int)
    ensures
        (x + y) * z == x * z + y * z,
        z * (x + y) == z * x + z * y,
        (-x) * y == -(x * y),
        x * (-y) == -(x * y),
{
    assert((x + y) * z == x * z + y * z) by (nonlinear_arith);
    assert(z * (x + y) == z * x + z * y) by (nonlinear_arith);
    assert((-x) * y == -(x * y)) by (nonlinear_arith);
    assert(x * (-y) == -(x * y)) by (nonlinear_arith);
}

// ---------------------------------------------------------------------------
// Well-formedness
// ---------------------------------------------------------------------------

pub proof fn lemma_rat_ops_wf(a: Rat, b: Rat)
    requires
        a.wf(),
        b.wf(),
    ensures
        radd(a, b).wf(),
        rneg(a).wf(),
        rsub(a, b).wf(),
        rmul(a, b).wf(),
        b.num != 0 ==> rdiv(a, b).wf(),
        rat(0).wf(),
        rat(1).wf(),
{
    lemma_mul_pos(a.den, b.den);
    if b.num > 0 {
        lemma_mul_pos(a.den, b.num);
    } else if b.num < 0 {
        lemma_mul_neg(a.den, b.num);
    }
}

// ---------------------------------------------------------------------------
// Equality and order of values
// ---------------------------------------------------------------------------

pub proof fn lemma_req_refl(a: Rat)
    ensures
        req(a, a),
{
}

pub proof fn lemma_req_symm(a: Rat, b: Rat)
    ensures
        req(a, b) == req(b, a),
{
}

/// The three-way product behind transitivity: `(a.num * c.den) * b.den` and
/// `(c.num * a.den) * b.den` are `(a.num * b.den) * c.den` and `(c.num * b.den) * a.den`, and
/// `(b.num * a.den) * c.den == (b.num * c.den) * a.den`.
proof fn lemma_trans_products(a: Rat, b: Rat, c: Rat)
    ensures
        (a.num * c.den) * b.den == (a.num * b.den) * c.den,
        (b.num * a.den) * c.den == (b.num * c.den) * a.den,
        (c.num * a.den) * b.den == (c.num * b.den) * a.den,
{
    lemma_mul4(a.num, c.den, b.den, 1);
    lemma_mul4(a.num, b.den, c.den, 1);
    lemma_mul4(b.num, a.den, c.den, 1);
    lemma_mul4(c.num, a.den, b.den, 1);
}

pub proof fn lemma_req_trans(a: Rat, b: Rat, c: Rat)
    requires
        a.wf(),
        b.wf(),
        c.wf(),
        req(a, b),
        req(b, c),
    ensures
        req(a, c),
{
    lemma_trans_products(a, b, c);
    // (a.num * b.den) * c.den == (b.num * a.den) * c.den == (b.num * c.den) * a.den
    //   == (c.num * b.den) * a.den
    assert((a.num * b.den) * c.den == (b.num * a.den) * c.den);
    assert((b.num * c.den) * a.den == (c.num * b.den) * a.den);
    lemma_cancel(a.num * c.den, c.num * a.den, b.den);
}

/// `rle` and `rlt` are about values: replacing either side by an equal value keeps them.
pub proof fn lemma_rle_cong(a: Rat, a2: Rat, b: Rat, b2: Rat)
    requires
        a.wf(),
        a2.wf(),
        b.wf(),
        b2.wf(),
        req(a, a2),
        req(b, b2),
    ensures
        rle(a, b) == rle(a2, b2),
        rlt(a, b) == rlt(a2, b2),
{
    let k = a2.den * b2.den;
    let k2 = a.den * b.den;
    lemma_mul_pos(a2.den, b2.den);
    lemma_mul_pos(a.den, b.den);
    // (a.num * b.den) * (a2.den * b2.den) == (a.num * a2.den) * (b.den * b2.den)
    //   == (a2.num * a.den) * (b2.den * b.den) == (a2.num * b2.den) * (a.den * b.den)
    lemma_mul4(a.num, b.den, a2.den, b2.den);
    lemma_mul4(a2.num, a.den, b2.den, b.den);
    lemma_mul4(a2.num, b2.den, a.den, b.den);
    lemma_mul4(b.den, b2.den, 1, 1);
    assert((a.num * a2.den) * (b.den * b2.den) == (a2.num * a.den) * (b.den * b2.den));
    assert((a2.num * a.den) * (b.den * b2.den) == (a2.num * a.den) * (b2.den * b.den)) by {
        assert(b.den * b2.den == b2.den * b.den) by (nonlinear_arith);
    }
    assert((a.num * b.den) * k == (a2.num * b2.den) * k2);
    // (b.num * a.den) * (a2.den * b2.den) == (b.num * b2.den) * (a.den * a2.den)
    //   == (b2.num * b.den) * (a2.den * a.den) == (b2.num * a2.den) * (a.den * b.den)
    lemma_mul4(b.num, a.den, b2.den, a2.den);
    lemma_mul4(b.num, b2.den, a.den, a2.den);
    lemma_mul4(b2.num, b.den, a2.den, a.den);
    lemma_mul4(b2.num, a2.den, b.den, a.den);
    assert(a2.den * b2.den == b2.den * a2.den) by (nonlinear_arith);
    assert(a.den * b.den == b.den * a.den) by (nonlinear_arith);
    assert(a.den * a2.den == a2.den * a.den) by (nonlinear_arith);
    assert((b.num * b2.den) * (a.den * a2.den) == (b2.num * b.den) * (a.den * a2.den));
    assert((b.num * a.den) * k == (b2.num * a2.den) * k2);
    lemma_cancel(a.num * b.den, b.num * a.den, k);
    lemma_cancel(a2.num * b2.den, b2.num * a2.den, k2);
}

pub proof fn lemma_rle_refl(a: Rat)
    ensures
        rle(a, a),
        !rlt(a, a),
{
}

/// Totality and the relation between `rle`, `rlt` and `req`.
pub proof fn lemma_rle_total(a: Rat, b: Rat)
    ensures
        rle(a, b) || rle(b, a),
        rlt(a, b) == (rle(a, b) && !req(a, b)),
        rlt(a, b) == !rle(b, a),
        (rle(a, b) && rle(b, a)) == req(a, b),
{
}

pub proof fn lemma_rle_trans(a: Rat, b: Rat, c: Rat)
    requires
        a.wf(),
        b.wf(),
        c.wf(),
        rle(a, b),
        rle(b, c),
    ensures
        rle(a, c),
        rlt(a, b) || rlt(b, c) ==> rlt(a, c),
{
    lemma_trans_products(a, b, c);
    lemma_cancel(a.num * b.den, b.num * a.den, c.den);
    lemma_cancel(b.num * c.den, c.num * b.den, a.den);
    lemma_cancel(a.num * c.den, c.num * a.den, b.den);
}

// ---------------------------------------------------------------------------
// Operations respect values
// ---------------------------------------------------------------------------

/// `x * y` and `x2 * y2` agree on an equation `x * d2 == x2 * d`-style substitution: the core
/// of the congruence proofs. If `p * q2 == p2 * q` and `r * s2 == r2 * s`, then
/// `(p * s + r * q) * (q2 * s2) == (p2 * s2 + r2 * q2) * (q * s)`.
proof fn lemma_add_cong_int(p: int, q: int, p2: int, q2: int, r: int, s: int, r2: int, s2: int)
    requires
        p * q2 == p2 * q,
        r * s2 == r2 * s,
    ensures
        (p * s + r * q) * (q2 * s2) == (p2 * s2 + r2 * q2) * (q * s),
{
    lemma_distrib(p * s, r * q, q2 * s2);
    lemma_distrib(p2 * s2, r2 * q2, q * s);
    lemma_mul4(p, s, q2, s2);
    lemma_mul4(p, q2, s, s2);
    lemma_mul4(p2, q, s, s2);
    lemma_mul4(p2, s2, q, s);
    lemma_mul4(r, q, q2, s2);
    lemma_mul4(r, s2, q, q2);
    lemma_mul4(r2, s, q, q2);
    lemma_mul4(r2, q2, q, s);
    assert(s * s2 == s2 * s) by (nonlinear_arith);
    assert(q * q2 == q2 * q) by (nonlinear_arith);
    assert(q * s == s * q) by (nonlinear_arith);
    assert(q2 * s2 == s2 * q2) by (nonlinear_arith);
    assert((p * q2) * (s * s2) == (p2 * q) * (s * s2));
    assert((r * s2) * (q * q2) == (r2 * s) * (q * q2));
}

pub proof fn lemma_radd_cong(a: Rat, a2: Rat, b: Rat, b2: Rat)
    requires
        req(a, a2),
        req(b, b2),
    ensures
        req(radd(a, b), radd(a2, b2)),
{
    lemma_add_cong_int(a.num, a.den, a2.num, a2.den, b.num, b.den, b2.num, b2.den);
}

pub proof fn lemma_rneg_cong(a: Rat, a2: Rat)
    requires
        req(a, a2),
    ensures
        req(rneg(a), rneg(a2)),
{
    lemma_distrib(a.num, a2.den, 0);
    lemma_distrib(a2.num, a.den, 0);
}

pub proof fn lemma_rmul_cong(a: Rat, a2: Rat, b: Rat, b2: Rat)
    requires
        req(a, a2),
        req(b, b2),
    ensures
        req(rmul(a, b), rmul(a2, b2)),
{
    lemma_mul4(a.num, b.num, a2.den, b2.den);
    lemma_mul4(a2.num, b2.num, a.den, b.den);
    assert((a.num * a2.den) * (b.num * b2.den) == (a2.num * a.den) * (b2.num * b.den));
}

/// Addition and multiplication are commutative and associative up to `req`, with the expected
/// units, and multiplication distributes over addition.
pub proof fn lemma_rat_ring(a: Rat, b: Rat, c: Rat)
    requires
        a.wf(),
        b.wf(),
        c.wf(),
    ensures
        req(radd(a, b), radd(b, a)),
        req(radd(radd(a, b), c), radd(a, radd(b, c))),
        req(radd(a, rzero()), a),
        req(radd(a, rneg(a)), rzero()),
        req(rmul(a, b), rmul(b, a)),
        req(rmul(rmul(a, b), c), rmul(a, rmul(b, c))),
        req(rmul(a, rone()), a),
        req(rmul(a, rzero()), rzero()),
        req(rmul(radd(a, b), c), radd(rmul(a, c), rmul(b, c))),
        req(rmul(rneg(a), b), rneg(rmul(a, b))),
{
    let (an, ad, bn, bd, cn, cd) = (a.num, a.den, b.num, b.den, c.num, c.den);
    assert((an * bd + bn * ad) * (bd * ad) == (bn * ad + an * bd) * (ad * bd)) by (nonlinear_arith);
    lemma_distrib(an * bd, bn * ad, cd);
    lemma_distrib(bn * cd, cn * bd, ad);
    lemma_mul4(an, bd, cd, 1);
    lemma_mul4(bn, ad, cd, 1);
    lemma_mul4(cn, bd, ad, 1);
    assert(bd * ad == ad * bd) by (nonlinear_arith);
    assert((an * bd + bn * ad) * cd + cn * (ad * bd) == an * (bd * cd) + (bn * cd + cn * bd) * ad);
    assert(ad * (bd * cd) == (ad * bd) * cd) by (nonlinear_arith);
    assert((an * 1 + 0 * ad) * ad == an * (ad * 1)) by (nonlinear_arith);
    assert((an * ad + (-an) * ad) * 1 == 0 * (ad * ad)) by (nonlinear_arith);
    assert((an * bn) * (bd * ad) == (bn * an) * (ad * bd)) by (nonlinear_arith);
    assert(((an * bn) * cn) * (ad * (bd * cd)) == (an * (bn * cn)) * ((ad * bd) * cd))
        by (nonlinear_arith);
    assert((an * 1) * ad == an * (ad * 1)) by (nonlinear_arith);
    assert((an * 0) * 1 == 0 * (ad * 1)) by (nonlinear_arith);
    // Distributivity: the right side's numerator is cd * (cn * (an * bd + bn * ad)).
    let s = an * bd + bn * ad;
    let rn = (an * cn) * (bd * cd) + (bn * cn) * (ad * cd);
    assert(rn == cd * (cn * s)) by (nonlinear_arith)
        requires
            rn == (an * cn) * (bd * cd) + (bn * cn) * (ad * cd),
            s == an * bd + bn * ad,
    ;
    assert((s * cn) * ((ad * cd) * (bd * cd)) == (cd * (cn * s)) * ((ad * bd) * cd))
        by (nonlinear_arith);
    assert(((-an) * bn) * (ad * bd) == (-(an * bn)) * (ad * bd)) by (nonlinear_arith);
}

/// `a - b` is zero exactly when `a == b`, and non-negative exactly when `b <= a`.
pub proof fn lemma_rsub_zero(a: Rat, b: Rat)
    requires
        a.wf(),
        b.wf(),
    ensures
        req(rsub(a, b), rzero()) == req(a, b),
        rle(rzero(), rsub(a, b)) == rle(b, a),
        rlt(rzero(), rsub(a, b)) == rlt(b, a),
{
    lemma_mul_pos(a.den, b.den);
    lemma_distrib(b.num, a.den, 0);
    assert(rsub(a, b).num == a.num * b.den + (-b.num) * a.den);
    assert(rsub(a, b).num == a.num * b.den - b.num * a.den);
}

/// Division: `b * (a / b) == a` for `b` not zero.
pub proof fn lemma_rdiv(a: Rat, b: Rat)
    requires
        a.wf(),
        b.wf(),
        b.num != 0,
    ensures
        rdiv(a, b).wf(),
        req(rmul(b, rdiv(a, b)), a),
{
    lemma_rat_ops_wf(a, b);
    let (an, ad, bn, bd) = (a.num, a.den, b.num, b.den);
    if bn > 0 {
        assert((bn * (an * bd)) * ad == an * (bd * (ad * bn))) by (nonlinear_arith);
    } else {
        assert((bn * (-(an * bd))) * ad == an * (bd * (-(ad * bn)))) by (nonlinear_arith);
    }
}

/// The numerators of `a + c` and `b + d` over the common denominator
/// `a.den * b.den * c.den * d.den`.
proof fn lemma_add_mono_int(x: int, y: int, u: int, v: int, p: int, q: int)
    requires
        x <= y,
        u <= v,
        p > 0,
        q > 0,
    ensures
        x * p + u * q <= y * p + v * q,
        x < y || u < v ==> x * p + u * q < y * p + v * q,
{
    lemma_cancel(x, y, p);
    lemma_cancel(u, v, q);
}

/// Addition is monotone, and strictly so in a strict argument.
pub proof fn lemma_radd_mono(a: Rat, b: Rat, c: Rat, d: Rat)
    requires
        a.wf(),
        b.wf(),
        c.wf(),
        d.wf(),
        rle(a, b),
        rle(c, d),
    ensures
        rle(radd(a, c), radd(b, d)),
        rlt(a, b) || rlt(c, d) ==> rlt(radd(a, c), radd(b, d)),
{
    let (an, ad, bn, bd, cn, cd, dn, dd) = (a.num, a.den, b.num, b.den, c.num, c.den, d.num, d.den);
    lemma_mul_pos(cd, dd);
    lemma_mul_pos(ad, bd);
    lemma_distrib(an * cd, cn * ad, bd * dd);
    lemma_distrib(bn * dd, dn * bd, ad * cd);
    lemma_mul4(an, cd, bd, dd);
    lemma_mul4(cn, ad, bd, dd);
    lemma_mul4(bn, dd, ad, cd);
    lemma_mul4(dn, bd, ad, cd);
    assert(dd * cd == cd * dd) by (nonlinear_arith);
    assert(bd * ad == ad * bd) by (nonlinear_arith);
    assert((an * cd + cn * ad) * (bd * dd) == (an * bd) * (cd * dd) + (cn * dd) * (ad * bd));
    assert((bn * dd + dn * bd) * (ad * cd) == (bn * ad) * (cd * dd) + (dn * cd) * (ad * bd));
    lemma_add_mono_int(an * bd, bn * ad, cn * dd, dn * cd, cd * dd, ad * bd);
}

/// Multiplying by a non-negative rational is monotone; by a positive one, strictly so.
/// Multiplying by a non-positive one reverses the order.
pub proof fn lemma_rmul_mono(k: Rat, a: Rat, b: Rat)
    requires
        k.wf(),
        a.wf(),
        b.wf(),
        rle(a, b),
    ensures
        rle(rzero(), k) ==> rle(rmul(a, k), rmul(b, k)),
        rlt(rzero(), k) && rlt(a, b) ==> rlt(rmul(a, k), rmul(b, k)),
        rle(k, rzero()) ==> rle(rmul(b, k), rmul(a, k)),
{
    let (an, ad, bn, bd, kn, kd) = (a.num, a.den, b.num, b.den, k.num, k.den);
    let x = an * bd;
    let y = bn * ad;
    let s = kn * kd;
    assert((an * kn) * (bd * kd) == x * s) by (nonlinear_arith) requires x == an * bd, s == kn * kd;
    assert((bn * kn) * (ad * kd) == y * s) by (nonlinear_arith) requires y == bn * ad, s == kn * kd;
    lemma_mul_le(x, y, s);
    if kn >= 0 {
        lemma_mul_le(0, kn, kd);
    }
    if kn > 0 {
        lemma_mul_pos(kn, kd);
        lemma_cancel(x, y, s);
    }
    if kn <= 0 {
        lemma_mul_le(kn, 0, kd);
    }
}

// ---------------------------------------------------------------------------
// Integers
// ---------------------------------------------------------------------------

/// The integers embed into the rationals: order, sums and products agree.
pub proof fn lemma_rat_int(m: int, n: int)
    ensures
        rat(m).wf(),
        req(rat(m), rat(n)) == (m == n),
        rle(rat(m), rat(n)) == (m <= n),
        rlt(rat(m), rat(n)) == (m < n),
        req(radd(rat(m), rat(n)), rat(m + n)),
        req(rneg(rat(m)), rat(-m)),
        req(rmul(rat(m), rat(n)), rat(m * n)),
        ris_int(rat(m)),
        rfloor(rat(m)) == m,
        rceil(rat(m)) == m,
{
}

/// `rfloor` and `rceil` are the floor and the ceiling.
pub proof fn lemma_rfloor(a: Rat)
    requires
        a.wf(),
    ensures
        rle(rat(rfloor(a)), a),
        rlt(a, rat(rfloor(a) + 1)),
        rle(a, rat(rceil(a))),
        rlt(rat(rceil(a) - 1), a),
        ris_int(a) == req(a, rat(rfloor(a))),
        ris_int(a) == (rfloor(a) == rceil(a)),
        !ris_int(a) ==> rlt(rat(rfloor(a)), a) && rlt(a, rat(rceil(a))),
{
    let n = a.num;
    let d = a.den;
    let f = n / d;
    let r = n % d;
    assert(n == d * f + r && 0 <= r < d) by (nonlinear_arith)
        requires
            d > 0,
            f == n / d,
            r == n % d,
    ;
    let g = (-n) / d;
    let s = (-n) % d;
    assert(-n == d * g + s && 0 <= s < d) by (nonlinear_arith)
        requires
            d > 0,
            g == (-n) / d,
            s == (-n) % d,
    ;
    assert(f * d == d * f) by (nonlinear_arith);
    assert((f + 1) * d == d * f + d) by (nonlinear_arith);
    assert((-g) * d == -(d * g)) by (nonlinear_arith);
    assert((-g - 1) * d == -(d * g) - d) by (nonlinear_arith);
    assert(rat(f).num * a.den == f * d);
    assert(a.num * rat(f).den == n);
    if r == 0 {
        assert(-n == (-f) * d + 0) by (nonlinear_arith) requires n == d * f;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(-n, d, -f, 0);
    } else {
        assert(-n == (-f - 1) * d + (d - r)) by (nonlinear_arith) requires n == d * f + r;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(-n, d, -f - 1, d - r);
    }
}

/// In lowest terms, an integer has denominator 1.
pub proof fn lemma_reduced_int(a: Rat)
    requires
        rat_reduced(a),
    ensures
        ris_int(a) == (a.den == 1),
{
    if ris_int(a) && a.den != 1 {
        assert(a.den % a.den == 0) by (nonlinear_arith) requires a.den > 0;
        assert(!(a.num % a.den == 0 && a.den % a.den == 0));
    }
    if a.den == 1 {
        assert(a.num % 1 == 0);
    }
}

} // verus!
