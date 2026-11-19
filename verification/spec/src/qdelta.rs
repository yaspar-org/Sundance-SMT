// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! `Q_δ`: rationals with a symbolic infinitesimal, the values of the simplex.
//!
//! An element is `rat + inf·δ` (`QD`), where `δ` stands for an arbitrarily small positive
//! rational. Equality is componentwise and the order is lexicographic (`qle`):
//! `a + bδ <= c + dδ` iff `a < c`, or `a == c` and `b <= d`. With componentwise addition and
//! scaling by a rational (`qadd`, `qscale`), `Q_δ` is an ordered vector space over `Q`
//! (`lemma_qle_*`, `lemma_qadd_mono`, `lemma_qscale_mono`), which is what a Farkas argument
//! over `Q_δ` bounds needs.
//!
//! The solver turns a strict bound into a non-strict one in `Q_δ`: `x < c` becomes
//! `x <= c - δ`, and `x > c` becomes `x >= c + δ`. For soundness of `unsat` this needs only the
//! easy direction, which holds with equivalence: a rational value `v` (embedded as `v + 0δ`,
//! `qof`) satisfies the strict bound exactly when it satisfies the `Q_δ` one
//! (`lemma_qd_strict_upper` / `_lower`), and a non-strict bound is unchanged
//! (`lemma_qd_embed`). So a rational (or integer) solution of the original bounds is a `Q_δ`
//! solution of the translated ones, and if the translated bounds have no `Q_δ` solution, the
//! original ones have no rational solution.
//!
//! `qfloor` is the largest integer `n` with `n <= x` (`lemma_qfloor`), and `qinst` instantiates
//! `δ` at a rational (used only for models).

use crate::rat::*;
use vstd::prelude::*;

verus! {

/// `rat + inf·δ`.
pub struct QD {
    pub rat: Rat,
    pub inf: Rat,
}

impl QD {
    pub open spec fn wf(self) -> bool {
        self.rat.wf() && self.inf.wf()
    }
}

/// The rational `r` as an element of `Q_δ`.
pub open spec fn qof(r: Rat) -> QD {
    QD { rat: r, inf: rzero() }
}

pub open spec fn qzero() -> QD {
    qof(rzero())
}

/// `δ` itself.
pub open spec fn qdelta() -> QD {
    QD { rat: rzero(), inf: rone() }
}

/// Equality of values (componentwise).
pub open spec fn qeq(x: QD, y: QD) -> bool {
    req(x.rat, y.rat) && req(x.inf, y.inf)
}

/// The lexicographic order.
pub open spec fn qle(x: QD, y: QD) -> bool {
    rlt(x.rat, y.rat) || (req(x.rat, y.rat) && rle(x.inf, y.inf))
}

pub open spec fn qlt(x: QD, y: QD) -> bool {
    qle(x, y) && !qeq(x, y)
}

pub open spec fn qadd(x: QD, y: QD) -> QD {
    QD { rat: radd(x.rat, y.rat), inf: radd(x.inf, y.inf) }
}

pub open spec fn qneg(x: QD) -> QD {
    QD { rat: rneg(x.rat), inf: rneg(x.inf) }
}

pub open spec fn qsub(x: QD, y: QD) -> QD {
    QD { rat: rsub(x.rat, y.rat), inf: rsub(x.inf, y.inf) }
}

/// `x·k` for a rational `k`.
pub open spec fn qscale(x: QD, k: Rat) -> QD {
    QD { rat: rmul(x.rat, k), inf: rmul(x.inf, k) }
}

/// `x` at `δ = d`.
pub open spec fn qinst(x: QD, d: Rat) -> Rat {
    radd(x.rat, rmul(x.inf, d))
}

/// `x` is an integer: an integer rational part and no infinitesimal part.
pub open spec fn qis_int(x: QD) -> bool {
    ris_int(x.rat) && req(x.inf, rzero())
}

/// The largest integer `<= x`: `floor(a)` if `a` is not an integer; if it is, `a` when
/// `b >= 0`, and `a - 1` when `b < 0`.
pub open spec fn qfloor(x: QD) -> int {
    if ris_int(x.rat) {
        if rle(rzero(), x.inf) {
            rfloor(x.rat)
        } else {
            rfloor(x.rat) - 1
        }
    } else {
        rfloor(x.rat)
    }
}

// ---------------------------------------------------------------------------
// The order
// ---------------------------------------------------------------------------

pub proof fn lemma_qd_ops_wf(x: QD, y: QD, k: Rat)
    requires
        x.wf(),
        y.wf(),
        k.wf(),
    ensures
        qadd(x, y).wf(),
        qneg(x).wf(),
        qsub(x, y).wf(),
        qscale(x, k).wf(),
        qof(k).wf(),
        qzero().wf(),
        qdelta().wf(),
        qinst(x, k).wf(),
{
    lemma_rat_ops_wf(x.rat, y.rat);
    lemma_rat_ops_wf(x.inf, y.inf);
    lemma_rat_ops_wf(x.rat, k);
    lemma_rat_ops_wf(x.inf, k);
    lemma_rat_ops_wf(x.rat, rmul(x.inf, k));
}

/// `qeq` is an equivalence.
pub proof fn lemma_qeq_equiv(x: QD, y: QD, z: QD)
    requires
        x.wf(),
        y.wf(),
        z.wf(),
    ensures
        qeq(x, x),
        qeq(x, y) == qeq(y, x),
        qeq(x, y) && qeq(y, z) ==> qeq(x, z),
{
    if qeq(x, y) && qeq(y, z) {
        lemma_req_trans(x.rat, y.rat, z.rat);
        lemma_req_trans(x.inf, y.inf, z.inf);
    }
}

/// `qle` and `qlt` are about values.
pub proof fn lemma_qle_cong(x: QD, x2: QD, y: QD, y2: QD)
    requires
        x.wf(),
        x2.wf(),
        y.wf(),
        y2.wf(),
        qeq(x, x2),
        qeq(y, y2),
    ensures
        qle(x, y) == qle(x2, y2),
        qlt(x, y) == qlt(x2, y2),
        qeq(x, y) == qeq(x2, y2),
{
    lemma_rle_cong(x.rat, x2.rat, y.rat, y2.rat);
    lemma_rle_cong(x.inf, x2.inf, y.inf, y2.inf);
    lemma_rle_total(x.rat, y.rat);
    lemma_rle_total(x2.rat, y2.rat);
    lemma_rle_total(x.inf, y.inf);
    lemma_rle_total(x2.inf, y2.inf);
}

/// `qle` is a total order on values.
pub proof fn lemma_qle_total(x: QD, y: QD)
    ensures
        qle(x, x),
        qle(x, y) || qle(y, x),
        (qle(x, y) && qle(y, x)) == qeq(x, y),
        qlt(x, y) == !qle(y, x),
{
    lemma_rle_total(x.rat, y.rat);
    lemma_rle_total(x.inf, y.inf);
}

pub proof fn lemma_qle_trans(x: QD, y: QD, z: QD)
    requires
        x.wf(),
        y.wf(),
        z.wf(),
        qle(x, y),
        qle(y, z),
    ensures
        qle(x, z),
        qlt(x, y) || qlt(y, z) ==> qlt(x, z),
{
    lemma_rle_total(x.rat, y.rat);
    lemma_rle_total(y.rat, z.rat);
    lemma_rle_total(x.rat, z.rat);
    lemma_rle_total(x.inf, y.inf);
    lemma_rle_total(y.inf, z.inf);
    lemma_rle_total(x.inf, z.inf);
    lemma_rle_trans(x.rat, y.rat, z.rat);
    if req(x.rat, y.rat) && req(y.rat, z.rat) {
        lemma_req_trans(x.rat, y.rat, z.rat);
        lemma_rle_trans(x.inf, y.inf, z.inf);
    }
    if req(x.rat, y.rat) && rlt(y.rat, z.rat) {
        lemma_rle_cong(x.rat, y.rat, z.rat, z.rat);
    }
    if rlt(x.rat, y.rat) && req(y.rat, z.rat) {
        lemma_rle_cong(x.rat, x.rat, y.rat, z.rat);
    }
    // x == z with x <= y <= z forces x == y == z.
    if qeq(x, z) {
        lemma_rle_cong(y.rat, y.rat, z.rat, x.rat);
        lemma_rle_cong(y.inf, y.inf, z.inf, x.inf);
        lemma_rle_trans(x.rat, y.rat, x.rat);
    }
}

// ---------------------------------------------------------------------------
// The vector-space structure
// ---------------------------------------------------------------------------

/// The operations respect values.
pub proof fn lemma_qd_ops_cong(x: QD, x2: QD, y: QD, y2: QD, k: Rat, k2: Rat)
    requires
        qeq(x, x2),
        qeq(y, y2),
        req(k, k2),
    ensures
        qeq(qadd(x, y), qadd(x2, y2)),
        qeq(qneg(x), qneg(x2)),
        qeq(qsub(x, y), qsub(x2, y2)),
        qeq(qscale(x, k), qscale(x2, k2)),
{
    lemma_radd_cong(x.rat, x2.rat, y.rat, y2.rat);
    lemma_radd_cong(x.inf, x2.inf, y.inf, y2.inf);
    lemma_rneg_cong(x.rat, x2.rat);
    lemma_rneg_cong(x.inf, x2.inf);
    lemma_rneg_cong(y.rat, y2.rat);
    lemma_rneg_cong(y.inf, y2.inf);
    lemma_radd_cong(x.rat, x2.rat, rneg(y.rat), rneg(y2.rat));
    lemma_radd_cong(x.inf, x2.inf, rneg(y.inf), rneg(y2.inf));
    lemma_rmul_cong(x.rat, x2.rat, k, k2);
    lemma_rmul_cong(x.inf, x2.inf, k, k2);
}

/// Addition is monotone, and strictly so in a strict argument.
pub proof fn lemma_qadd_mono(x: QD, y: QD, u: QD, v: QD)
    requires
        x.wf(),
        y.wf(),
        u.wf(),
        v.wf(),
        qle(x, y),
        qle(u, v),
    ensures
        qle(qadd(x, u), qadd(y, v)),
        qlt(x, y) || qlt(u, v) ==> qlt(qadd(x, u), qadd(y, v)),
{
    lemma_rle_total(x.rat, y.rat);
    lemma_rle_total(u.rat, v.rat);
    lemma_rle_total(x.inf, y.inf);
    lemma_rle_total(u.inf, v.inf);
    lemma_rle_total(radd(x.rat, u.rat), radd(y.rat, v.rat));
    lemma_rle_total(radd(x.inf, u.inf), radd(y.inf, v.inf));
    lemma_radd_mono(x.rat, y.rat, u.rat, v.rat);
    if req(x.rat, y.rat) && req(u.rat, v.rat) {
        lemma_radd_cong(x.rat, y.rat, u.rat, v.rat);
        lemma_radd_mono(x.inf, y.inf, u.inf, v.inf);
    }
}

/// Scaling by a non-negative rational is monotone, by a positive one strictly so, and scaling
/// by a non-positive one reverses the order.
pub proof fn lemma_qscale_mono(x: QD, y: QD, k: Rat)
    requires
        x.wf(),
        y.wf(),
        k.wf(),
        qle(x, y),
    ensures
        rle(rzero(), k) ==> qle(qscale(x, k), qscale(y, k)),
        rlt(rzero(), k) && qlt(x, y) ==> qlt(qscale(x, k), qscale(y, k)),
        rle(k, rzero()) ==> qle(qscale(y, k), qscale(x, k)),
{
    lemma_rat_ops_wf(x.rat, k);
    lemma_rat_ops_wf(y.rat, k);
    lemma_rat_ops_wf(x.inf, k);
    lemma_rat_ops_wf(y.inf, k);
    lemma_rle_total(x.rat, y.rat);
    lemma_rle_total(x.inf, y.inf);
    lemma_rle_total(rmul(x.rat, k), rmul(y.rat, k));
    lemma_rle_total(rmul(x.inf, k), rmul(y.inf, k));
    lemma_rmul_mono(k, x.rat, y.rat);
    if req(x.rat, y.rat) {
        lemma_rmul_cong(x.rat, y.rat, k, k);
        lemma_rmul_mono(k, x.inf, y.inf);
    } else {
        // x.rat < y.rat
        if rlt(rzero(), k) {
            lemma_rmul_mono(k, x.rat, y.rat);
        }
        if rle(k, rzero()) && !rle(rzero(), k) {
            // k < 0: x.rat·k > y.rat·k strictly
            let nk = rneg(k);
            lemma_rat_ops_wf(k, k);
            lemma_rmul_mono(nk, x.rat, y.rat);
            lemma_rat_ring(x.rat, k, k);
            lemma_rat_ring(y.rat, k, k);
            lemma_rmul_neg_strict(k, x.rat, y.rat);
        }
        if req(k, rzero()) {
            lemma_rmul_zero_eq(k, x.rat, y.rat);
            lemma_rmul_zero_eq(k, x.inf, y.inf);
        }
    }
}

/// Multiplying a strict inequality by a negative rational reverses it strictly.
proof fn lemma_rmul_neg_strict(k: Rat, a: Rat, b: Rat)
    requires
        k.wf(),
        a.wf(),
        b.wf(),
        rlt(a, b),
        rlt(k, rzero()),
    ensures
        rlt(rmul(b, k), rmul(a, k)),
{
    let (an, ad, bn, bd, kn, kd) = (a.num, a.den, b.num, b.den, k.num, k.den);
    let x = an * bd;
    let y = bn * ad;
    let s = kn * kd;
    assert((an * kn) * (bd * kd) == x * s) by (nonlinear_arith) requires x == an * bd, s == kn * kd;
    assert((bn * kn) * (ad * kd) == y * s) by (nonlinear_arith) requires y == bn * ad, s == kn * kd;
    assert(s < 0) by (nonlinear_arith) requires kn < 0, kd > 0, s == kn * kd;
    assert(y * s < x * s) by (nonlinear_arith) requires x < y, s < 0;
}

/// Scaling by zero gives equal values.
proof fn lemma_rmul_zero_eq(k: Rat, a: Rat, b: Rat)
    requires
        req(k, rzero()),
    ensures
        req(rmul(a, k), rmul(b, k)),
{
    assert(k.num == 0);
    assert((a.num * k.num) == 0) by (nonlinear_arith) requires k.num == 0;
    assert((b.num * k.num) == 0) by (nonlinear_arith) requires k.num == 0;
    assert(0 * (a.den * k.den) == 0) by (nonlinear_arith);
    assert(0 * (b.den * k.den) == 0) by (nonlinear_arith);
}

/// `x - y` is `x + (-y)`, and `x <= y` iff `0 <= y - x`.
pub proof fn lemma_qsub(x: QD, y: QD)
    requires
        x.wf(),
        y.wf(),
    ensures
        qsub(x, y) == qadd(x, qneg(y)),
        qle(x, y) == qle(qzero(), qsub(y, x)),
        qeq(x, y) == qeq(qsub(y, x), qzero()),
{
    lemma_rsub_zero(y.rat, x.rat);
    lemma_rsub_zero(y.inf, x.inf);
    lemma_rle_total(x.rat, y.rat);
    lemma_rle_total(rzero(), rsub(y.rat, x.rat));
    lemma_req_symm(rsub(y.rat, x.rat), rzero());
}

// ---------------------------------------------------------------------------
// Bounds: rationals in Q_δ
// ---------------------------------------------------------------------------

/// The embedding of `Q` keeps equality and order.
pub proof fn lemma_qd_embed(a: Rat, c: Rat)
    requires
        a.wf(),
        c.wf(),
    ensures
        qle(qof(a), qof(c)) == rle(a, c),
        qlt(qof(a), qof(c)) == rlt(a, c),
        qeq(qof(a), qof(c)) == req(a, c),
{
    lemma_rle_total(a, c);
}

/// A strict upper bound `v < c` holds exactly when `v <= c - δ` holds in `Q_δ`.
pub proof fn lemma_qd_strict_upper(v: Rat, c: Rat)
    requires
        v.wf(),
        c.wf(),
    ensures
        qle(qof(v), qsub(qof(c), qdelta())) == rlt(v, c),
{
    lemma_rsub_zero(c, rzero());
    assert(rsub(c, rzero()).num == c.num * 1 + (-0) * c.den);
    assert((-0) * c.den == 0) by (nonlinear_arith);
    assert(rsub(c, rzero()).den == c.den * 1);
    lemma_rle_cong(v, v, rsub(c, rzero()), c);
    // The infinitesimal part of c - δ is 0 - 1 < 0.
    assert(rsub(rzero(), rone()).num == -1);
    assert(!rle(rzero(), rsub(rzero(), rone())));
}

/// A strict lower bound `c < v` holds exactly when `c + δ <= v` holds in `Q_δ`.
pub proof fn lemma_qd_strict_lower(v: Rat, c: Rat)
    requires
        v.wf(),
        c.wf(),
    ensures
        qle(qadd(qof(c), qdelta()), qof(v)) == rlt(c, v),
{
    assert(radd(c, rzero()).num == c.num * 1 + 0 * c.den);
    assert(0 * c.den == 0) by (nonlinear_arith);
    assert(radd(c, rzero()).den == c.den * 1);
    lemma_rle_cong(radd(c, rzero()), c, v, v);
    // The infinitesimal part of c + δ is 0 + 1 > 0.
    assert(radd(rzero(), rone()).num == 1);
}

// ---------------------------------------------------------------------------
// Integers
// ---------------------------------------------------------------------------

/// `qfloor(x)` is the largest integer `<= x`.
pub proof fn lemma_qfloor(x: QD)
    requires
        x.wf(),
    ensures
        qle(qof(rat(qfloor(x))), x),
        qlt(x, qof(rat(qfloor(x) + 1))),
{
    let a = x.rat;
    let f = rfloor(a);
    lemma_rfloor(a);
    lemma_rat_int(f, f);
    lemma_rle_total(rat(f), a);
    lemma_rle_total(a, rat(f + 1));
    lemma_rle_total(rzero(), x.inf);
    if ris_int(a) {
        if !rle(rzero(), x.inf) {
            // floor is f - 1 < f == a, and x < f because its infinitesimal part is negative.
            lemma_rat_int(f - 1, f);
            lemma_rle_cong(rat(f - 1), rat(f - 1), rat(f), a);
            lemma_req_symm(a, rat(f));
            assert(f - 1 + 1 == f);
        }
    }
}

/// An integer value is its own floor.
pub proof fn lemma_qis_int(x: QD)
    requires
        x.wf(),
        qis_int(x),
    ensures
        qfloor(x) == rfloor(x.rat),
        qeq(x, qof(rat(rfloor(x.rat)))),
{
    lemma_rfloor(x.rat);
}

/// An integer is at most `k` or at least `k + 1`: the two sides of a branch on an integer
/// variable lose no integer value.
pub proof fn lemma_qd_int_split(r: Rat, k: int)
    requires
        r.wf(),
        ris_int(r),
    ensures
        qle(qof(r), qof(rat(k))) || qle(qof(rat(k + 1)), qof(r)),
{
    let f = rfloor(r);
    lemma_rfloor(r);
    lemma_rat_int(f, k);
    lemma_rat_int(k + 1, f);
    lemma_req_symm(r, rat(f));
    lemma_req_refl(rat(k));
    lemma_req_refl(rat(k + 1));
    if f <= k {
        lemma_rle_cong(rat(f), r, rat(k), rat(k));
        lemma_qd_embed(r, rat(k));
    } else {
        lemma_rle_cong(rat(k + 1), rat(k + 1), rat(f), r);
        lemma_qd_embed(rat(k + 1), r);
    }
}

/// The infinitesimal part of an instantiation vanishes when it is zero.
pub proof fn lemma_qinst_rat(x: QD, d: Rat)
    requires
        x.wf(),
        d.wf(),
        req(x.inf, rzero()),
    ensures
        req(qinst(x, d), x.rat),
{
    assert(x.inf.num == 0);
    assert(x.inf.num * d.num == 0) by (nonlinear_arith) requires x.inf.num == 0;
    assert(x.rat.num * (x.inf.den * d.den) + 0 * x.rat.den == x.rat.num * (x.inf.den * d.den))
        by (nonlinear_arith);
    assert((x.rat.num * (x.inf.den * d.den)) * x.rat.den == x.rat.num * (x.rat.den * (x.inf.den
        * d.den))) by (nonlinear_arith);
}

} // verus!
