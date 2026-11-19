// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The Farkas argument behind the simplex's conflict explanations.
//!
//! The simplex stops with a conflict on a row `x = Σ_c a(c)·y_c` whose basic variable `x` is
//! outside one of its bounds, say below its lower bound `L`, and whose non-basic variables cannot
//! move `x` up: every `y_c` with `a(c) > 0` is at (or above) its upper bound `U_c`, and every
//! `y_c` with `a(c) < 0` is at (or below) its lower bound `L_c`. The cited bounds are then
//! infeasible together with the row: under any valuation `y` that satisfies the row and the
//! cited bounds, each term `a(c)·y_c` is at most `a(c)·v_c` (`v` is the current assignment), so
//! `y_x = Σ a(c)·y_c <= Σ a(c)·v_c = v_x < L <= y_x`. The bound above an upper bound is the
//! mirror image.
//!
//! The current assignment lives in `Q_δ` (`qdelta.rs`) and the valuation `y` is rational, so
//! the inequalities are between `Q_δ` values: here a `Q_δ` value is a pair of reals (its parts'
//! values, `rv`), ordered lexicographically (`ple`, which is `qle` by `lemma_qle_ple`). The
//! two lemmas are `lemma_farkas_below` and `lemma_farkas_above`; `lemma_col_below` and
//! `lemma_col_above` give the per-column inequality from the bounds.

use crate::qdelta::*;
use crate::rat::*;
use crate::tableau::*;
use vstd::prelude::*;

verus! {

/// The lexicographic order on pairs: `(a, b) <= (c, d)`, i.e. `a + b·δ <= c + d·δ`.
pub open spec fn ple(a: real, b: real, c: real, d: real) -> bool {
    a < c || (a == c && b <= d)
}

/// `rle` and `rlt` compare values.
pub proof fn lemma_rv_le(a: Rat, b: Rat)
    requires
        a.wf(),
        b.wf(),
    ensures
        rle(a, b) == (rv(a) <= rv(b)),
        rlt(a, b) == (rv(a) < rv(b)),
{
    let (an, ad, bn, bd) = (a.num as real, a.den as real, b.num as real, b.den as real);
    lemma_cast(a.num, b.den);
    lemma_cast(b.num, a.den);
    assert((an * bd <= bn * ad) == (an / ad <= bn / bd)) by (nonlinear_arith)
        requires
            ad > 0real,
            bd > 0real,
    ;
    assert((an * bd < bn * ad) == (an / ad < bn / bd)) by (nonlinear_arith)
        requires
            ad > 0real,
            bd > 0real,
    ;
}

/// `qle` is `ple` on the values of the parts.
pub proof fn lemma_qle_ple(x: QD, y: QD)
    requires
        x.wf(),
        y.wf(),
    ensures
        qle(x, y) == ple(rv(x.rat), rv(x.inf), rv(y.rat), rv(y.inf)),
{
    lemma_rv_le(x.rat, y.rat);
    lemma_rv_le(x.inf, y.inf);
    lemma_rv_req(x.rat, y.rat);
}

/// A rational `r` as a `Q_δ` value has parts `rv(r)` and `0`.
pub proof fn lemma_qof_rv(r: Rat)
    ensures
        rv(qof(r).rat) == rv(r),
        rv(qof(r).inf) == 0real,
        qof(r).inf.wf(),
{
    lemma_rv_int(0);
}

pub proof fn lemma_ple_trans(a: real, b: real, c: real, d: real, e: real, f: real)
    requires
        ple(a, b, c, d),
        ple(c, d, e, f),
    ensures
        ple(a, b, e, f),
{
}

/// `ple` is preserved by addition.
pub proof fn lemma_ple_add(a: real, b: real, c: real, d: real, a2: real, b2: real, c2: real, d2: real)
    requires
        ple(a, b, c, d),
        ple(a2, b2, c2, d2),
    ensures
        ple(a + a2, b + b2, c + c2, d + d2),
{
}

/// Scaling by `k >= 0` keeps `ple`, and scaling by `k <= 0` reverses it.
pub proof fn lemma_ple_scale(k: real, a: real, b: real, c: real, d: real)
    requires
        ple(a, b, c, d),
    ensures
        k >= 0real ==> ple(k * a, k * b, k * c, k * d),
        k <= 0real ==> ple(k * c, k * d, k * a, k * b),
{
    if a < c {
        if k > 0real {
            assert(k * a < k * c) by (nonlinear_arith)
                requires
                    k > 0real,
                    a < c,
            ;
        } else if k < 0real {
            assert(k * c < k * a) by (nonlinear_arith)
                requires
                    k < 0real,
                    a < c,
            ;
        } else {
            assert(k * a == 0real && k * b == 0real && k * c == 0real && k * d == 0real) by (nonlinear_arith)
                requires
                    k == 0real,
            ;
        }
    } else {
        assert(a == c && b <= d);
        assert(k * a == k * c);
        if k >= 0real {
            assert(k * b <= k * d) by (nonlinear_arith)
                requires
                    k >= 0real,
                    b <= d,
            ;
        } else {
            assert(k * d <= k * b) by (nonlinear_arith)
                requires
                    k < 0real,
                    b <= d,
            ;
        }
    }
}

/// `ple` is preserved by finite sums.
pub proof fn lemma_sumr_ple(f: spec_fn(int) -> real, g: spec_fn(int) -> real, h: spec_fn(int) -> real, k: spec_fn(int) -> real, n: int)
    requires
        forall|c: int| 0 <= c < n ==> ple(#[trigger] f(c), g(c), h(c), k(c)),
    ensures
        ple(sumr(f, n), sumr(g, n), sumr(h, n), sumr(k, n)),
    decreases n,
{
    if n > 0 {
        lemma_sumr_ple(f, g, h, k, n - 1);
        assert(ple(f(n - 1), g(n - 1), h(n - 1), k(n - 1)));
        lemma_ple_add(sumr(f, n - 1), sumr(g, n - 1), sumr(h, n - 1), sumr(k, n - 1), f(n - 1), g(n - 1), h(n - 1), k(n - 1));
    }
}

/// The zero function.
pub open spec fn zeros() -> spec_fn(int) -> real {
    |c: int| 0real
}

/// **The conflict below a lower bound.** The current value `(xr, xi)` of the row
/// `x = Σ a(c)·y_c` (with column values `(vr, vi)`) is below the lower bound `(lr, li)`; the
/// valuation `y` satisfies the row (`y0` is its value of `x`) and the lower bound, and each of
/// its terms `a(c)·y(c)` is at most the current term `a(c)·v(c)`. That is impossible.
pub proof fn lemma_farkas_below(
    a: spec_fn(int) -> real,
    n: int,
    vr: spec_fn(int) -> real,
    vi: spec_fn(int) -> real,
    xr: real,
    xi: real,
    y: spec_fn(int) -> real,
    y0: real,
    lr: real,
    li: real,
)
    requires
        xr == sumr(row_terms(a, vr), n),
        xi == sumr(row_terms(a, vi), n),
        y0 == sumr(row_terms(a, y), n),
        !ple(lr, li, xr, xi),
        ple(lr, li, y0, 0real),
        forall|c: int| 0 <= c < n ==> ple(a(c) * #[trigger] y(c), 0real, a(c) * vr(c), a(c) * vi(c)),
    ensures
        false,
{
    let (fy, fr, fi) = (row_terms(a, y), row_terms(a, vr), row_terms(a, vi));
    assert forall|c: int| 0 <= c < n implies ple(#[trigger] fy(c), zeros()(c), fr(c), fi(c)) by {
        assert(ple(a(c) * y(c), 0real, a(c) * vr(c), a(c) * vi(c)));
    }
    lemma_sumr_ple(fy, zeros(), fr, fi, n);
    lemma_sumr_zeros(zeros(), n);
    lemma_ple_trans(lr, li, y0, 0real, xr, xi);
}

/// **The conflict above an upper bound**, the mirror image of `lemma_farkas_below`: the current
/// value is above the upper bound `(ur, ui)`, `y` satisfies the row and the upper bound, and
/// each of its terms is at least the current one.
pub proof fn lemma_farkas_above(
    a: spec_fn(int) -> real,
    n: int,
    vr: spec_fn(int) -> real,
    vi: spec_fn(int) -> real,
    xr: real,
    xi: real,
    y: spec_fn(int) -> real,
    y0: real,
    ur: real,
    ui: real,
)
    requires
        xr == sumr(row_terms(a, vr), n),
        xi == sumr(row_terms(a, vi), n),
        y0 == sumr(row_terms(a, y), n),
        !ple(xr, xi, ur, ui),
        ple(y0, 0real, ur, ui),
        forall|c: int| 0 <= c < n ==> ple(a(c) * vr(c), a(c) * vi(c), a(c) * #[trigger] y(c), 0real),
    ensures
        false,
{
    let (fy, fr, fi) = (row_terms(a, y), row_terms(a, vr), row_terms(a, vi));
    assert forall|c: int| 0 <= c < n implies ple(#[trigger] fr(c), fi(c), fy(c), zeros()(c)) by {
        assert(ple(a(c) * vr(c), a(c) * vi(c), a(c) * y(c), 0real));
    }
    lemma_sumr_ple(fr, fi, fy, zeros(), n);
    lemma_sumr_zeros(zeros(), n);
    lemma_ple_trans(xr, xi, y0, 0real, ur, ui);
}

/// The term of a column, for a conflict below a lower bound: with `a > 0` the column is at
/// (or above) its upper bound `(br, bi)`, which `y` satisfies; with `a < 0` it is at (or below)
/// its lower bound, which `y` satisfies. Either way `a·y <= a·v`.
pub proof fn lemma_col_below(a: real, y: real, br: real, bi: real, vr: real, vi: real)
    requires
        a > 0real ==> ple(y, 0real, br, bi) && ple(br, bi, vr, vi),
        a < 0real ==> ple(br, bi, y, 0real) && ple(vr, vi, br, bi),
    ensures
        ple(a * y, 0real, a * vr, a * vi),
{
    assert(a * 0real == 0real) by (nonlinear_arith);
    if a > 0real {
        lemma_ple_trans(y, 0real, br, bi, vr, vi);
        lemma_ple_scale(a, y, 0real, vr, vi);
    } else if a < 0real {
        lemma_ple_trans(vr, vi, br, bi, y, 0real);
        lemma_ple_scale(a, vr, vi, y, 0real);
    } else {
        assert(a * y == 0real && a * vr == 0real && a * vi == 0real) by (nonlinear_arith)
            requires
                a == 0real,
        ;
    }
}

/// The term of a column, for a conflict above an upper bound: `a·v <= a·y`.
pub proof fn lemma_col_above(a: real, y: real, br: real, bi: real, vr: real, vi: real)
    requires
        a > 0real ==> ple(br, bi, y, 0real) && ple(vr, vi, br, bi),
        a < 0real ==> ple(y, 0real, br, bi) && ple(br, bi, vr, vi),
    ensures
        ple(a * vr, a * vi, a * y, 0real),
{
    assert(a * 0real == 0real) by (nonlinear_arith);
    if a > 0real {
        lemma_ple_trans(vr, vi, br, bi, y, 0real);
        lemma_ple_scale(a, vr, vi, y, 0real);
    } else if a < 0real {
        lemma_ple_trans(y, 0real, br, bi, vr, vi);
        lemma_ple_scale(a, y, 0real, vr, vi);
    } else {
        assert(a * y == 0real && a * vr == 0real && a * vi == 0real) by (nonlinear_arith)
            requires
                a == 0real,
        ;
    }
}

} // verus!
