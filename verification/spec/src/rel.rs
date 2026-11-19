// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The meaning of the simplex front end's linear relations, `Σ aᵢ·xᵢ ⋈ c`.
//!
//! A relation (`RelV`) has a kind `⋈` (`=`, `<=`, `<`, `>=`, `>`), a sequence of terms
//! `(xᵢ, aᵢ)` with rational coefficients, and a rational constant. Its variables are of any
//! type `V` (the solver's `Var`s), and a *valuation* gives each a rational value. Repeated
//! variables and zero coefficients are allowed: the value of the terms is the plain sum
//! `Σ aᵢ·val(xᵢ)` (`lsum`).
//!
//! The solver rewrites a relation in place (`Rel::normalize`, `Rel::tighten_integral`), so
//! what it needs is that each rewrite keeps the solutions:
//! * a sum is unchanged, up to value, by inserting a term (`lemma_lsum_insert`), removing one
//!   (`lemma_lsum_remove`), or adding to one coefficient (`lemma_lsum_add_at`), which is all
//!   that combining repeated variables does;
//! * scaling the terms and the constant by a positive rational keeps the solutions
//!   (`lemma_rel_scale`), and so does negating both and reversing the kind
//!   (`lemma_rel_negate`);
//! * when the value of the terms is an integer (integer coefficients and integer values,
//!   `lemma_lsum_int`), `<= c` is `<= ⌊c⌋`, `< c` is `<= ⌈c⌉ − 1`, `>= c` is `>= ⌈c⌉` and
//!   `> c` is `>= ⌊c⌋ + 1`, and `= c` has no solution unless `c` is an integer
//!   (`lemma_round`).

use crate::rat::*;
use vstd::prelude::*;

verus! {

/// The kind of a relation: `terms ⋈ constant`.
pub enum RKind {
    Eq,
    Le,
    Lt,
    Ge,
    Gt,
}

/// The kind after multiplying both sides by `-1`.
pub open spec fn rkind_reverse(k: RKind) -> RKind {
    match k {
        RKind::Eq => RKind::Eq,
        RKind::Le => RKind::Ge,
        RKind::Lt => RKind::Gt,
        RKind::Ge => RKind::Le,
        RKind::Gt => RKind::Lt,
    }
}

/// `l ⋈ c`.
pub open spec fn kind_holds(k: RKind, l: Rat, c: Rat) -> bool {
    match k {
        RKind::Eq => req(l, c),
        RKind::Le => rle(l, c),
        RKind::Lt => rlt(l, c),
        RKind::Ge => rle(c, l),
        RKind::Gt => rlt(c, l),
    }
}

/// `Σ terms ⋈ constant`.
pub struct RelV<V> {
    pub kind: RKind,
    pub terms: Seq<(V, Rat)>,
    pub constant: Rat,
}

/// Every value is a well-formed rational.
pub open spec fn val_wf<V>(val: spec_fn(V) -> Rat) -> bool {
    forall|v: V| (#[trigger] val(v)).wf()
}

pub open spec fn terms_wf<V>(ts: Seq<(V, Rat)>) -> bool {
    forall|i: int| 0 <= i < ts.len() ==> (#[trigger] ts[i]).1.wf()
}

/// The value of the term `(x, a)`: `a·val(x)`.
pub open spec fn tval<V>(val: spec_fn(V) -> Rat, t: (V, Rat)) -> Rat {
    rmul(t.1, val(t.0))
}

/// `Σ aᵢ·val(xᵢ)` over the first `n` terms.
pub open spec fn rsum<V>(val: spec_fn(V) -> Rat, ts: Seq<(V, Rat)>, n: int) -> Rat
    decreases n,
{
    if n <= 0 {
        rzero()
    } else {
        radd(rsum(val, ts, n - 1), tval(val, ts[n - 1]))
    }
}

/// `Σ aᵢ·val(xᵢ)`.
pub open spec fn lsum<V>(val: spec_fn(V) -> Rat, ts: Seq<(V, Rat)>) -> Rat {
    rsum(val, ts, ts.len() as int)
}

/// The relation holds under `val`.
pub open spec fn rel_holds<V>(val: spec_fn(V) -> Rat, r: RelV<V>) -> bool {
    kind_holds(r.kind, lsum(val, r.terms), r.constant)
}

/// `t` is `s` with every coefficient multiplied by `k` (up to value).
pub open spec fn scaled_by<V>(s: Seq<(V, Rat)>, t: Seq<(V, Rat)>, k: Rat) -> bool {
    &&& s.len() == t.len()
    &&& forall|i: int| 0 <= i < s.len() ==> (#[trigger] t[i]).0 == s[i].0 && req(t[i].1, rmul(s[i].1, k))
}

// ---------------------------------------------------------------------------
// Rational helpers
// ---------------------------------------------------------------------------

/// `(a + b) + c == (a + c) + b`, up to value.
pub proof fn lemma_radd_swap(a: Rat, b: Rat, c: Rat)
    requires
        a.wf(),
        b.wf(),
        c.wf(),
    ensures
        req(radd(radd(a, b), c), radd(radd(a, c), b)),
{
    let (an, ad, bn, bd, cn, cd) = (a.num, a.den, b.num, b.den, c.num, c.den);
    assert((an * bd + bn * ad) * cd == (an * bd) * cd + (bn * ad) * cd) by (nonlinear_arith);
    assert((an * cd + cn * ad) * bd == (an * cd) * bd + (cn * ad) * bd) by (nonlinear_arith);
    assert((an * bd) * cd == (an * cd) * bd) by (nonlinear_arith);
    assert((bn * ad) * cd == bn * (ad * cd)) by (nonlinear_arith);
    assert(cn * (ad * bd) == (cn * ad) * bd) by (nonlinear_arith);
    assert((ad * bd) * cd == (ad * cd) * bd) by (nonlinear_arith);
    assert(radd(radd(a, b), c) == radd(radd(a, c), b));
}

/// `(a + b) + c == a + (b + c)`, up to value.
pub proof fn lemma_radd_assoc(a: Rat, b: Rat, c: Rat)
    requires
        a.wf(),
        b.wf(),
        c.wf(),
    ensures
        req(radd(radd(a, b), c), radd(a, radd(b, c))),
        req(radd(a, radd(b, c)), radd(radd(a, b), c)),
{
    lemma_rat_ring(a, b, c);
}

/// `a == b + z` with `z == 0` gives `a == b`; `a + z == a` for `z == 0`.
pub proof fn lemma_radd_zero(a: Rat, z: Rat)
    requires
        a.wf(),
        z.wf(),
        req(z, rzero()),
    ensures
        req(radd(a, z), a),
{
    assert(z.num == 0) by (nonlinear_arith) requires z.num * 1 == 0 * z.den;
    assert(radd(a, z).num == a.num * z.den) by (nonlinear_arith) requires z.num == 0;
    assert(radd(a, z).num * a.den == a.num * radd(a, z).den) by (nonlinear_arith)
        requires
            radd(a, z).num == a.num * z.den,
            radd(a, z).den == a.den * z.den,
    ;
}

/// `0·x == 0` for `0` of any representation.
pub proof fn lemma_rmul_zero(z: Rat, x: Rat)
    requires
        z.wf(),
        x.wf(),
        req(z, rzero()),
    ensures
        req(rmul(z, x), rzero()),
{
    assert(z.num == 0) by (nonlinear_arith) requires z.num * 1 == 0 * z.den;
    assert(rmul(z, x).num == 0) by (nonlinear_arith) requires z.num == 0;
}

/// Equal values have equal products with `x`, and `(a + b)·x == a·x + b·x`.
pub proof fn lemma_rmul_dist(a: Rat, b: Rat, x: Rat)
    requires
        a.wf(),
        b.wf(),
        x.wf(),
    ensures
        req(rmul(radd(a, b), x), radd(rmul(a, x), rmul(b, x))),
{
    lemma_rat_ring(a, b, x);
}

/// `(a·k)·x` and `(a·x)·k` are the same pair.
pub proof fn lemma_rmul_swap(a: Rat, k: Rat, x: Rat)
    ensures
        rmul(rmul(a, k), x) == rmul(rmul(a, x), k),
{
    assert((a.num * k.num) * x.num == (a.num * x.num) * k.num) by (nonlinear_arith);
    assert((a.den * k.den) * x.den == (a.den * x.den) * k.den) by (nonlinear_arith);
}

/// A value equal to a non-zero value is non-zero.
pub proof fn lemma_req_nonzero(a: Rat, b: Rat)
    requires
        a.wf(),
        b.wf(),
        req(a, b),
    ensures
        (a.num == 0) == (b.num == 0),
{
    if a.num == 0 {
        assert(b.num * a.den == 0);
        assert(b.num == 0) by (nonlinear_arith) requires b.num * a.den == 0, a.den > 0;
    }
    if b.num == 0 {
        assert(a.num * b.den == 0);
        assert(a.num == 0) by (nonlinear_arith) requires a.num * b.den == 0, b.den > 0;
    }
}

/// The product of two non-zero rationals is non-zero.
pub proof fn lemma_rmul_nonzero(a: Rat, b: Rat)
    requires
        a.num != 0,
        b.num != 0,
    ensures
        rmul(a, b).num != 0,
{
    assert(a.num * b.num != 0) by (nonlinear_arith) requires a.num != 0, b.num != 0;
}

/// `a·(-1)` is `-a`, and `-a` is `a·(-1)` up to value.
pub proof fn lemma_rmul_minus_one(a: Rat)
    ensures
        rmul(a, rat(-1)) == rneg(a),
{
}

/// For `b > 0`, `a / b` is `a·(1/b)`, with `1/b` (`rinv`) positive.
pub open spec fn rinv(b: Rat) -> Rat {
    Rat { num: b.den, den: b.num }
}

pub proof fn lemma_rdiv_pos(a: Rat, b: Rat)
    requires
        b.wf(),
        b.num > 0,
    ensures
        rdiv(a, b) == rmul(a, rinv(b)),
        rinv(b).wf(),
        rlt(rzero(), rinv(b)),
{
}

// ---------------------------------------------------------------------------
// Integers
// ---------------------------------------------------------------------------

/// Being an integer is a property of the value.
pub proof fn lemma_ris_int_cong(a: Rat, b: Rat)
    requires
        a.wf(),
        b.wf(),
        req(a, b),
    ensures
        ris_int(a) == ris_int(b),
{
    lemma_rfloor(a);
    lemma_rfloor(b);
    if ris_int(a) {
        let n = rfloor(a);
        lemma_req_symm(a, b);
        lemma_req_trans(b, a, rat(n));
        assert(b.num == n * b.den);
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n, b.den);
    }
    if ris_int(b) {
        let n = rfloor(b);
        lemma_req_trans(a, b, rat(n));
        assert(a.num == n * a.den);
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n, a.den);
    }
}

/// An integer is `rat(n)` for its floor `n`.
pub proof fn lemma_int_rat(a: Rat)
    requires
        a.wf(),
        ris_int(a),
    ensures
        req(a, rat(rfloor(a))),
{
    lemma_rfloor(a);
}

/// Sums and products of integers are integers.
pub proof fn lemma_int_ops(a: Rat, b: Rat)
    requires
        a.wf(),
        b.wf(),
        ris_int(a),
        ris_int(b),
    ensures
        ris_int(radd(a, b)),
        ris_int(rmul(a, b)),
{
    let m = rfloor(a);
    let n = rfloor(b);
    lemma_int_rat(a);
    lemma_int_rat(b);
    lemma_rat_ops_wf(a, b);
    lemma_rat_ops_wf(rat(m), rat(n));
    lemma_rat_int(m, n);
    lemma_rat_int(m + n, m * n);
    lemma_radd_cong(a, rat(m), b, rat(n));
    lemma_rmul_cong(a, rat(m), b, rat(n));
    lemma_req_trans(radd(a, b), radd(rat(m), rat(n)), rat(m + n));
    lemma_req_trans(rmul(a, b), rmul(rat(m), rat(n)), rat(m * n));
    lemma_ris_int_cong(radd(a, b), rat(m + n));
    lemma_ris_int_cong(rmul(a, b), rat(m * n));
}

/// `n <= m` between integers, as rationals.
proof fn lemma_rat_le(n: int, m: int)
    ensures
        rle(rat(n), rat(m)) == (n <= m),
        rlt(rat(n), rat(m)) == (n < m),
        rat(n).wf(),
{
}

/// Rounding a bound against an integer value: for an integer `l`,
/// `l <= c` iff `l <= ⌊c⌋`, `l < c` iff `l <= ⌈c⌉ − 1`, `c <= l` iff `⌈c⌉ <= l`,
/// `c < l` iff `⌊c⌋ + 1 <= l`, and `l = c` only if `c` is an integer.
pub proof fn lemma_round(l: Rat, c: Rat)
    requires
        l.wf(),
        c.wf(),
        ris_int(l),
    ensures
        rle(l, c) == rle(l, rat(rfloor(c))),
        rlt(l, c) == rle(l, rat(rceil(c) - 1)),
        rle(c, l) == rle(rat(rceil(c)), l),
        rlt(c, l) == rle(rat(rfloor(c) + 1), l),
        req(l, c) ==> ris_int(c),
{
    let n = rfloor(l);
    let f = rfloor(c);
    let e = rceil(c);
    lemma_int_rat(l);
    lemma_rfloor(c);
    lemma_rat_le(n, f);
    lemma_rat_le(n, e);
    lemma_rat_le(n, e - 1);
    lemma_rat_le(f, n);
    lemma_rat_le(e, n);
    lemma_rat_le(f + 1, n);
    lemma_rat_le(f + 1, f + 1);
    lemma_rat_le(e - 1, e - 1);
    lemma_req_refl(c);
    lemma_req_refl(rat(f));
    lemma_req_refl(rat(e - 1));
    lemma_req_refl(rat(e));
    lemma_req_refl(rat(f + 1));
    // Replace `l` by the integer `rat(n)` everywhere.
    lemma_rle_cong(l, rat(n), c, c);
    lemma_rle_cong(c, c, l, rat(n));
    lemma_rle_cong(l, rat(n), rat(f), rat(f));
    lemma_rle_cong(l, rat(n), rat(e - 1), rat(e - 1));
    lemma_rle_cong(rat(e), rat(e), l, rat(n));
    lemma_rle_cong(rat(f + 1), rat(f + 1), l, rat(n));
    lemma_rle_total(rat(n), c);
    lemma_rle_total(c, rat(n));
    // `rat(n) <= c` iff `n <= f`.
    if n <= f {
        lemma_rle_trans(rat(n), rat(f), c);
    } else {
        lemma_rat_le(f + 1, n);
        lemma_rle_trans(c, rat(f + 1), rat(n));
    }
    // `rat(n) < c` iff `n <= e - 1`.
    if n <= e - 1 {
        lemma_rle_trans(rat(n), rat(e - 1), c);
    } else {
        lemma_rle_trans(c, rat(e), rat(n));
    }
    // `c <= rat(n)` iff `e <= n`.
    if e <= n {
        lemma_rle_trans(c, rat(e), rat(n));
    } else {
        lemma_rle_trans(rat(n), rat(e - 1), c);
    }
    // `c < rat(n)` iff `f + 1 <= n`.
    if f + 1 <= n {
        lemma_rle_trans(c, rat(f + 1), rat(n));
    } else {
        lemma_rle_trans(rat(n), rat(f), c);
    }
    if req(l, c) {
        lemma_ris_int_cong(l, c);
    }
}

// ---------------------------------------------------------------------------
// Sums
// ---------------------------------------------------------------------------

pub proof fn lemma_rsum_wf<V>(val: spec_fn(V) -> Rat, ts: Seq<(V, Rat)>, n: int)
    requires
        val_wf(val),
        terms_wf(ts),
        n <= ts.len(),
    ensures
        rsum(val, ts, n).wf(),
    decreases n,
{
    if n > 0 {
        lemma_rsum_wf(val, ts, n - 1);
        assert(ts[n - 1].1.wf());
        assert(val(ts[n - 1].0).wf());
        lemma_rat_ops_wf(ts[n - 1].1, val(ts[n - 1].0));
        lemma_rat_ops_wf(rsum(val, ts, n - 1), tval(val, ts[n - 1]));
    } else {
        lemma_rat_ops_wf(rzero(), rzero());
    }
}

pub proof fn lemma_lsum_wf<V>(val: spec_fn(V) -> Rat, ts: Seq<(V, Rat)>)
    requires
        val_wf(val),
        terms_wf(ts),
    ensures
        lsum(val, ts).wf(),
{
    lemma_rsum_wf(val, ts, ts.len() as int);
}

pub proof fn lemma_tval_wf<V>(val: spec_fn(V) -> Rat, t: (V, Rat))
    requires
        val_wf(val),
        t.1.wf(),
    ensures
        tval(val, t).wf(),
{
    assert(val(t.0).wf());
    lemma_rat_ops_wf(t.1, val(t.0));
}

/// A partial sum only reads its prefix.
pub proof fn lemma_rsum_prefix<V>(val: spec_fn(V) -> Rat, s: Seq<(V, Rat)>, t: Seq<(V, Rat)>, n: int)
    requires
        n <= s.len(),
        n <= t.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] s[j] == t[j],
    ensures
        rsum(val, s, n) == rsum(val, t, n),
    decreases n,
{
    if n > 0 {
        lemma_rsum_prefix(val, s, t, n - 1);
    }
}

/// Appending a term adds its value.
pub proof fn lemma_lsum_push<V>(val: spec_fn(V) -> Rat, s: Seq<(V, Rat)>, x: (V, Rat))
    ensures
        lsum(val, s.push(x)) == radd(lsum(val, s), tval(val, x)),
{
    lemma_rsum_prefix(val, s, s.push(x), s.len() as int);
}

/// Inserting a term anywhere adds its value.
pub proof fn lemma_lsum_insert<V>(val: spec_fn(V) -> Rat, s: Seq<(V, Rat)>, p: int, x: (V, Rat))
    requires
        val_wf(val),
        terms_wf(s),
        x.1.wf(),
        0 <= p <= s.len(),
    ensures
        req(lsum(val, s.insert(p, x)), radd(lsum(val, s), tval(val, x))),
    decreases s.len(),
{
    if p == s.len() {
        assert(s.insert(p, x) =~= s.push(x));
        lemma_lsum_push(val, s, x);
        lemma_req_refl(lsum(val, s.insert(p, x)));
    } else {
        let s0 = s.drop_last();
        let y = s.last();
        assert(s =~= s0.push(y));
        assert(s.insert(p, x) =~= s0.insert(p, x).push(y));
        assert(terms_wf(s0)) by {
            assert forall|i: int| 0 <= i < s0.len() implies (#[trigger] s0[i]).1.wf() by {
                assert(s0[i] == s[i]);
            }
        }
        assert(terms_wf(s0.insert(p, x))) by {
            assert forall|i: int| 0 <= i < s0.insert(p, x).len() implies (#[trigger] s0.insert(p, x)[i]).1.wf() by {
                if i < p {
                    assert(s0.insert(p, x)[i] == s0[i]);
                } else if i > p {
                    assert(s0.insert(p, x)[i] == s0[i - 1]);
                }
            }
        }
        assert(y.1.wf()) by {
            assert(s[s.len() - 1] == y);
        }
        lemma_lsum_insert(val, s0, p, x);
        lemma_lsum_push(val, s0.insert(p, x), y);
        lemma_lsum_push(val, s0, y);
        let a = lsum(val, s0);
        let b = tval(val, x);
        let c = tval(val, y);
        let ins = lsum(val, s0.insert(p, x));
        lemma_lsum_wf(val, s0);
        lemma_lsum_wf(val, s0.insert(p, x));
        lemma_tval_wf(val, x);
        lemma_tval_wf(val, y);
        lemma_rat_ops_wf(a, b);
        lemma_rat_ops_wf(a, c);
        lemma_rat_ops_wf(ins, c);
        lemma_rat_ops_wf(radd(a, b), c);
        lemma_rat_ops_wf(radd(a, c), b);
        // ins + c ~ (a + b) + c ~ (a + c) + b
        lemma_req_refl(c);
        lemma_radd_cong(ins, radd(a, b), c, c);
        lemma_radd_swap(a, b, c);
        lemma_req_trans(radd(ins, c), radd(radd(a, b), c), radd(radd(a, c), b));
    }
}

/// Removing a term subtracts its value: `Σ s == Σ (s without p) + s[p]`.
pub proof fn lemma_lsum_remove<V>(val: spec_fn(V) -> Rat, s: Seq<(V, Rat)>, p: int)
    requires
        val_wf(val),
        terms_wf(s),
        0 <= p < s.len(),
    ensures
        req(lsum(val, s), radd(lsum(val, s.remove(p)), tval(val, s[p]))),
{
    let r = s.remove(p);
    assert(r.insert(p, s[p]) =~= s);
    assert(terms_wf(r)) by {
        assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i]).1.wf() by {
            if i < p {
                assert(r[i] == s[i]);
            } else {
                assert(r[i] == s[i + 1]);
            }
        }
    }
    lemma_lsum_insert(val, r, p, s[p]);
}

/// Adding `d` to the coefficient at `p` adds `d·val(x)`, where `x` is the variable at `p`.
pub proof fn lemma_lsum_add_at<V>(val: spec_fn(V) -> Rat, s: Seq<(V, Rat)>, p: int, c2: Rat, d: Rat)
    requires
        val_wf(val),
        terms_wf(s),
        0 <= p < s.len(),
        c2.wf(),
        d.wf(),
        req(c2, radd(s[p].1, d)),
    ensures
        req(lsum(val, s.update(p, (s[p].0, c2))), radd(lsum(val, s), tval(val, (s[p].0, d)))),
{
    let x = (s[p].0, c2);
    let u = s.update(p, x);
    assert(u.remove(p) =~= s.remove(p));
    assert(terms_wf(u)) by {
        assert forall|i: int| 0 <= i < u.len() implies (#[trigger] u[i]).1.wf() by {
            if i != p {
                assert(u[i] == s[i]);
            }
        }
    }
    assert(terms_wf(s.remove(p))) by {
        assert forall|i: int| 0 <= i < s.remove(p).len() implies (#[trigger] s.remove(p)[i]).1.wf() by {
            if i < p {
                assert(s.remove(p)[i] == s[i]);
            } else {
                assert(s.remove(p)[i] == s[i + 1]);
            }
        }
    }
    lemma_lsum_remove(val, s, p);
    lemma_lsum_remove(val, u, p);
    let r = lsum(val, s.remove(p));
    let v = val(s[p].0);
    let a = s[p].1;
    assert(a.wf());
    assert(v.wf());
    let tc = tval(val, s[p]);
    let td = tval(val, (s[p].0, d));
    let tx = tval(val, x);
    lemma_lsum_wf(val, s.remove(p));
    lemma_lsum_wf(val, s);
    lemma_lsum_wf(val, u);
    lemma_rat_ops_wf(a, d);
    lemma_rat_ops_wf(a, v);
    lemma_rat_ops_wf(d, v);
    lemma_rat_ops_wf(c2, v);
    lemma_rat_ops_wf(radd(a, d), v);
    lemma_rat_ops_wf(r, tc);
    lemma_rat_ops_wf(r, tx);
    lemma_rat_ops_wf(tc, td);
    lemma_rat_ops_wf(r, radd(tc, td));
    lemma_rat_ops_wf(radd(r, tc), td);
    lemma_rat_ops_wf(lsum(val, s), td);
    // tx = c2·v ~ (a + d)·v ~ a·v + d·v = tc + td
    lemma_req_refl(v);
    lemma_rmul_cong(c2, radd(a, d), v, v);
    lemma_rmul_dist(a, d, v);
    lemma_req_trans(tx, rmul(radd(a, d), v), radd(tc, td));
    // lsum(u) ~ r + tx ~ r + (tc + td) ~ (r + tc) + td ~ lsum(s) + td
    lemma_req_refl(r);
    lemma_radd_cong(r, r, tx, radd(tc, td));
    lemma_req_trans(lsum(val, u), radd(r, tx), radd(r, radd(tc, td)));
    lemma_radd_assoc(r, tc, td);
    lemma_req_trans(lsum(val, u), radd(r, radd(tc, td)), radd(radd(r, tc), td));
    lemma_req_symm(lsum(val, s), radd(r, tc));
    lemma_req_refl(td);
    lemma_radd_cong(radd(r, tc), lsum(val, s), td, td);
    lemma_req_trans(lsum(val, u), radd(radd(r, tc), td), radd(lsum(val, s), td));
}

/// Removing a term with a zero coefficient keeps the sum.
pub proof fn lemma_lsum_remove_zero<V>(val: spec_fn(V) -> Rat, s: Seq<(V, Rat)>, p: int)
    requires
        val_wf(val),
        terms_wf(s),
        0 <= p < s.len(),
        req(s[p].1, rzero()),
    ensures
        req(lsum(val, s.remove(p)), lsum(val, s)),
{
    lemma_lsum_remove(val, s, p);
    let r = lsum(val, s.remove(p));
    let z = tval(val, s[p]);
    assert(terms_wf(s.remove(p))) by {
        assert forall|i: int| 0 <= i < s.remove(p).len() implies (#[trigger] s.remove(p)[i]).1.wf() by {
            if i < p {
                assert(s.remove(p)[i] == s[i]);
            } else {
                assert(s.remove(p)[i] == s[i + 1]);
            }
        }
    }
    lemma_lsum_wf(val, s.remove(p));
    lemma_lsum_wf(val, s);
    assert(s[p].1.wf());
    assert(val(s[p].0).wf());
    lemma_tval_wf(val, s[p]);
    lemma_rmul_zero(s[p].1, val(s[p].0));
    lemma_radd_zero(r, z);
    lemma_rat_ops_wf(r, z);
    lemma_req_symm(lsum(val, s), radd(r, z));
    lemma_req_trans(r, radd(r, z), lsum(val, s));
    lemma_req_symm(radd(r, z), r);
}

/// Scaling every coefficient by `k` scales the sum by `k`.
pub proof fn lemma_rsum_scale<V>(val: spec_fn(V) -> Rat, s: Seq<(V, Rat)>, t: Seq<(V, Rat)>, k: Rat, n: int)
    requires
        val_wf(val),
        terms_wf(s),
        terms_wf(t),
        k.wf(),
        scaled_by(s, t, k),
        0 <= n <= s.len(),
    ensures
        req(rsum(val, t, n), rmul(rsum(val, s, n), k)),
    decreases n,
{
    lemma_rsum_wf(val, s, n);
    lemma_rsum_wf(val, t, n);
    if n == 0 {
        lemma_rat_ring(k, rzero(), rzero());
        lemma_rat_ops_wf(k, rzero());
        lemma_rmul_zero(rzero(), k);
        lemma_req_symm(rmul(rzero(), k), rzero());
    } else {
        lemma_rsum_scale(val, s, t, k, n - 1);
        let i = n - 1;
        let ps = rsum(val, s, i);
        let pt = rsum(val, t, i);
        let v = val(s[i].0);
        let a = s[i].1;
        let b = t[i].1;
        assert(t[i].0 == s[i].0 && req(b, rmul(a, k)));
        assert(a.wf() && b.wf() && v.wf());
        lemma_rsum_wf(val, s, i);
        lemma_rsum_wf(val, t, i);
        lemma_rat_ops_wf(a, k);
        lemma_rat_ops_wf(a, v);
        lemma_rat_ops_wf(b, v);
        lemma_rat_ops_wf(rmul(a, k), v);
        lemma_rat_ops_wf(rmul(a, v), k);
        lemma_rat_ops_wf(ps, k);
        lemma_rat_ops_wf(ps, rmul(a, v));
        lemma_rat_ops_wf(rmul(ps, k), rmul(rmul(a, v), k));
        lemma_rat_ops_wf(pt, rmul(b, v));
        lemma_rat_ops_wf(radd(ps, rmul(a, v)), k);
        // b·v ~ (a·k)·v == (a·v)·k
        lemma_req_refl(v);
        lemma_rmul_cong(b, rmul(a, k), v, v);
        lemma_rmul_swap(a, k, v);
        // pt + b·v ~ ps·k + (a·v)·k ~ (ps + a·v)·k
        lemma_radd_cong(pt, rmul(ps, k), rmul(b, v), rmul(rmul(a, v), k));
        lemma_rmul_dist(ps, rmul(a, v), k);
        lemma_req_symm(rmul(radd(ps, rmul(a, v)), k), radd(rmul(ps, k), rmul(rmul(a, v), k)));
        lemma_req_trans(
            radd(pt, rmul(b, v)),
            radd(rmul(ps, k), rmul(rmul(a, v), k)),
            rmul(radd(ps, rmul(a, v)), k),
        );
    }
}

pub proof fn lemma_lsum_scale<V>(val: spec_fn(V) -> Rat, s: Seq<(V, Rat)>, t: Seq<(V, Rat)>, k: Rat)
    requires
        val_wf(val),
        terms_wf(s),
        terms_wf(t),
        k.wf(),
        scaled_by(s, t, k),
    ensures
        req(lsum(val, t), rmul(lsum(val, s), k)),
{
    lemma_rsum_scale(val, s, t, k, s.len() as int);
}

/// A sum of integer multiples of integers is an integer.
pub proof fn lemma_rsum_int<V>(val: spec_fn(V) -> Rat, s: Seq<(V, Rat)>, n: int)
    requires
        val_wf(val),
        terms_wf(s),
        n <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> ris_int((#[trigger] s[i]).1) && ris_int(val(s[i].0)),
    ensures
        ris_int(rsum(val, s, n)),
    decreases n,
{
    if n > 0 {
        lemma_rsum_int(val, s, n - 1);
        lemma_rsum_wf(val, s, n - 1);
        let t = s[n - 1];
        assert(ris_int(t.1) && ris_int(val(t.0)) && t.1.wf() && val(t.0).wf());
        lemma_int_ops(t.1, val(t.0));
        lemma_tval_wf(val, t);
        lemma_int_ops(rsum(val, s, n - 1), tval(val, t));
    } else {
        lemma_rat_int(0, 0);
    }
}

pub proof fn lemma_lsum_int<V>(val: spec_fn(V) -> Rat, s: Seq<(V, Rat)>)
    requires
        val_wf(val),
        terms_wf(s),
        forall|i: int| 0 <= i < s.len() ==> ris_int((#[trigger] s[i]).1) && ris_int(val(s[i].0)),
    ensures
        ris_int(lsum(val, s)),
{
    lemma_rsum_int(val, s, s.len() as int);
}

// ---------------------------------------------------------------------------
// Relations
// ---------------------------------------------------------------------------

/// `⋈` is about values.
pub proof fn lemma_kind_cong(k: RKind, l: Rat, l2: Rat, c: Rat, c2: Rat)
    requires
        l.wf(),
        l2.wf(),
        c.wf(),
        c2.wf(),
        req(l, l2),
        req(c, c2),
    ensures
        kind_holds(k, l, c) == kind_holds(k, l2, c2),
{
    lemma_rle_cong(l, l2, c, c2);
    lemma_rle_cong(c, c2, l, l2);
    lemma_rle_total(l, c);
    lemma_rle_total(l2, c2);
}

/// Multiplying both sides by a positive rational keeps `⋈`.
pub proof fn lemma_kind_scale(k: RKind, l: Rat, c: Rat, s: Rat)
    requires
        l.wf(),
        c.wf(),
        s.wf(),
        rlt(rzero(), s),
    ensures
        kind_holds(k, rmul(l, s), rmul(c, s)) == kind_holds(k, l, c),
{
    assert(rle(rzero(), s));
    lemma_rle_total(l, c);
    lemma_rle_total(rmul(l, s), rmul(c, s));
    if rle(l, c) {
        lemma_rmul_mono(s, l, c);
    }
    if rle(c, l) {
        lemma_rmul_mono(s, c, l);
    }
}

/// Multiplying both sides by `-1` reverses `⋈`.
pub proof fn lemma_kind_negate(k: RKind, l: Rat, c: Rat)
    ensures
        kind_holds(rkind_reverse(k), rneg(l), rneg(c)) == kind_holds(k, l, c),
{
    assert((-l.num) * c.den == -(l.num * c.den)) by (nonlinear_arith);
    assert((-c.num) * l.den == -(c.num * l.den)) by (nonlinear_arith);
}

/// Scaling the terms and the constant by a positive `k` keeps the solutions.
pub proof fn lemma_rel_scale<V>(val: spec_fn(V) -> Rat, r: RelV<V>, r2: RelV<V>, k: Rat)
    requires
        val_wf(val),
        terms_wf(r.terms),
        terms_wf(r2.terms),
        r.constant.wf(),
        r2.constant.wf(),
        k.wf(),
        rlt(rzero(), k),
        r2.kind == r.kind,
        scaled_by(r.terms, r2.terms, k),
        req(r2.constant, rmul(r.constant, k)),
    ensures
        rel_holds(val, r2) == rel_holds(val, r),
{
    let l = lsum(val, r.terms);
    lemma_lsum_wf(val, r.terms);
    lemma_lsum_wf(val, r2.terms);
    lemma_lsum_scale(val, r.terms, r2.terms, k);
    lemma_rat_ops_wf(l, k);
    lemma_rat_ops_wf(r.constant, k);
    lemma_kind_cong(r.kind, lsum(val, r2.terms), rmul(l, k), r2.constant, rmul(r.constant, k));
    lemma_kind_scale(r.kind, l, r.constant, k);
}

/// Negating the terms and the constant and reversing the kind keeps the solutions.
pub proof fn lemma_rel_negate<V>(val: spec_fn(V) -> Rat, r: RelV<V>, r2: RelV<V>)
    requires
        val_wf(val),
        terms_wf(r.terms),
        terms_wf(r2.terms),
        r.constant.wf(),
        r2.constant.wf(),
        r2.kind == rkind_reverse(r.kind),
        scaled_by(r.terms, r2.terms, rat(-1)),
        req(r2.constant, rneg(r.constant)),
    ensures
        rel_holds(val, r2) == rel_holds(val, r),
{
    let l = lsum(val, r.terms);
    lemma_lsum_wf(val, r.terms);
    lemma_lsum_wf(val, r2.terms);
    lemma_lsum_scale(val, r.terms, r2.terms, rat(-1));
    lemma_rmul_minus_one(l);
    lemma_rat_ops_wf(l, l);
    lemma_rat_ops_wf(r.constant, r.constant);
    lemma_kind_cong(r2.kind, lsum(val, r2.terms), rneg(l), r2.constant, rneg(r.constant));
    lemma_kind_negate(r.kind, l, r.constant);
}

} // verus!
