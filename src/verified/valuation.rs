// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! A valuation that satisfies the simplex's definitions (verified, proofs only).
//!
//! A conflict of the arithmetic backend is a [`Refutation`]: no integer valuation that satisfies
//! its definitions `D` (the slack definitions `s = Σ aᵢ·xᵢ` of the basis) and the permanent
//! relations satisfies every cited relation. To turn it into a valid clause, an interpretation
//! must give a valuation of the backend's variables that satisfies `D` and is integral. This
//! module builds it: any valuation `y0` of the variables is extended by the definitions in order,
//! each slack getting the value of its terms ([`ext_val`], [`def_val`]). Because the definitions
//! are well founded (`defs_ord`: distinct slacks, and no definition mentions the slack of itself
//! or of a later one), the result satisfies every definition, and it agrees with `y0` on every
//! variable that is not a slack ([`lemma_valuation`]). Because an `Int` slack's definition has
//! integer coefficients over `Int` variables (`defs_int`, checked when the basis adds a
//! definition), an integral `y0` gives an integral result.
//!
//! [`lemma_refutation_val`] states it for the definitions of a [`Refutation`], whose type
//! invariant carries `defs_ord` and `defs_int`.

#[cfg(verus_only)]
use crate::arithmetic::lia::variables::{Var, VarType};
#[cfg(verus_only)]
use crate::verified::basis::*;
#[cfg(verus_only)]
use crate::verified::linear_rel::int_val;
#[cfg(verus_only)]
use sundance_spec::rat::*;
#[cfg(verus_only)]
use sundance_spec::rel::*;
use vstd::prelude::*;

verus! {

/// `y0` extended by the first `n` definitions, in order: the slack of the `k`-th gets the value
/// of its terms under `y0` extended by the definitions before it.
pub open spec fn ext_val(defs: Seq<Def>, y0: spec_fn(Var) -> Rat, n: int) -> spec_fn(Var) -> Rat
    decreases n,
{
    if n <= 0 {
        y0
    } else {
        let y = ext_val(defs, y0, n - 1);
        let d = defs[n - 1];
        |v: Var| if v == d.0 { lsum(y, d.1) } else { y(v) }
    }
}

/// `y0` extended by every definition.
pub open spec fn def_val(defs: Seq<Def>, y0: spec_fn(Var) -> Rat) -> spec_fn(Var) -> Rat {
    ext_val(defs, y0, defs.len() as int)
}

/// `v` is the slack of a definition.
pub open spec fn is_slack(defs: Seq<Def>, v: Var) -> bool {
    exists|k: int| 0 <= k < defs.len() && (#[trigger] defs[k]).0 == v
}

/// One step of the extension.
proof fn lemma_ext_step(defs: Seq<Def>, y0: spec_fn(Var) -> Rat, n: int, v: Var)
    requires
        0 < n,
    ensures
        ext_val(defs, y0, n)(v) == if v == defs[n - 1].0 {
            lsum(ext_val(defs, y0, n - 1), defs[n - 1].1)
        } else {
            ext_val(defs, y0, n - 1)(v)
        },
{
}

/// The extension changes only the slacks of the definitions it processes.
pub proof fn lemma_ext_off(defs: Seq<Def>, y0: spec_fn(Var) -> Rat, lo: int, n: int, v: Var)
    requires
        0 <= lo <= n <= defs.len(),
        forall|k: int| lo <= k < n ==> (#[trigger] defs[k]).0 != v,
    ensures
        ext_val(defs, y0, n)(v) == ext_val(defs, y0, lo)(v),
    decreases n - lo,
{
    if n > lo {
        lemma_ext_off(defs, y0, lo, n - 1, v);
        assert(defs[n - 1].0 != v);
        lemma_ext_step(defs, y0, n, v);
    }
}

/// Every value of the extension is a well-formed rational.
pub proof fn lemma_ext_wf(defs: Seq<Def>, y0: spec_fn(Var) -> Rat, n: int)
    requires
        val_wf(y0),
        0 <= n <= defs.len(),
        forall|k: int| 0 <= k < n ==> terms_wf((#[trigger] defs[k]).1),
    ensures
        val_wf(ext_val(defs, y0, n)),
    decreases n,
{
    if n > 0 {
        lemma_ext_wf(defs, y0, n - 1);
        let y = ext_val(defs, y0, n - 1);
        assert(terms_wf(defs[n - 1].1));
        lemma_lsum_wf(y, defs[n - 1].1);
        assert forall|v: Var| (#[trigger] ext_val(defs, y0, n)(v)).wf() by {
            lemma_ext_step(defs, y0, n, v);
            assert(y(v).wf());
        }
    }
}

/// A sum over the first `m` terms depends only on the values of their variables.
pub proof fn lemma_rsum_agree(v1: spec_fn(Var) -> Rat, v2: spec_fn(Var) -> Rat, ts: Seq<(Var, Rat)>, m: int)
    requires
        m <= ts.len(),
        forall|i: int| 0 <= i < ts.len() ==> v1((#[trigger] ts[i]).0) == v2(ts[i].0),
    ensures
        rsum(v1, ts, m) == rsum(v2, ts, m),
    decreases m,
{
    if m > 0 {
        lemma_rsum_agree(v1, v2, ts, m - 1);
        assert(v1(ts[m - 1].0) == v2(ts[m - 1].0));
    }
}

/// A sum of `term_int` terms over an integral valuation is an integer.
proof fn lemma_rsum_term_int(val: spec_fn(Var) -> Rat, ts: Seq<(Var, Rat)>, m: int)
    requires
        val_wf(val),
        int_val(val),
        terms_wf(ts),
        m <= ts.len(),
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] term_int(ts[i]),
    ensures
        ris_int(rsum(val, ts, m)),
    decreases m,
{
    if m > 0 {
        lemma_rsum_term_int(val, ts, m - 1);
        lemma_rsum_wf(val, ts, m - 1);
        let t = ts[m - 1];
        assert(term_int(t));
        assert(t.1.wf());
        let x = val(t.0);
        assert(x.wf());
        lemma_tval_wf(val, t);
        if t.0.typ == VarType::Int {
            assert(ris_int(x));
            lemma_int_ops(t.1, x);
        } else {
            assert(t.1.num == 0);
            let d = t.1.den * x.den;
            assert(d > 0) by (nonlinear_arith)
                requires
                    t.1.den > 0,
                    x.den > 0,
                    d == t.1.den * x.den,
            ;
            let p = t.1.num * x.num;
            assert(p == 0) by (nonlinear_arith)
                requires
                    t.1.num == 0,
                    p == t.1.num * x.num,
            ;
            assert(tval(val, t) == Rat { num: 0, den: d });
            assert(0int % d == 0) by (nonlinear_arith)
                requires
                    d > 0,
            ;
            assert(ris_int(tval(val, t)));
        }
        lemma_int_ops(rsum(val, ts, m - 1), tval(val, t));
    } else {
        lemma_rat_int(0, 0);
    }
}

/// An integral `y0` gives an integral extension.
pub proof fn lemma_ext_int(defs: Seq<Def>, y0: spec_fn(Var) -> Rat, n: int)
    requires
        val_wf(y0),
        int_val(y0),
        0 <= n <= defs.len(),
        forall|k: int| 0 <= k < n ==> terms_wf((#[trigger] defs[k]).1),
        forall|k: int| 0 <= k < n ==> #[trigger] def_int(defs[k]),
    ensures
        int_val(ext_val(defs, y0, n)),
    decreases n,
{
    if n > 0 {
        lemma_ext_int(defs, y0, n - 1);
        lemma_ext_wf(defs, y0, n - 1);
        let y = ext_val(defs, y0, n - 1);
        let d = defs[n - 1];
        assert(terms_wf(d.1));
        assert(def_int(d));
        if d.0.typ == VarType::Int {
            lemma_rsum_term_int(y, d.1, d.1.len() as int);
        }
        assert forall|v: Var| v.typ == VarType::Int implies ris_int(#[trigger] ext_val(defs, y0, n)(v)) by {
            lemma_ext_step(defs, y0, n, v);
            if v != d.0 {
                assert(ris_int(y(v)));
            }
        }
    }
}

/// **The valuation.** For well-founded definitions, the extension of `y0` by every definition
/// satisfies them all and agrees with `y0` off their slacks; it is well formed if `y0` is, and,
/// for `defs_int` definitions, integral if `y0` is.
pub proof fn lemma_valuation(defs: Seq<Def>, y0: spec_fn(Var) -> Rat)
    requires
        defs_ord(defs),
        val_wf(y0),
    ensures
        val_wf(def_val(defs, y0)),
        defs_hold(defs, def_val(defs, y0)),
        defs_int(defs) && int_val(y0) ==> int_val(def_val(defs, y0)),
        forall|v: Var| !is_slack(defs, v) ==> #[trigger] def_val(defs, y0)(v) == y0(v),
{
    let n = defs.len() as int;
    let y = def_val(defs, y0);
    lemma_ext_wf(defs, y0, n);
    if defs_int(defs) && int_val(y0) {
        lemma_ext_int(defs, y0, n);
    }
    assert forall|k: int| 0 <= k < n implies req(y((#[trigger] defs[k]).0), lsum(y, defs[k].1)) by {
        let s = defs[k].0;
        let ts = defs[k].1;
        let yk = ext_val(defs, y0, k);
        // The slack keeps the value it got at step `k`: the later slacks are other variables.
        assert forall|j: int| k + 1 <= j < n implies (#[trigger] defs[j]).0 != s by {
            assert(defs[k].0 != defs[j].0);
        }
        lemma_ext_off(defs, y0, k + 1, n, s);
        lemma_ext_step(defs, y0, k + 1, s);
        assert(y(s) == lsum(yk, ts));
        // Its terms keep their values from step `k` on: none is the slack of definition `k` or
        // of a later one.
        assert forall|i: int| 0 <= i < ts.len() implies yk((#[trigger] ts[i]).0) == y(ts[i].0) by {
            assert forall|j: int| k <= j < n implies (#[trigger] defs[j]).0 != ts[i].0 by {
                assert(defs[k].1[i].0 != defs[j].0);
            }
            lemma_ext_off(defs, y0, k, n, ts[i].0);
        }
        lemma_rsum_agree(yk, y, ts, ts.len() as int);
        lemma_req_refl(y(s));
    }
    assert forall|v: Var| !is_slack(defs, v) implies #[trigger] def_val(defs, y0)(v) == y0(v) by {
        assert forall|k: int| 0 <= k < n implies (#[trigger] defs[k]).0 != v by {
            if defs[k].0 == v {
                assert(is_slack(defs, v));
            }
        }
        lemma_ext_off(defs, y0, 0, n, v);
    }
}

/// [`lemma_valuation`] for the definitions of a refutation: any integral valuation, extended by
/// its definitions, is an integral valuation that satisfies them, so the refutation's `refutes`
/// applies to it.
pub proof fn lemma_refutation_val(tracked r: &Refutation, y0: spec_fn(Var) -> Rat)
    requires
        val_wf(y0),
        int_val(y0),
    ensures
        val_wf(def_val(r.defs_s(), y0)),
        int_val(def_val(r.defs_s(), y0)),
        defs_hold(r.defs_s(), def_val(r.defs_s(), y0)),
        forall|v: Var| !is_slack(r.defs_s(), v) ==> #[trigger] def_val(r.defs_s(), y0)(v) == y0(v),
{
    r.lemma_defs();
    lemma_valuation(r.defs_s(), y0);
}

} // verus!
