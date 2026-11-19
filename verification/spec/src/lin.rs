// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The meaning of the arithmetic solver's linear expressions and constraints.
//!
//! The arithmetic solver works over *variables* (natural numbers), not terms. A variable
//! stands for an `Int` term, so an interpretation gives every variable a value: a
//! *valuation* `val`. An expression is `c + Σ kᵢ·xᵢ + Σ kⱼ·(div aⱼ bⱼ) + Σ kₗ·(mod aₗ bₗ)`;
//! `div` and `mod` are those of the interpretation (`smt_div` / `smt_mod`), so by a zero
//! divisor they are whatever the interpretation chooses.
//!
//! What the solver needs from these definitions: its constraints hold in every interpretation
//! in which their literals are true (the translation layer proves this), so a set of
//! literals whose constraints have no common integer solution can be refuted
//! (`div`/`mod` by a non-zero constant are pinned down by `lemma_quotient_row`).

#[cfg(verus_only)]
use crate::sanity::lemma_euclid;
use crate::semantics::*;
use vstd::prelude::*;

verus! {

/// `constant + Σ terms + Σ divs + Σ mods`: `terms` are `(variable, coefficient)`,
/// `divs` / `mods` are `(numerator variable, divisor variable, coefficient)`.
pub struct Lin {
    pub terms: Seq<(nat, int)>,
    pub constant: int,
    pub divs: Seq<(nat, nat, int)>,
    pub mods: Seq<(nat, nat, int)>,
}

/// `lhs <= rhs`, `lhs < rhs`, `lhs = rhs`.
pub enum Con {
    Le(Lin, Lin),
    Lt(Lin, Lin),
    Eq(Lin, Lin),
}

/// `Σ kᵢ·val(xᵢ)` over the first `n` terms.
pub open spec fn tsum(ts: Seq<(nat, int)>, val: spec_fn(nat) -> int, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        tsum(ts, val, n - 1) + ts[n - 1].1 * val(ts[n - 1].0)
    }
}

/// `div` (`is_mod == false`) or `mod` of two values, as the interpretation `I` has it.
pub open spec fn divmod(I: Interp, is_mod: bool, a: int, b: int) -> int {
    if is_mod {
        smt_mod(I, a, b)
    } else {
        smt_div(I, a, b)
    }
}

/// `Σ kⱼ·(div val(aⱼ) val(bⱼ))` (or `mod`) over the first `n` entries.
pub open spec fn dsum(I: Interp, ds: Seq<(nat, nat, int)>, val: spec_fn(nat) -> int, is_mod: bool, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        dsum(I, ds, val, is_mod, n - 1) + ds[n - 1].2 * divmod(I, is_mod, val(ds[n - 1].0), val(ds[n - 1].1))
    }
}

/// The value of `e` under the valuation `val`.
pub open spec fn lin_val(I: Interp, e: Lin, val: spec_fn(nat) -> int) -> int {
    e.constant + tsum(e.terms, val, e.terms.len() as int) + dsum(I, e.divs, val, false, e.divs.len() as int)
        + dsum(I, e.mods, val, true, e.mods.len() as int)
}

/// The constraint `c` holds under `val`.
pub open spec fn con_holds(I: Interp, c: Con, val: spec_fn(nat) -> int) -> bool {
    match c {
        Con::Le(l, r) => lin_val(I, l, val) <= lin_val(I, r, val),
        Con::Lt(l, r) => lin_val(I, l, val) < lin_val(I, r, val),
        Con::Eq(l, r) => lin_val(I, l, val) == lin_val(I, r, val),
    }
}

/// Every variable of `e` is below `n`.
pub open spec fn lin_below(e: Lin, n: nat) -> bool {
    &&& forall|i: int| 0 <= i < e.terms.len() ==> #[trigger] e.terms[i].0 < n
    &&& forall|i: int| 0 <= i < e.divs.len() ==> #[trigger] e.divs[i].0 < n && e.divs[i].1 < n
    &&& forall|i: int| 0 <= i < e.mods.len() ==> #[trigger] e.mods[i].0 < n && e.mods[i].1 < n
}

pub open spec fn con_below(c: Con, n: nat) -> bool {
    match c {
        Con::Le(l, r) => lin_below(l, n) && lin_below(r, n),
        Con::Lt(l, r) => lin_below(l, n) && lin_below(r, n),
        Con::Eq(l, r) => lin_below(l, n) && lin_below(r, n),
    }
}

/// The variable `x`, as an expression.
pub open spec fn lin_var(x: nat) -> Lin {
    Lin { terms: seq![(x, 1int)], constant: 0, divs: seq![], mods: seq![] }
}

/// `lin_below` gets weaker as the bound grows.
pub proof fn lemma_lin_below_mono(e: Lin, n: nat, m: nat)
    requires
        lin_below(e, n),
        n <= m,
    ensures
        lin_below(e, m),
{
}

pub proof fn lemma_con_below_mono(c: Con, n: nat, m: nat)
    requires
        con_below(c, n),
        n <= m,
    ensures
        con_below(c, m),
{
}

proof fn lemma_tsum_agree(ts: Seq<(nat, int)>, v1: spec_fn(nat) -> int, v2: spec_fn(nat) -> int, b: nat, n: int)
    requires
        0 <= n <= ts.len(),
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] ts[i].0 < b,
        forall|x: nat| x < b ==> #[trigger] v1(x) == v2(x),
    ensures
        tsum(ts, v1, n) == tsum(ts, v2, n),
    decreases n,
{
    if n > 0 {
        lemma_tsum_agree(ts, v1, v2, b, n - 1);
        assert(ts[n - 1].0 < b);
    }
}

proof fn lemma_dsum_agree(
    I: Interp,
    ds: Seq<(nat, nat, int)>,
    v1: spec_fn(nat) -> int,
    v2: spec_fn(nat) -> int,
    is_mod: bool,
    b: nat,
    n: int,
)
    requires
        0 <= n <= ds.len(),
        forall|i: int| 0 <= i < ds.len() ==> #[trigger] ds[i].0 < b && ds[i].1 < b,
        forall|x: nat| x < b ==> #[trigger] v1(x) == v2(x),
    ensures
        dsum(I, ds, v1, is_mod, n) == dsum(I, ds, v2, is_mod, n),
    decreases n,
{
    if n > 0 {
        lemma_dsum_agree(I, ds, v1, v2, is_mod, b, n - 1);
        assert(ds[n - 1].0 < b && ds[n - 1].1 < b);
        assert(v1(ds[n - 1].0) == v2(ds[n - 1].0));
        assert(v1(ds[n - 1].1) == v2(ds[n - 1].1));
    }
}

proof fn lemma_tsum_prefix(ts: Seq<(nat, int)>, us: Seq<(nat, int)>, val: spec_fn(nat) -> int, n: int)
    requires
        0 <= n <= ts.len(),
        n <= us.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] ts[j] == us[j],
    ensures
        tsum(ts, val, n) == tsum(us, val, n),
    decreases n,
{
    if n > 0 {
        lemma_tsum_prefix(ts, us, val, n - 1);
    }
}

proof fn lemma_dsum_prefix(
    I: Interp,
    ds: Seq<(nat, nat, int)>,
    es: Seq<(nat, nat, int)>,
    val: spec_fn(nat) -> int,
    is_mod: bool,
    n: int,
)
    requires
        0 <= n <= ds.len(),
        n <= es.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] ds[j] == es[j],
    ensures
        dsum(I, ds, val, is_mod, n) == dsum(I, es, val, is_mod, n),
    decreases n,
{
    if n > 0 {
        lemma_dsum_prefix(I, ds, es, val, is_mod, n - 1);
    }
}

/// Appending a term adds its value.
pub proof fn lemma_tsum_push(ts: Seq<(nat, int)>, x: (nat, int), val: spec_fn(nat) -> int)
    ensures
        tsum(ts.push(x), val, ts.len() + 1 as int) == tsum(ts, val, ts.len() as int) + x.1 * val(x.0),
{
    lemma_tsum_prefix(ts, ts.push(x), val, ts.len() as int);
}

/// Appending a `div` / `mod` entry adds its value.
pub proof fn lemma_dsum_push(I: Interp, ds: Seq<(nat, nat, int)>, x: (nat, nat, int), val: spec_fn(nat) -> int, is_mod: bool)
    ensures
        dsum(I, ds.push(x), val, is_mod, ds.len() + 1 as int) == dsum(I, ds, val, is_mod, ds.len() as int) + x.2
            * divmod(I, is_mod, val(x.0), val(x.1)),
{
    lemma_dsum_prefix(I, ds, ds.push(x), val, is_mod, ds.len() as int);
}

/// The value of an expression depends only on the values of its variables.
pub proof fn lemma_lin_val_agree(I: Interp, e: Lin, v1: spec_fn(nat) -> int, v2: spec_fn(nat) -> int, b: nat)
    requires
        lin_below(e, b),
        forall|x: nat| x < b ==> #[trigger] v1(x) == v2(x),
    ensures
        lin_val(I, e, v1) == lin_val(I, e, v2),
{
    lemma_tsum_agree(e.terms, v1, v2, b, e.terms.len() as int);
    lemma_dsum_agree(I, e.divs, v1, v2, false, b, e.divs.len() as int);
    lemma_dsum_agree(I, e.mods, v1, v2, true, b, e.mods.len() as int);
}

/// Whether a constraint holds depends only on the values of its variables.
pub proof fn lemma_con_holds_agree(I: Interp, c: Con, v1: spec_fn(nat) -> int, v2: spec_fn(nat) -> int, b: nat)
    requires
        con_below(c, b),
        forall|x: nat| x < b ==> #[trigger] v1(x) == v2(x),
    ensures
        con_holds(I, c, v1) == con_holds(I, c, v2),
{
    match c {
        Con::Le(l, r) => {
            lemma_lin_val_agree(I, l, v1, v2, b);
            lemma_lin_val_agree(I, r, v1, v2, b);
        },
        Con::Lt(l, r) => {
            lemma_lin_val_agree(I, l, v1, v2, b);
            lemma_lin_val_agree(I, r, v1, v2, b);
        },
        Con::Eq(l, r) => {
            lemma_lin_val_agree(I, l, v1, v2, b);
            lemma_lin_val_agree(I, r, v1, v2, b);
        },
    }
}

/// The value of a single variable.
pub proof fn lemma_lin_var(I: Interp, x: nat, val: spec_fn(nat) -> int)
    ensures
        lin_val(I, lin_var(x), val) == val(x),
        lin_below(lin_var(x), x + 1),
{
    let e = lin_var(x);
    assert(tsum(e.terms, val, 0) == 0);
    assert(tsum(e.terms, val, 1) == val(x));
}

/// **`div`/`mod` by a non-zero constant.** For `q = (div a n)`: `0 <= a − n·q <= |n| − 1`, and
/// `(mod a n) = a − n·q`. This is the definitional row the arithmetic solver adds for a quotient
/// (`lira.rs`, `LiraIncrementalState::quotient`), so it holds in every interpretation.
pub proof fn lemma_quotient_row(I: Interp, a: int, n: int)
    requires
        n != 0,
    ensures
        0 <= a - n * smt_div(I, a, n) <= (if n > 0 { n } else { -n }) - 1,
        smt_mod(I, a, n) == a - n * smt_div(I, a, n),
{
    lemma_euclid(a, n);
}

} // verus!
