// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Acyclicity of datatype values: a value is never a proper subterm of itself.
//!
//! Datatype values are finite constructor trees (`Value::Ctor`), so the height [`vheight`] of a
//! field is below the height of the value ([`lemma_field_lower`]). Hence no cycle of values can
//! go strictly down in height at every step and come back to where it started
//! ([`lemma_no_descent_cycle`]). This is the claim of the occurs check: a cycle in the
//! constructor graph, with the equalities that close it, has no model.

use crate::semantics::*;
use vstd::prelude::*;

verus! {

/// The highest height of fields `0..n` of `v` (0 if `v` is not a constructor value or has no
/// fields), where the height of a constructor value is one more than that of its fields.
pub open spec fn hmax(v: Value, n: nat) -> nat
    decreases v, n,
{
    match v {
        Value::Ctor(_, _, fs) => if n == 0 || n > fs.len() {
            0
        } else {
            let w = fs[n - 1];
            let hw: nat = match w {
                Value::Ctor(_, _, gs) => 1 + hmax(w, gs.len()),
                _ => 0,
            };
            let rest = hmax(v, (n - 1) as nat);
            if hw > rest {
                hw
            } else {
                rest
            }
        },
        _ => 0,
    }
}

/// The height of a value: 0 for a non-constructor value, one more than its highest field for a
/// constructor value.
pub open spec fn vheight(v: Value) -> nat {
    match v {
        Value::Ctor(_, _, fs) => 1 + hmax(v, fs.len()),
        _ => 0,
    }
}

/// Each of fields `0..n` is at most `hmax(v, n)` high.
proof fn lemma_hmax(v: Value, n: nat, j: int)
    requires
        v is Ctor,
        n <= v->Ctor_2.len(),
        0 <= j < n,
    ensures
        vheight(v->Ctor_2[j]) <= hmax(v, n),
    decreases n,
{
    if j < n - 1 {
        lemma_hmax(v, (n - 1) as nat, j);
    }
}

/// A field of a constructor value is lower than the value.
pub proof fn lemma_field_lower(v: Value, j: int)
    requires
        v is Ctor,
        0 <= j < v->Ctor_2.len(),
    ensures
        vheight(v->Ctor_2[j]) < vheight(v),
{
    lemma_hmax(v, v->Ctor_2.len(), j);
}

/// Along a descending chain, the height drops by at least one per step.
proof fn lemma_descent(ps: Seq<Value>, cs: Seq<Value>, k: int)
    requires
        ps.len() == cs.len(),
        0 <= k < ps.len(),
        forall|i: int| 0 <= i < ps.len() ==> vheight(#[trigger] cs[i]) < vheight(ps[i]),
        forall|i: int| 0 <= i < ps.len() - 1 ==> #[trigger] cs[i] == ps[i + 1],
    ensures
        vheight(ps[k]) + k <= vheight(ps[0]),
    decreases k,
{
    if k > 0 {
        lemma_descent(ps, cs, k - 1);
        assert(cs[k - 1] == ps[k]);
    }
}

/// **No value cycle.** A cycle `ps[0] > cs[0] = ps[1] > cs[1] = ... > cs[n-1] = ps[0]` that goes
/// strictly down in height at every step is impossible.
pub proof fn lemma_no_descent_cycle(ps: Seq<Value>, cs: Seq<Value>)
    requires
        ps.len() == cs.len(),
        ps.len() > 0,
        forall|i: int| 0 <= i < ps.len() ==> vheight(#[trigger] cs[i]) < vheight(ps[i]),
        forall|i: int| 0 <= i < ps.len() - 1 ==> #[trigger] cs[i] == ps[i + 1],
        cs[ps.len() - 1] == ps[0],
    ensures
        false,
{
    let n = ps.len() as int;
    lemma_descent(ps, cs, n - 1);
    assert(vheight(cs[n - 1]) < vheight(ps[n - 1]));
}

} // verus!
