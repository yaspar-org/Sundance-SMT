// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The dashu trust layer: big integers and rationals.
//!
//! Everything here is **trusted**: Verus takes these specifications on faith. Each item is
//! listed in `VERIFICATION_PLAN.md` ("Trusted assumptions": T-D1 for `UBig`, T-D2 for `IBig`,
//! T-D3 for `RBig`), and every change here must be reviewed there too.
//!
//! Design:
//! * `UBig`, `IBig` and `RBig` (dashu's `Rational`) are **opaque** to Verus. Their meaning is
//!   an uninterpreted view: `ubig_val` (a `nat`), `ibig_val` (an `int`) and `rbig_view` (a
//!   `sundance_spec::rat::Rat`, the pair `numerator / denominator`).
//! * dashu keeps a rational in lowest terms with a positive denominator
//!   (`axiom_rbig_reduced`). The result of an operation is stated up to value equality
//!   (`req`), so the specs do not depend on which representation dashu returns; only
//!   `rbig_is_int` (dashu checks `denominator == 1`) and the accessors read the
//!   representation.
//! * Each operation verified code uses is a `#[inline(always)]` one-line wrapper around the
//!   dashu call, so the wrappers have no run-time cost. A wrapper exists for each ownership
//!   variant Sundance uses (`&a + &b`, `a + b`, `a += &b`, …), so that verified code does the
//!   same clones and moves as the code it replaced.
//! * Operations that panic in dashu (division by zero) `require` that they do not.

use dashu::base::{Abs, Gcd};
use dashu::integer::{IBig, UBig};
use dashu::rational::RBig;
use std::cmp::Ordering;
#[cfg(verus_only)]
use sundance_spec::rat::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Type specifications
// ---------------------------------------------------------------------------

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUBig(UBig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIBig(IBig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRBig(RBig);

// ---------------------------------------------------------------------------
// Views
// ---------------------------------------------------------------------------

/// TRUSTED (T-D1): the value of a dashu natural number.
pub uninterp spec fn ubig_val(n: UBig) -> nat;

/// TRUSTED (T-D2): the value of a dashu integer.
pub uninterp spec fn ibig_val(n: IBig) -> int;

/// TRUSTED (T-D3): a dashu rational, as the pair (numerator, denominator) it stores.
pub uninterp spec fn rbig_view(r: RBig) -> Rat;

/// TRUSTED (T-D3): dashu keeps a rational in lowest terms with a positive denominator
/// (`dashu-ratio`'s `Repr` invariant: every constructor and operation reduces).
pub broadcast axiom fn axiom_rbig_reduced(r: RBig)
    ensures
        rat_reduced(#[trigger] rbig_view(r)),
;

/// Every view of a rational is well formed.
pub broadcast proof fn lemma_rbig_wf(r: RBig)
    ensures
        (#[trigger] rbig_view(r)).wf(),
{
    broadcast use axiom_rbig_reduced;
}

pub broadcast group group_dashu_axioms {
    axiom_rbig_reduced,
    lemma_rbig_wf,
}

/// The ordering `o` is the comparison of the values `a` and `b`.
pub open spec fn rat_ordering(o: Ordering, a: Rat, b: Rat) -> bool {
    match o {
        Ordering::Less => rlt(a, b),
        Ordering::Equal => req(a, b),
        Ordering::Greater => rlt(b, a),
    }
}

pub open spec fn int_ordering(o: Ordering, a: int, b: int) -> bool {
    match o {
        Ordering::Less => a < b,
        Ordering::Equal => a == b,
        Ordering::Greater => b < a,
    }
}

// ---------------------------------------------------------------------------
// Integers (T-D2)
// ---------------------------------------------------------------------------

/// TRUSTED (T-D2): `IBig::ZERO`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_zero() -> (r: IBig)
    ensures
        ibig_val(r) == 0,
{
    IBig::ZERO
}

/// TRUSTED (T-D2): `IBig::ONE`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_one() -> (r: IBig)
    ensures
        ibig_val(r) == 1,
{
    IBig::ONE
}

/// TRUSTED (T-D2): `IBig::from(i64)`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_from_i64(n: i64) -> (r: IBig)
    ensures
        ibig_val(r) == n as int,
{
    IBig::from(n)
}

/// TRUSTED (T-D1, T-D2): `IBig::from(n.clone())`, a natural number as an integer.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_from_ubig(n: &UBig) -> (r: IBig)
    ensures
        ibig_val(r) == ubig_val(*n) as int,
{
    IBig::from(n.clone())
}

/// TRUSTED (T-D2): `IBig::clone`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_clone(a: &IBig) -> (r: IBig)
    ensures
        ibig_val(r) == ibig_val(*a),
{
    a.clone()
}

/// TRUSTED (T-D2): `&a + &b`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_add(a: &IBig, b: &IBig) -> (r: IBig)
    ensures
        ibig_val(r) == ibig_val(*a) + ibig_val(*b),
{
    a + b
}

/// TRUSTED (T-D2): `&a - &b`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_sub(a: &IBig, b: &IBig) -> (r: IBig)
    ensures
        ibig_val(r) == ibig_val(*a) - ibig_val(*b),
{
    a - b
}

/// TRUSTED (T-D2): `&a * &b`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_mul(a: &IBig, b: &IBig) -> (r: IBig)
    ensures
        ibig_val(r) == ibig_val(*a) * ibig_val(*b),
{
    a * b
}

/// TRUSTED (T-D2): `-&a`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_neg(a: &IBig) -> (r: IBig)
    ensures
        ibig_val(r) == -ibig_val(*a),
{
    -a
}

/// TRUSTED (T-D2): `a == b`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_eq(a: &IBig, b: &IBig) -> (r: bool)
    ensures
        r == (ibig_val(*a) == ibig_val(*b)),
{
    a == b
}

/// TRUSTED (T-D2): `a.cmp(b)`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_cmp(a: &IBig, b: &IBig) -> (r: Ordering)
    ensures
        int_ordering(r, ibig_val(*a), ibig_val(*b)),
{
    a.cmp(b)
}

/// TRUSTED (T-D2): `a.abs()`.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_abs(a: &IBig) -> (r: IBig)
    ensures
        ibig_val(r) == (if ibig_val(*a) < 0 {
            -ibig_val(*a)
        } else {
            ibig_val(*a)
        }),
{
    a.abs()
}

/// TRUSTED (T-D2): `IBig::from(a.gcd(b))`. All that is promised is a non-negative common
/// divisor, which is positive unless both arguments are zero (dashu's `gcd` is the gcd of the
/// magnitudes, a `UBig`).
#[verifier::external_body]
#[inline(always)]
pub fn ibig_gcd(a: &IBig, b: &IBig) -> (r: IBig)
    ensures
        ibig_val(r) >= 0,
        ibig_val(*a) != 0 || ibig_val(*b) != 0 ==> ibig_val(r) > 0 && ibig_val(*a) % ibig_val(r) == 0
            && ibig_val(*b) % ibig_val(r) == 0,
{
    IBig::from(a.gcd(b))
}

/// TRUSTED (T-D2): `&a / &b`, for `b` not zero (dashu panics on a zero divisor). dashu rounds
/// towards zero; only the case of a non-negative dividend and a positive divisor, where that
/// is Verus's (Euclidean) `/`, is promised.
#[verifier::external_body]
#[inline(always)]
pub fn ibig_div(a: &IBig, b: &IBig) -> (r: IBig)
    requires
        ibig_val(*b) != 0,
    ensures
        ibig_val(*a) >= 0 && ibig_val(*b) > 0 ==> ibig_val(r) == ibig_val(*a) / ibig_val(*b),
{
    a / b
}

// ---------------------------------------------------------------------------
// Rationals (T-D3)
// ---------------------------------------------------------------------------

/// TRUSTED (T-D3): `RBig::ZERO`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_zero() -> (r: RBig)
    ensures
        req(rbig_view(r), rzero()),
{
    RBig::ZERO
}

/// TRUSTED (T-D3): `RBig::ONE`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_one() -> (r: RBig)
    ensures
        req(rbig_view(r), rone()),
{
    RBig::ONE
}

/// TRUSTED (T-D3): `RBig::from(IBig)`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_from_ibig(n: IBig) -> (r: RBig)
    ensures
        req(rbig_view(r), rat(ibig_val(n))),
{
    RBig::from(n)
}

/// TRUSTED (T-D3): `RBig::from(i32)`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_from_i32(n: i32) -> (r: RBig)
    ensures
        req(rbig_view(r), rat(n as int)),
{
    RBig::from(n)
}

/// TRUSTED (T-D3): `RBig::clone` copies the representation. This is the clone that
/// collection clones (`Vec::clone`, `HashMap::clone`) call on their elements.
pub assume_specification[ <RBig as Clone>::clone ](a: &RBig) -> (r: RBig)
    ensures
        rbig_view(r) == rbig_view(*a),
;

/// TRUSTED (T-D3): `RBig::clone` copies the representation.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_clone(a: &RBig) -> (r: RBig)
    ensures
        rbig_view(r) == rbig_view(*a),
{
    a.clone()
}

/// TRUSTED (T-D3): `&a + &b`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_add(a: &RBig, b: &RBig) -> (r: RBig)
    ensures
        req(rbig_view(r), radd(rbig_view(*a), rbig_view(*b))),
{
    a + b
}

/// TRUSTED (T-D3): `a + b`, by value.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_add_owned(a: RBig, b: RBig) -> (r: RBig)
    ensures
        req(rbig_view(r), radd(rbig_view(a), rbig_view(b))),
{
    a + b
}

/// TRUSTED (T-D3): `&a - &b`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_sub(a: &RBig, b: &RBig) -> (r: RBig)
    ensures
        req(rbig_view(r), rsub(rbig_view(*a), rbig_view(*b))),
{
    a - b
}

/// TRUSTED (T-D3): `a - b`, by value.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_sub_owned(a: RBig, b: RBig) -> (r: RBig)
    ensures
        req(rbig_view(r), rsub(rbig_view(a), rbig_view(b))),
{
    a - b
}

/// TRUSTED (T-D3): `&a * &b`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_mul(a: &RBig, b: &RBig) -> (r: RBig)
    ensures
        req(rbig_view(r), rmul(rbig_view(*a), rbig_view(*b))),
{
    a * b
}

/// TRUSTED (T-D3): `a * &b`, with `a` by value.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_mul_owned(a: RBig, b: &RBig) -> (r: RBig)
    ensures
        req(rbig_view(r), rmul(rbig_view(a), rbig_view(*b))),
{
    a * b
}

/// TRUSTED (T-D3): `-&a`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_neg(a: &RBig) -> (r: RBig)
    ensures
        req(rbig_view(r), rneg(rbig_view(*a))),
{
    -a
}

/// TRUSTED (T-D3): `&a / &b`, for `b` not zero (dashu panics on a zero divisor).
#[verifier::external_body]
#[inline(always)]
pub fn rbig_div(a: &RBig, b: &RBig) -> (r: RBig)
    requires
        rbig_view(*b).num != 0,
    ensures
        req(rbig_view(r), rdiv(rbig_view(*a), rbig_view(*b))),
{
    a / b
}

/// TRUSTED (T-D3): `a *= &b`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_mul_assign(a: &mut RBig, b: &RBig)
    ensures
        req(rbig_view(*final(a)), rmul(rbig_view(*old(a)), rbig_view(*b))),
{
    *a *= b;
}

/// TRUSTED (T-D3): `a /= &b`, for `b` not zero (dashu panics on a zero divisor).
#[verifier::external_body]
#[inline(always)]
pub fn rbig_div_assign(a: &mut RBig, b: &RBig)
    requires
        rbig_view(*b).num != 0,
    ensures
        req(rbig_view(*final(a)), rdiv(rbig_view(*old(a)), rbig_view(*b))),
{
    *a /= b;
}

/// TRUSTED (T-D3): `a += &b`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_add_assign(a: &mut RBig, b: &RBig)
    ensures
        req(rbig_view(*final(a)), radd(rbig_view(*old(a)), rbig_view(*b))),
{
    *a += b;
}

/// TRUSTED (T-D3): `a += b`, with `b` by value.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_add_assign_owned(a: &mut RBig, b: RBig)
    ensures
        req(rbig_view(*final(a)), radd(rbig_view(*old(a)), rbig_view(b))),
{
    *a += b;
}

/// TRUSTED (T-D3): `a -= &b`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_sub_assign(a: &mut RBig, b: &RBig)
    ensures
        req(rbig_view(*final(a)), rsub(rbig_view(*old(a)), rbig_view(*b))),
{
    *a -= b;
}

/// TRUSTED (T-D3): `a -= b`, with `b` by value.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_sub_assign_owned(a: &mut RBig, b: RBig)
    ensures
        req(rbig_view(*final(a)), rsub(rbig_view(*old(a)), rbig_view(b))),
{
    *a -= b;
}

/// TRUSTED (T-D3): `a == b` compares values.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_eq(a: &RBig, b: &RBig) -> (r: bool)
    ensures
        r == req(rbig_view(*a), rbig_view(*b)),
{
    a == b
}

/// TRUSTED (T-D3): `a.cmp(b)` compares values.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_cmp(a: &RBig, b: &RBig) -> (r: Ordering)
    ensures
        rat_ordering(r, rbig_view(*a), rbig_view(*b)),
{
    a.cmp(b)
}

/// TRUSTED (T-D3): `a.is_zero()`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_is_zero(a: &RBig) -> (r: bool)
    ensures
        r == (rbig_view(*a).num == 0),
{
    a.is_zero()
}

/// TRUSTED (T-D3): `a.is_int()`, which checks that the denominator is 1 (so, by
/// `axiom_rbig_reduced`, that the value is an integer: `lemma_reduced_int`).
#[verifier::external_body]
#[inline(always)]
pub fn rbig_is_int(a: &RBig) -> (r: bool)
    ensures
        r == (rbig_view(*a).den == 1),
{
    a.is_int()
}

/// TRUSTED (T-D3): `a.floor()`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_floor(a: &RBig) -> (r: IBig)
    ensures
        ibig_val(r) == rfloor(rbig_view(*a)),
{
    a.floor()
}

/// TRUSTED (T-D3): `a.ceil()`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_ceil(a: &RBig) -> (r: IBig)
    ensures
        ibig_val(r) == rceil(rbig_view(*a)),
{
    a.ceil()
}

/// TRUSTED (T-D3): `a.numerator()`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_numerator(a: &RBig) -> (r: &IBig)
    ensures
        ibig_val(*r) == rbig_view(*a).num,
{
    a.numerator()
}

/// TRUSTED (T-D3, T-D1): `a.denominator()`.
#[verifier::external_body]
#[inline(always)]
pub fn rbig_denominator(a: &RBig) -> (r: &UBig)
    ensures
        ubig_val(*r) == rbig_view(*a).den,
{
    a.denominator()
}

} // verus!
