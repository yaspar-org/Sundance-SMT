// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified operations of the simplex's numbers, [`QDelta`] (`rat + inf·δ`).
//!
//! `QDelta` is defined in `arithmetic/lia/qdelta.rs`; its type specification here is
//! transparent (checked by Verus, no trust), and its view is the `Q_δ` element of the spec
//! crate (`sundance_spec::qdelta::QD`) whose parts are the views of the two dashu rationals
//! (T-D3). Every `QDelta` is a valid value, so there is no invariant to keep and the fields need
//! no encapsulation.
//!
//! Each operation is stated up to value equality (`qeq`): dashu reduces its results, so the
//! representation of a result is not determined by the spec operation. The trait impls in
//! `arithmetic/lia/qdelta.rs` (`Add`, `Sub`, `AddAssign`, `SubAssign`, `Mul<&Rational>`,
//! `PartialEq`, `Ord`, `Zero::is_zero`, the `From`s) are one-line calls to the methods here,
//! so the code that runs is the verified code. Verified callers call the methods directly.

use crate::arithmetic::lia::qdelta::QDelta;
use crate::verified::dashu_spec::*;
use dashu::integer::IBig;
use dashu::rational::RBig;
use std::cmp::Ordering;
use sundance_spec::qdelta::QD;
#[cfg(verus_only)]
use sundance_spec::qdelta::*;
#[cfg(verus_only)]
use sundance_spec::rat::*;
use vstd::prelude::*;

verus! {

broadcast use group_dashu_axioms;

/// `QDelta` (`arithmetic/lia/qdelta.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExQDelta(QDelta);

impl View for QDelta {
    type V = QD;

    open spec fn view(&self) -> QD {
        QD { rat: rbig_view(self.rat), inf: rbig_view(self.inf) }
    }
}

/// The ordering `o` is the comparison of the `Q_δ` values `x` and `y`.
pub open spec fn qd_ordering(o: Ordering, x: QD, y: QD) -> bool {
    match o {
        Ordering::Less => qlt(x, y),
        Ordering::Equal => qeq(x, y),
        Ordering::Greater => qlt(y, x),
    }
}

/// Every view is well formed.
pub proof fn lemma_qdelta_wf(x: QDelta)
    ensures
        x@.wf(),
{
}

impl QDelta {
    /// `rat + inf·δ`.
    #[inline(always)]
    pub fn from_parts(rat: RBig, inf: RBig) -> (r: QDelta)
        ensures
            r@ == (QD { rat: rbig_view(rat), inf: rbig_view(inf) }),
    {
        QDelta { rat, inf }
    }

    /// The rational `r` (`From<Rational>`).
    #[inline(always)]
    pub fn of_rat(r: RBig) -> (x: QDelta)
        ensures
            qeq(x@, qof(rbig_view(r))),
    {
        QDelta { rat: r, inf: rbig_zero() }
    }

    /// The integer `n` (`From<Integer>`).
    #[inline(always)]
    pub fn of_ibig(n: IBig) -> (x: QDelta)
        ensures
            qeq(x@, qof(rat(ibig_val(n)))),
    {
        QDelta { rat: rbig_from_ibig(n), inf: rbig_zero() }
    }

    /// The integer `n` (`From<i32>`).
    #[inline(always)]
    pub fn of_i32(n: i32) -> (x: QDelta)
        ensures
            qeq(x@, qof(rat(n as int))),
    {
        QDelta { rat: rbig_from_i32(n), inf: rbig_zero() }
    }

    /// `0`.
    #[inline(always)]
    pub fn zero_value() -> (x: QDelta)
        ensures
            qeq(x@, qzero()),
    {
        QDelta { rat: rbig_zero(), inf: rbig_zero() }
    }

    /// `δ`.
    #[inline(always)]
    pub fn delta_value() -> (x: QDelta)
        ensures
            qeq(x@, qdelta()),
    {
        QDelta { rat: rbig_zero(), inf: rbig_one() }
    }

    /// The rational part of `self`.
    #[inline(always)]
    pub fn rat(&self) -> (r: &RBig)
        ensures
            rbig_view(*r) == self@.rat,
    {
        &self.rat
    }

    /// The infinitesimal part of `self`.
    #[inline(always)]
    pub fn inf(&self) -> (r: &RBig)
        ensures
            rbig_view(*r) == self@.inf,
    {
        &self.inf
    }

    /// A copy of `self` (`Clone`).
    #[inline(always)]
    pub fn duplicate(&self) -> (r: QDelta)
        ensures
            r@ == self@,
    {
        QDelta { rat: rbig_clone(&self.rat), inf: rbig_clone(&self.inf) }
    }

    /// `&self + &rhs`.
    #[inline(always)]
    pub fn sum(&self, rhs: &QDelta) -> (r: QDelta)
        ensures
            qeq(r@, qadd(self@, rhs@)),
    {
        QDelta { rat: rbig_add(&self.rat, &rhs.rat), inf: rbig_add(&self.inf, &rhs.inf) }
    }

    /// `self + rhs`, by value.
    #[inline(always)]
    pub fn sum_owned(self, rhs: QDelta) -> (r: QDelta)
        ensures
            qeq(r@, qadd(self@, rhs@)),
    {
        QDelta { rat: rbig_add_owned(self.rat, rhs.rat), inf: rbig_add_owned(self.inf, rhs.inf) }
    }

    /// `&self - &rhs`.
    #[inline(always)]
    pub fn difference(&self, rhs: &QDelta) -> (r: QDelta)
        ensures
            qeq(r@, qsub(self@, rhs@)),
    {
        QDelta { rat: rbig_sub(&self.rat, &rhs.rat), inf: rbig_sub(&self.inf, &rhs.inf) }
    }

    /// `self - rhs`, by value.
    #[inline(always)]
    pub fn difference_owned(self, rhs: QDelta) -> (r: QDelta)
        ensures
            qeq(r@, qsub(self@, rhs@)),
    {
        QDelta { rat: rbig_sub_owned(self.rat, rhs.rat), inf: rbig_sub_owned(self.inf, rhs.inf) }
    }

    /// `self += &rhs`.
    #[inline(always)]
    pub fn add_in_place(&mut self, rhs: &QDelta)
        ensures
            qeq(final(self)@, qadd(old(self)@, rhs@)),
    {
        rbig_add_assign(&mut self.rat, &rhs.rat);
        rbig_add_assign(&mut self.inf, &rhs.inf);
    }

    /// `self += rhs`, by value.
    #[inline(always)]
    pub fn add_in_place_owned(&mut self, rhs: QDelta)
        ensures
            qeq(final(self)@, qadd(old(self)@, rhs@)),
    {
        rbig_add_assign_owned(&mut self.rat, rhs.rat);
        rbig_add_assign_owned(&mut self.inf, rhs.inf);
    }

    /// `self -= &rhs`.
    #[inline(always)]
    pub fn sub_in_place(&mut self, rhs: &QDelta)
        ensures
            qeq(final(self)@, qsub(old(self)@, rhs@)),
    {
        rbig_sub_assign(&mut self.rat, &rhs.rat);
        rbig_sub_assign(&mut self.inf, &rhs.inf);
    }

    /// `self -= rhs`, by value.
    #[inline(always)]
    pub fn sub_in_place_owned(&mut self, rhs: QDelta)
        ensures
            qeq(final(self)@, qsub(old(self)@, rhs@)),
    {
        rbig_sub_assign_owned(&mut self.rat, rhs.rat);
        rbig_sub_assign_owned(&mut self.inf, rhs.inf);
    }

    /// `&self * k` for a rational `k`.
    #[inline(always)]
    pub fn scaled(&self, k: &RBig) -> (r: QDelta)
        ensures
            qeq(r@, qscale(self@, rbig_view(*k))),
    {
        QDelta { rat: rbig_mul(&self.rat, k), inf: rbig_mul(&self.inf, k) }
    }

    /// `self * k`, with `self` by value.
    #[inline(always)]
    pub fn scaled_owned(self, k: &RBig) -> (r: QDelta)
        ensures
            qeq(r@, qscale(self@, rbig_view(*k))),
    {
        QDelta { rat: rbig_mul_owned(self.rat, k), inf: rbig_mul_owned(self.inf, k) }
    }

    /// `self == other` (`PartialEq`): equality of values.
    #[inline(always)]
    pub fn same_value(&self, other: &QDelta) -> (r: bool)
        ensures
            r == qeq(self@, other@),
    {
        rbig_eq(&self.rat, &other.rat) && rbig_eq(&self.inf, &other.inf)
    }

    /// The lexicographic comparison (`Ord::cmp`).
    #[inline(always)]
    pub fn compare(&self, other: &QDelta) -> (r: Ordering)
        ensures
            qd_ordering(r, self@, other@),
    {
        proof {
            lemma_rle_total(self@.rat, other@.rat);
            lemma_rle_total(self@.inf, other@.inf);
        }
        match rbig_cmp(&self.rat, &other.rat) {
            Ordering::Equal => rbig_cmp(&self.inf, &other.inf),
            o => o,
        }
    }

    /// `self` is zero (`Zero::is_zero`).
    #[inline(always)]
    pub fn is_zero_value(&self) -> (r: bool)
        ensures
            r == qeq(self@, qzero()),
    {
        rbig_is_zero(&self.rat) && rbig_is_zero(&self.inf)
    }

    /// Instantiate at a concrete value of delta.
    #[inline]
    pub fn instantiate(&self, delta: &RBig) -> (r: RBig)
        ensures
            req(rbig_view(r), qinst(self@, rbig_view(*delta))),
    {
        if rbig_is_zero(&self.inf) {
            proof {
                assert(self@.inf.num == 0);
                assert(self@.inf.num * 1 == 0 * self@.inf.den);
                lemma_qinst_rat(self@, rbig_view(*delta));
                lemma_req_symm(qinst(self@, rbig_view(*delta)), self@.rat);
            }
            rbig_clone(&self.rat)
        } else {
            let m = rbig_mul_owned(rbig_clone(&self.inf), delta);
            let ghost mv = rbig_view(m);
            let r = rbig_add_owned(rbig_clone(&self.rat), m);
            proof {
                let (a, b, d) = (self@.rat, self@.inf, rbig_view(*delta));
                lemma_rat_ops_wf(b, d);
                lemma_req_refl(a);
                lemma_radd_cong(a, a, mv, rmul(b, d));
                lemma_rat_ops_wf(a, mv);
                lemma_rat_ops_wf(a, rmul(b, d));
                lemma_req_trans(rbig_view(r), radd(a, mv), radd(a, rmul(b, d)));
            }
            r
        }
    }

    /// `self` is an integer: an integer rational part and no infinitesimal part.
    #[inline(always)]
    pub fn is_int(&self) -> (r: bool)
        ensures
            r == qis_int(self@),
    {
        proof {
            lemma_reduced_int(self@.rat);
        }
        rbig_is_int(&self.rat) && rbig_is_zero(&self.inf)
    }

    /// The integer floor of `self`: the largest integer `<= self` (`lemma_qfloor`).
    ///
    /// floor(a + b δ) = { floor(a) if a not in Z, a if a in Z and b >= 0, a-1 if a in Z and b < 0 }
    ///
    /// Examples:
    ///
    /// ```rust
    /// use dashu::{rbig, ibig};
    /// use sundance_smt::arithmetic::lia::qdelta::*;
    ///
    /// let x = QDelta::new(1,1);
    /// let y = QDelta::new(1,-1);
    /// let z = QDelta::new(rbig!(1/3),1);
    /// let w = QDelta::new(rbig!(10/3),-1);
    ///
    /// assert_eq!(x.floor(), ibig!(1));  // 1 == self.rat
    /// assert_eq!(y.floor(), ibig!(0));  // 0 == self.rat - 1
    /// assert_eq!(z.floor(), ibig!(0));  // 0 == floor(1/3)
    /// assert_eq!(w.floor(), ibig!(3));  // 3 == floor(10/3)
    /// ```
    pub fn floor(&self) -> (r: IBig)
        ensures
            ibig_val(r) == qfloor(self@),
    {
        proof {
            lemma_reduced_int(self@.rat);
        }
        if rbig_is_int(&self.rat) {
            let z = rbig_zero();
            proof {
                lemma_req_refl(self@.inf);
                lemma_rle_cong(self@.inf, self@.inf, rbig_view(z), rzero());
                lemma_rle_cong(rbig_view(z), rzero(), self@.inf, self@.inf);
                lemma_rle_total(self@.inf, rzero());
                lemma_rle_total(self@.inf, rbig_view(z));
            }
            match rbig_cmp(&self.inf, &z) {
                Ordering::Less => ibig_sub(rbig_numerator(&self.rat), &ibig_one()),
                _ => ibig_clone(rbig_numerator(&self.rat)),
            }
        } else {
            rbig_floor(&self.rat)
        }
    }
}

} // verus!
