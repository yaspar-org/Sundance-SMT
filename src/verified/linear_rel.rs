// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified rewriting of the simplex front end's linear relations, [`Rel`]
//! (`Σ aᵢ·xᵢ ⋈ c`, in `arithmetic/lia/linear_system.rs`).
//!
//! The meaning of a relation is `sundance_spec::rel::rel_holds` under a valuation of the
//! solver's [`Var`]s (`rel_view`). What is verified here is that the rewrites the solver makes
//! before turning a relation into bounds keep its solutions:
//! * [`Rel::normalize`] (combine repeated variables, make the leading coefficient positive,
//!   clear denominators and divide by the gcd) keeps the **rational** solutions
//!   (`same_sols`);
//! * [`Rel::tighten_integral`] keeps the **integer** solutions (`int_same_sols`: valuations
//!   that give every `Int` variable an integer value), and when it returns `true` the relation
//!   has none (`int_unsat`); this is the "gcd does not divide the constant" test for
//!   equalities;
//! * `Rel::to_qdelta_bounds` gives the `Q_δ` bounds on the value of the terms that hold
//!   exactly when the relation does, for a rational value (`in_qbounds`).
//!
//! [`combine_terms_helper`] returns the terms sorted by variable, without repeats or zero
//! coefficients, like the `HashMap` code it replaces; it keeps them in a vector sorted by the
//! derived order of `Var` (`var_lt`), so the result is the same.
//!
//! The constants of dashu that these use are trusted (T-D2, T-D3); nothing else is.

use crate::arithmetic::lia::bounds::Bounds;
use crate::arithmetic::lia::linear_system::{Constraint, Mon, Rel};
use crate::arithmetic::lia::qdelta::QDelta;
use crate::arithmetic::lia::variables::{Var, VarType};
use crate::verified::dashu_spec::*;
#[cfg(verus_only)]
use crate::verified::qdelta::lemma_qdelta_wf;
use dashu::integer::IBig;
use dashu::rational::RBig;
use std::cmp::Ordering;
#[cfg(verus_only)]
use sundance_spec::qdelta::*;
#[cfg(verus_only)]
use sundance_spec::rat::*;
#[cfg(verus_only)]
use sundance_spec::rel::*;
use vstd::prelude::*;

verus! {

broadcast use group_dashu_axioms;

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

/// `VarType` (`lia/variables.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExVarType(VarType);

/// `Var` (`lia/variables.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExVar(Var);

/// `Constraint` (`lia/linear_system.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExConstraint(Constraint);

/// `Mon` (`lia/linear_system.rs`): transparent. Any coefficient and variable is a valid
/// monomial.
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(T)]
pub struct ExMon<T>(Mon<T>);

/// `Rel` (`lia/linear_system.rs`): transparent. Any kind, terms and constant make a valid
/// relation.
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(T)]
pub struct ExRel<T>(Rel<T>);

/// `Bounds` (`lia/bounds.rs`): transparent.
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(T)]
pub struct ExBounds<T>(Bounds<T>);

// ---------------------------------------------------------------------------
// Views
// ---------------------------------------------------------------------------

pub open spec fn kind_view(c: Constraint) -> RKind {
    match c {
        Constraint::Eq => RKind::Eq,
        Constraint::Le => RKind::Le,
        Constraint::Lt => RKind::Lt,
        Constraint::Ge => RKind::Ge,
        Constraint::Gt => RKind::Gt,
    }
}

pub open spec fn mon_view(m: Mon<RBig>) -> (Var, Rat) {
    (m.var, rbig_view(m.coeff))
}

pub open spec fn mons_view(ms: Seq<Mon<RBig>>) -> Seq<(Var, Rat)> {
    Seq::new(ms.len(), |i: int| mon_view(ms[i]))
}

pub open spec fn rel_view(r: Rel<RBig>) -> RelV<Var> {
    RelV { kind: kind_view(r.constraint_type), terms: mons_view(r.terms@), constant: rbig_view(r.constant) }
}

/// Every `Int` variable has an integer value.
pub open spec fn int_val(val: spec_fn(Var) -> Rat) -> bool {
    forall|v: Var| v.typ == VarType::Int ==> ris_int(#[trigger] val(v))
}

/// `a` and `b` have the same rational solutions.
pub open spec fn same_sols(a: RelV<Var>, b: RelV<Var>) -> bool {
    forall|val: spec_fn(Var) -> Rat|
        #![trigger rel_holds(val, a)]
        #![trigger rel_holds(val, b)]
        val_wf(val) ==> rel_holds(val, a) == rel_holds(val, b)
}

/// `a` and `b` have the same integer solutions.
pub open spec fn int_same_sols(a: RelV<Var>, b: RelV<Var>) -> bool {
    forall|val: spec_fn(Var) -> Rat|
        #![trigger rel_holds(val, a)]
        #![trigger rel_holds(val, b)]
        val_wf(val) && int_val(val) ==> rel_holds(val, a) == rel_holds(val, b)
}

/// `a` has no integer solution.
pub open spec fn int_unsat(a: RelV<Var>) -> bool {
    forall|val: spec_fn(Var) -> Rat| #[trigger] rel_holds(val, a) ==> !(val_wf(val) && int_val(val))
}

/// The derived order of `Var`: by `id`, then by `typ` (`Real` before `Int`).
pub open spec fn typ_rank(t: VarType) -> int {
    match t {
        VarType::Real => 0,
        VarType::Int => 1,
    }
}

pub open spec fn var_lt(a: Var, b: Var) -> bool {
    a.id < b.id || (a.id == b.id && typ_rank(a.typ) < typ_rank(b.typ))
}

/// Strictly sorted by variable.
pub open spec fn mons_sorted(ms: Seq<Mon<RBig>>) -> bool {
    forall|i: int, j: int| #![trigger ms[i], ms[j]] 0 <= i < j < ms.len() ==> var_lt(ms[i].var, ms[j].var)
}

/// No zero coefficient.
pub open spec fn mons_nonzero(ms: Seq<Mon<RBig>>) -> bool {
    forall|i: int| 0 <= i < ms.len() ==> rbig_view((#[trigger] ms[i]).coeff).num != 0
}

/// `a` and `b` have the same variables, in the same order.
pub open spec fn same_vars(a: Seq<Mon<RBig>>, b: Seq<Mon<RBig>>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).var == b[i].var
}

/// The `Q_δ` value `x` is within the bounds `b`.
pub open spec fn in_qbounds(b: Bounds<QDelta>, x: QD) -> bool {
    &&& b.lower is Some ==> qle(b.lower->Some_0@, x)
    &&& b.upper is Some ==> qle(x, b.upper->Some_0@)
}

pub proof fn lemma_mons_wf(ms: Seq<Mon<RBig>>)
    ensures
        terms_wf(mons_view(ms)),
        mons_view(ms).len() == ms.len(),
{
    assert forall|i: int| 0 <= i < mons_view(ms).len() implies (#[trigger] mons_view(ms)[i]).1.wf() by {
        assert(mons_view(ms)[i] == mon_view(ms[i]));
    }
}

pub proof fn lemma_val_wf(val: spec_fn(Var) -> Rat, v: Var)
    requires
        val_wf(val),
    ensures
        val(v).wf(),
{
}

// ---------------------------------------------------------------------------
// Variables and kinds
// ---------------------------------------------------------------------------

fn typ_rank_exec(t: VarType) -> (r: u8)
    ensures
        r as int == typ_rank(t),
{
    match t {
        VarType::Real => 0,
        VarType::Int => 1,
    }
}

/// `a.cmp(b)` for the derived `Ord` of `Var`.
pub fn var_cmp(a: &Var, b: &Var) -> (r: Ordering)
    ensures
        (r == Ordering::Less) == var_lt(*a, *b),
        (r == Ordering::Equal) == (*a == *b),
        (r == Ordering::Greater) == var_lt(*b, *a),
{
    if a.id < b.id {
        return Ordering::Less;
    }
    if a.id > b.id {
        return Ordering::Greater;
    }
    let ta = typ_rank_exec(a.typ);
    let tb = typ_rank_exec(b.typ);
    if ta < tb {
        Ordering::Less
    } else if ta > tb {
        Ordering::Greater
    } else {
        proof {
            assert(a.typ == b.typ);
        }
        Ordering::Equal
    }
}

fn is_int_var(v: &Var) -> (r: bool)
    ensures
        r == (v.typ == VarType::Int),
{
    match v.typ {
        VarType::Int => true,
        VarType::Real => false,
    }
}

impl Constraint {
    /// Reverse the constraint type as you would when multiplying the relation by -1.
    pub fn reverse(&self) -> (r: Self)
        ensures
            kind_view(r) == rkind_reverse(kind_view(*self)),
    {
        match self {
            Constraint::Eq => Constraint::Eq,
            Constraint::Le => Constraint::Ge,
            Constraint::Lt => Constraint::Gt,
            Constraint::Ge => Constraint::Le,
            Constraint::Gt => Constraint::Lt,
        }
    }
}

/// The least common multiple `x·y / gcd(x, y)` of two integers; positive for positive
/// arguments.
pub fn lcm(x: &IBig, y: &IBig) -> (r: IBig)
    requires
        ibig_val(*x) > 0,
        ibig_val(*y) > 0,
    ensures
        ibig_val(r) > 0,
{
    let p = ibig_mul(x, y);
    let g = ibig_gcd(x, y);
    let r = ibig_div(&p, &g);
    proof {
        let (xv, yv, gv) = (ibig_val(*x), ibig_val(*y), ibig_val(g));
        let q = xv / gv;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(xv, gv);
        assert(xv == gv * q);
        assert(q > 0) by (nonlinear_arith) requires xv == gv * q, xv > 0, gv > 0;
        assert(xv * yv == gv * (q * yv)) by (nonlinear_arith) requires xv == gv * q;
        assert(xv * yv >= 0) by (nonlinear_arith) requires xv > 0, yv > 0;
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish(q * yv, gv);
        assert(q * yv > 0) by (nonlinear_arith) requires q > 0, yv > 0;
    }
    r
}

// ---------------------------------------------------------------------------
// Combining terms
// ---------------------------------------------------------------------------

/// The first position whose variable is not below `v`, and whether it is `v`. Appending is
/// the fast case (terms usually arrive sorted).
fn find_var(out: &Vec<Mon<RBig>>, v: Var) -> (r: (bool, usize))
    requires
        mons_sorted(out@),
    ensures
        r.1 <= out@.len(),
        r.0 ==> r.1 < out@.len() && out@[r.1 as int].var == v,
        !r.0 ==> forall|j: int| 0 <= j < r.1 ==> var_lt((#[trigger] out@[j]).var, v),
        !r.0 ==> forall|j: int| r.1 <= j < out@.len() ==> var_lt(v, (#[trigger] out@[j]).var),
{
    let n = out.len();
    if n == 0 {
        return (false, 0);
    }
    match var_cmp(&out[n - 1].var, &v) {
        Ordering::Less => {
            proof {
                assert forall|j: int| 0 <= j < n implies var_lt((#[trigger] out@[j]).var, v) by {
                    if j < n - 1 {
                        assert(var_lt(out@[j].var, out@[n - 1].var));
                    }
                }
            }
            return (false, n);
        },
        _ => {},
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == out@.len(),
            i <= n,
            mons_sorted(out@),
            forall|j: int| 0 <= j < i ==> var_lt((#[trigger] out@[j]).var, v),
        decreases n - i,
    {
        match var_cmp(&out[i].var, &v) {
            Ordering::Less => {},
            Ordering::Equal => {
                return (true, i);
            },
            Ordering::Greater => {
                proof {
                    assert forall|j: int| i <= j < n implies var_lt(v, (#[trigger] out@[j]).var) by {
                        if j > i {
                            assert(var_lt(out@[i as int].var, out@[j].var));
                        }
                    }
                }
                return (false, i);
            },
        }
        i = i + 1;
    }
    (false, n)
}

/// Combine and sort terms by variable
///
/// pre-condition: none
/// post-condition: terms are sorted by variable and have non-zero coefficients, and their sum
/// is that of `terms` (for every valuation)
pub fn combine_terms_helper(terms: &[Mon<RBig>]) -> (r: Vec<Mon<RBig>>)
    ensures
        mons_sorted(r@),
        mons_nonzero(r@),
        forall|val: spec_fn(Var) -> Rat|
            #![trigger lsum(val, mons_view(r@))]
            val_wf(val) ==> req(lsum(val, mons_view(r@)), lsum(val, mons_view(terms@))),
{
    let mut out: Vec<Mon<RBig>> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert forall|val: spec_fn(Var) -> Rat| #![trigger lsum(val, mons_view(out@))] val_wf(val) implies req(
            lsum(val, mons_view(out@)),
            rsum(val, mons_view(terms@), 0),
        ) by {}
    }
    while i < terms.len()
        invariant
            i <= terms@.len(),
            mons_sorted(out@),
            mons_nonzero(out@),
            forall|val: spec_fn(Var) -> Rat|
                #![trigger lsum(val, mons_view(out@))]
                val_wf(val) ==> req(lsum(val, mons_view(out@)), rsum(val, mons_view(terms@), i as int)),
        decreases terms@.len() - i,
    {
        let ghost o = out@;
        let ghost mt = mons_view(terms@);
        let m = &terms[i];
        proof {
            lemma_mons_wf(o);
            lemma_mons_wf(terms@);
            assert(mt[i as int] == mon_view(*m));
        }
        if rbig_is_zero(&m.coeff) {
            proof {
                assert forall|val: spec_fn(Var) -> Rat| #![trigger lsum(val, mons_view(out@))] val_wf(val) implies req(
                    lsum(val, mons_view(out@)),
                    rsum(val, mt, i + 1),
                ) by {
                    let s = rsum(val, mt, i as int);
                    let z = tval(val, mt[i as int]);
                    lemma_rsum_wf(val, mt, i as int);
                    lemma_lsum_wf(val, mons_view(o));
                    lemma_val_wf(val, m.var);
                    lemma_rmul_zero(rbig_view(m.coeff), val(m.var));
                    lemma_rat_ops_wf(rbig_view(m.coeff), val(m.var));
                    lemma_radd_zero(s, z);
                    lemma_rat_ops_wf(s, z);
                    lemma_req_symm(radd(s, z), s);
                    lemma_req_trans(lsum(val, mons_view(o)), s, radd(s, z));
                }
            }
        } else {
            let (found, p) = find_var(&out, m.var);
            if found {
                let sum = rbig_add(&out[p].coeff, &m.coeff);
                let ghost c2 = rbig_view(sum);
                let ghost u = mons_view(o).update(p as int, (m.var, c2));
                proof {
                    assert(mons_view(o)[p as int].0 == m.var);
                    assert forall|val: spec_fn(Var) -> Rat| val_wf(val) implies #[trigger] req(
                        lsum(val, u),
                        rsum(val, mt, i + 1),
                    ) by {
                        lemma_lsum_add_at(val, mons_view(o), p as int, c2, rbig_view(m.coeff));
                        assert((mons_view(o)[p as int].0, rbig_view(m.coeff)) == mt[i as int]);
                        let s = rsum(val, mt, i as int);
                        let t = tval(val, mt[i as int]);
                        lemma_rsum_wf(val, mt, i as int);
                        lemma_lsum_wf(val, mons_view(o));
                        lemma_tval_wf(val, mt[i as int]);
                        lemma_req_refl(t);
                        lemma_radd_cong(lsum(val, mons_view(o)), s, t, t);
                        lemma_rat_ops_wf(lsum(val, mons_view(o)), t);
                        lemma_rat_ops_wf(s, t);
                        assert(terms_wf(u)) by {
                            assert forall|j: int| 0 <= j < u.len() implies (#[trigger] u[j]).1.wf() by {
                                if j != p {
                                    assert(u[j] == mons_view(o)[j]);
                                }
                            }
                        }
                        lemma_lsum_wf(val, u);
                        lemma_req_trans(lsum(val, u), radd(lsum(val, mons_view(o)), t), radd(s, t));
                    }
                }
                if rbig_is_zero(&sum) {
                    out.remove(p);
                    proof {
                        assert(mons_view(out@) =~= u.remove(p as int));
                        assert forall|val: spec_fn(Var) -> Rat| #![trigger lsum(val, mons_view(out@))] val_wf(val) implies req(
                            lsum(val, mons_view(out@)),
                            rsum(val, mt, i + 1),
                        ) by {
                            assert(req(lsum(val, u), rsum(val, mt, i + 1)));
                            assert(terms_wf(u)) by {
                                assert forall|j: int| 0 <= j < u.len() implies (#[trigger] u[j]).1.wf() by {
                                    if j != p {
                                        assert(u[j] == mons_view(o)[j]);
                                    }
                                }
                            }
                            lemma_lsum_remove_zero(val, u, p as int);
                            lemma_lsum_wf(val, u);
                            lemma_lsum_wf(val, u.remove(p as int));
                            lemma_rsum_wf(val, mt, i + 1);
                            lemma_req_trans(lsum(val, u.remove(p as int)), lsum(val, u), rsum(val, mt, i + 1));
                        }
                        assert(mons_sorted(out@)) by {
                            assert forall|a: int, b: int| #![trigger out@[a], out@[b]] 0 <= a < b < out@.len() implies var_lt(
                                out@[a].var,
                                out@[b].var,
                            ) by {
                                let a0 = if a < p { a } else { a + 1 };
                                let b0 = if b < p { b } else { b + 1 };
                                assert(out@[a] == o[a0] && out@[b] == o[b0]);
                                assert(var_lt(o[a0].var, o[b0].var));
                            }
                        }
                        assert(mons_nonzero(out@)) by {
                            assert forall|a: int| 0 <= a < out@.len() implies rbig_view((#[trigger] out@[a]).coeff).num != 0 by {
                                let a0 = if a < p { a } else { a + 1 };
                                assert(out@[a] == o[a0]);
                            }
                        }
                    }
                } else {
                    let ghost x = Mon { var: m.var, coeff: sum };
                    out[p] = Mon { var: m.var, coeff: sum };
                    proof {
                        assert(out@ == o.update(p as int, x));
                        assert(mons_view(out@) =~= u);
                        assert(mons_sorted(out@)) by {
                            assert forall|a: int, b: int| #![trigger out@[a], out@[b]] 0 <= a < b < out@.len() implies var_lt(
                                out@[a].var,
                                out@[b].var,
                            ) by {
                                assert(out@[a].var == o[a].var && out@[b].var == o[b].var);
                                assert(var_lt(o[a].var, o[b].var));
                            }
                        }
                        assert(mons_nonzero(out@)) by {
                            assert forall|a: int| 0 <= a < out@.len() implies rbig_view((#[trigger] out@[a]).coeff).num != 0 by {
                                if a != p {
                                    assert(out@[a] == o[a]);
                                }
                            }
                        }
                    }
                }
            } else {
                let ghost x = Mon { var: m.var, coeff: m.coeff };
                out.insert(p, Mon { var: m.var, coeff: rbig_clone(&m.coeff) });
                proof {
                    assert(mons_view(out@) =~= mons_view(o).insert(p as int, mt[i as int]));
                    assert forall|val: spec_fn(Var) -> Rat| #![trigger lsum(val, mons_view(out@))] val_wf(val) implies req(
                        lsum(val, mons_view(out@)),
                        rsum(val, mt, i + 1),
                    ) by {
                        lemma_lsum_insert(val, mons_view(o), p as int, mt[i as int]);
                        let s = rsum(val, mt, i as int);
                        let t = tval(val, mt[i as int]);
                        lemma_rsum_wf(val, mt, i as int);
                        lemma_lsum_wf(val, mons_view(o));
                        lemma_lsum_wf(val, mons_view(out@));
                        lemma_tval_wf(val, mt[i as int]);
                        lemma_req_refl(t);
                        lemma_radd_cong(lsum(val, mons_view(o)), s, t, t);
                        lemma_rat_ops_wf(lsum(val, mons_view(o)), t);
                        lemma_rat_ops_wf(s, t);
                        lemma_req_trans(lsum(val, mons_view(out@)), radd(lsum(val, mons_view(o)), t), radd(s, t));
                    }
                    assert(mons_sorted(out@)) by {
                        assert forall|a: int, b: int| #![trigger out@[a], out@[b]] 0 <= a < b < out@.len() implies var_lt(
                            out@[a].var,
                            out@[b].var,
                        ) by {
                            if a < p && b < p {
                                assert(var_lt(o[a].var, o[b].var));
                            } else if a < p && b == p {
                                assert(var_lt(o[a].var, m.var));
                            } else if a < p {
                                assert(var_lt(o[a].var, o[b - 1].var));
                            } else if a == p {
                                assert(var_lt(m.var, o[b - 1].var));
                            } else {
                                assert(var_lt(o[a - 1].var, o[b - 1].var));
                            }
                        }
                    }
                    assert(mons_nonzero(out@)) by {
                        assert forall|a: int| 0 <= a < out@.len() implies rbig_view((#[trigger] out@[a]).coeff).num != 0 by {
                            if a < p {
                                assert(out@[a] == o[a]);
                            } else if a > p {
                                assert(out@[a] == o[a - 1]);
                            }
                        }
                    }
                }
            }
        }
        i = i + 1;
    }
    proof {
        lemma_mons_wf(terms@);
    }
    out
}

// ---------------------------------------------------------------------------
// Normalization and tightening
// ---------------------------------------------------------------------------

/// The value of a relation's terms is an integer under an integer valuation, when every
/// variable is `Int` and every coefficient an integer.
proof fn lemma_rel_int_lsum(val: spec_fn(Var) -> Rat, ts: Seq<(Var, Rat)>)
    requires
        val_wf(val),
        int_val(val),
        terms_wf(ts),
        forall|j: int| 0 <= j < ts.len() ==> (#[trigger] ts[j]).0.typ == VarType::Int && ris_int(ts[j].1),
    ensures
        ris_int(lsum(val, ts)),
{
    assert forall|j: int| 0 <= j < ts.len() implies ris_int((#[trigger] ts[j]).1) && ris_int(val(ts[j].0)) by {
        assert(ts[j].0.typ == VarType::Int);
    }
    lemma_lsum_int(val, ts);
}

/// A dashu rational equal to a positive integer `g` is the pair `g / 1`.
proof fn lemma_rbig_int(r: RBig, g: int)
    requires
        req(rbig_view(r), rat(g)),
    ensures
        rbig_view(r) == rat(g),
{
    let v = rbig_view(r);
    lemma_rat_int(g, g);
    lemma_ris_int_cong(v, rat(g));
    lemma_reduced_int(v);
}

/// `a % g == 0` and `g % h == 0` give `a % h == 0`.
proof fn lemma_divides_trans(a: int, g: int, h: int)
    requires
        g > 0,
        h > 0,
        a % g == 0,
        g % h == 0,
    ensures
        a % h == 0,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, g);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(g, h);
    let q1 = a / g;
    let q2 = g / h;
    assert(a == (q2 * q1) * h) by (nonlinear_arith) requires a == g * q1, g == h * q2;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q2 * q1, h);
}

/// `x % |x| == 0` for `x != 0`, and `0 % h == 0`.
proof fn lemma_divides_self(x: int, h: int)
    requires
        h > 0,
    ensures
        x > 0 ==> x % x == 0,
        x < 0 ==> x % (-x) == 0,
        0int % h == 0,
{
    if x > 0 {
        vstd::arithmetic::div_mod::lemma_mod_self_0(x);
    }
    if x < 0 {
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(-1, -x);
        assert((-1) * (-x) == x) by (nonlinear_arith);
    }
    vstd::arithmetic::div_mod::lemma_small_mod(0, h as nat);
}

/// An integer `a` divided by a positive integer `g` that divides it is an integer.
proof fn lemma_divided_int(a: Rat, g: int)
    requires
        a.wf(),
        a.den == 1,
        g > 0,
        a.num % g == 0,
    ensures
        rdiv(a, rat(g)) == (Rat { num: a.num, den: g }),
        rdiv(a, rat(g)).wf(),
        ris_int(rdiv(a, rat(g))),
{
}

/// The numerators of the first `n` coefficients are divisible by `g` (all zero if `g` is zero).
pub open spec fn divides_all(ms: Seq<Mon<RBig>>, n: int, g: int) -> bool {
    &&& g > 0 ==> forall|j: int| 0 <= j < n ==> rbig_view((#[trigger] ms[j]).coeff).num % g == 0
    &&& g == 0 ==> forall|j: int| 0 <= j < n ==> rbig_view((#[trigger] ms[j]).coeff).num == 0
}

pub proof fn lemma_same_sols_refl(a: RelV<Var>)
    ensures
        same_sols(a, a),
        int_same_sols(a, a),
{
}

impl Rel<RBig> {
    /// Combine and sort the relation's terms by variable
    ///
    /// pre-condition: none
    /// post-condition: terms are sorted by variable and have non-zero coefficients
    pub fn combine_terms(&mut self)
        ensures
            same_sols(rel_view(*final(self)), rel_view(*old(self))),
            mons_sorted(final(self).terms@),
            mons_nonzero(final(self).terms@),
    {
        let t = combine_terms_helper(&self.terms);
        self.terms = t;
        proof {
            let a = rel_view(*final(self));
            let b = rel_view(*old(self));
            assert forall|val: spec_fn(Var) -> Rat|
                #![trigger rel_holds(val, a)]
                #![trigger rel_holds(val, b)]
                val_wf(val) implies rel_holds(val, a) == rel_holds(val, b) by {
                lemma_mons_wf(final(self).terms@);
                lemma_mons_wf(old(self).terms@);
                lemma_lsum_wf(val, a.terms);
                lemma_lsum_wf(val, b.terms);
                assert(req(lsum(val, mons_view(t@)), lsum(val, mons_view(old(self).terms@))));
                lemma_req_refl(a.constant);
                lemma_kind_cong(a.kind, lsum(val, a.terms), lsum(val, b.terms), a.constant, b.constant);
            }
        }
    }

    /// Rewrite self to an equivalent (in)equality whose initial term has positive coefficient.
    ///
    /// post-conditions:
    ///   - `self.terms.is_empty() || self.terms[0].coeff > 0`
    ///   - if self.constraint == Eq then self'.contraint == Eq
    ///   - if self.constraint == Lq and `self.terms[0].coeff < 0` then self'.contraint == Ge
    ///   - if self.constraint == Ge and `self.terms[0].coeff < 0` then self'.contraint == Le
    ///
    pub(crate) fn make_initial_term_positive(&mut self)
        ensures
            same_sols(rel_view(*final(self)), rel_view(*old(self))),
            same_vars(final(self).terms@, old(self).terms@),
            mons_nonzero(old(self).terms@) ==> mons_nonzero(final(self).terms@),
    {
        if self.terms.len() == 0 {
            return;
        }
        let zero = rbig_zero();
        match rbig_cmp(&self.terms[0].coeff, &zero) {
            Ordering::Greater => {
                return;
            },
            _ => {},
        }
        let ghost s0 = old(self).terms@;
        let n = self.terms.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == s0.len(),
                self.terms@.len() == n,
                i <= n,
                self.constant == old(self).constant,
                self.constraint_type == old(self).constraint_type,
                forall|j: int| #![trigger self.terms@[j]] 0 <= j < i ==> self.terms@[j].var == s0[j].var && req(
                    rbig_view(self.terms@[j].coeff),
                    rneg(rbig_view(s0[j].coeff)),
                ),
                forall|j: int| #![trigger self.terms@[j]] i <= j < n ==> self.terms@[j] == s0[j],
            decreases n - i,
        {
            let c = rbig_neg(&self.terms[i].coeff);
            let v = self.terms[i].var;
            self.terms[i] = Mon { var: v, coeff: c };
            i = i + 1;
        }
        self.constant = rbig_neg(&self.constant);
        self.constraint_type = self.constraint_type.reverse();
        proof {
            let a = rel_view(*final(self));
            let b = rel_view(*old(self));
            lemma_mons_wf(final(self).terms@);
            lemma_mons_wf(s0);
            assert forall|j: int| 0 <= j < b.terms.len() implies (#[trigger] a.terms[j]).0 == b.terms[j].0
                && req(a.terms[j].1, rmul(b.terms[j].1, rat(-1))) by {
                assert(a.terms[j] == mon_view(final(self).terms@[j]));
                assert(b.terms[j] == mon_view(s0[j]));
                lemma_rmul_minus_one(b.terms[j].1);
            }
            assert forall|val: spec_fn(Var) -> Rat|
                #![trigger rel_holds(val, a)]
                #![trigger rel_holds(val, b)]
                val_wf(val) implies rel_holds(val, a) == rel_holds(val, b) by {
                lemma_rel_negate(val, b, a);
            }
            assert(same_vars(final(self).terms@, s0)) by {
                assert forall|j: int| 0 <= j < n implies (#[trigger] final(self).terms@[j]).var == s0[j].var by {}
            }
            if mons_nonzero(s0) {
                assert forall|j: int| 0 <= j < n implies rbig_view((#[trigger] final(self).terms@[j]).coeff).num != 0 by {
                    assert(rbig_view(s0[j].coeff).num != 0);
                    lemma_req_nonzero(rbig_view(final(self).terms@[j].coeff), rneg(rbig_view(s0[j].coeff)));
                }
            }
        }
    }

    /// Multiply every coefficient and the constant by `k`, a positive rational.
    fn scale_by(&mut self, k: &RBig)
        requires
            rlt(rzero(), rbig_view(*k)),
        ensures
            same_sols(rel_view(*final(self)), rel_view(*old(self))),
            same_vars(final(self).terms@, old(self).terms@),
            forall|j: int| 0 <= j < old(self).terms@.len() ==> req(
                rbig_view((#[trigger] final(self).terms@[j]).coeff),
                rmul(rbig_view(old(self).terms@[j].coeff), rbig_view(*k)),
            ),
    {
        let ghost s0 = old(self).terms@;
        let n = self.terms.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == s0.len(),
                self.terms@.len() == n,
                i <= n,
                self.constant == old(self).constant,
                self.constraint_type == old(self).constraint_type,
                forall|j: int| #![trigger self.terms@[j]] 0 <= j < i ==> self.terms@[j].var == s0[j].var && req(
                    rbig_view(self.terms@[j].coeff),
                    rmul(rbig_view(s0[j].coeff), rbig_view(*k)),
                ),
                forall|j: int| #![trigger self.terms@[j]] i <= j < n ==> self.terms@[j] == s0[j],
            decreases n - i,
        {
            let c = rbig_mul(&self.terms[i].coeff, k);
            let v = self.terms[i].var;
            self.terms[i] = Mon { var: v, coeff: c };
            i = i + 1;
        }
        rbig_mul_assign(&mut self.constant, k);
        proof {
            let a = rel_view(*final(self));
            let b = rel_view(*old(self));
            lemma_mons_wf(final(self).terms@);
            lemma_mons_wf(s0);
            assert forall|j: int| 0 <= j < b.terms.len() implies (#[trigger] a.terms[j]).0 == b.terms[j].0
                && req(a.terms[j].1, rmul(b.terms[j].1, rbig_view(*k))) by {
                assert(a.terms[j] == mon_view(final(self).terms@[j]));
                assert(b.terms[j] == mon_view(s0[j]));
            }
            assert forall|val: spec_fn(Var) -> Rat|
                #![trigger rel_holds(val, a)]
                #![trigger rel_holds(val, b)]
                val_wf(val) implies rel_holds(val, a) == rel_holds(val, b) by {
                lemma_rel_scale(val, b, a, rbig_view(*k));
            }
            assert(same_vars(final(self).terms@, s0)) by {
                assert forall|j: int| 0 <= j < n implies (#[trigger] final(self).terms@[j]).var == s0[j].var by {}
            }
        }
    }

    /// Clear denominators and reduce so that they are integral and relatively prime
    fn make_integral(&mut self)
        requires
            mons_nonzero(old(self).terms@),
        ensures
            same_sols(rel_view(*final(self)), rel_view(*old(self))),
            same_vars(final(self).terms@, old(self).terms@),
    {
        // compute the lcm of the coefficients and constant
        // l = lcm(d_1, d_2, ..., d_n, c)
        let mut tmp_lcm = ibig_from_ubig(rbig_denominator(&self.constant));
        let n = self.terms.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == self.terms@.len(),
                i <= n,
                ibig_val(tmp_lcm) > 0,
            decreases n - i,
        {
            let d = ibig_from_ubig(rbig_denominator(&self.terms[i].coeff));
            tmp_lcm = lcm(&tmp_lcm, &d);
            i = i + 1;
        }
        // clear denominators
        // multiply by l: sum (n_i * (l / d_i)) x_i <= b * (l / c)
        let l = rbig_from_ibig(tmp_lcm);
        let ghost s0 = self.terms@;
        proof {
            lemma_rbig_int(l, ibig_val(tmp_lcm));
        }
        self.scale_by(&l);
        // When there are terms with non-zero coefficients, compute overall gcd
        // of the now integral coefficients and constant g = gcd(n_i (l / d_i), ... b * (l / c))
        if n > 0 {
            proof {
                assert(rbig_view(s0[0].coeff).num != 0);
                lemma_rmul_nonzero(rbig_view(s0[0].coeff), rbig_view(l));
                lemma_rat_ops_wf(rbig_view(s0[0].coeff), rbig_view(l));
                lemma_req_nonzero(rbig_view(self.terms@[0].coeff), rmul(rbig_view(s0[0].coeff), rbig_view(l)));
            }
            let mut gcd = ibig_abs(rbig_numerator(&self.terms[0].coeff));
            let mut j: usize = 0;
            while j < n
                invariant
                    n == self.terms@.len(),
                    j <= n,
                    ibig_val(gcd) > 0,
                decreases n - j,
            {
                gcd = ibig_gcd(&gcd, rbig_numerator(&self.terms[j].coeff));
                if ibig_eq(&gcd, &ibig_one()) {
                    // common enough case to stop early
                    j = n;
                } else {
                    j = j + 1;
                }
            }
            gcd = ibig_gcd(&gcd, rbig_numerator(&self.constant));
            // reduce: ensures that the coefficients and constant are relatively prime
            // divide all coefficients by g
            if !ibig_eq(&gcd, &ibig_one()) {
                let g = rbig_from_ibig(gcd);
                proof {
                    lemma_rbig_int(g, ibig_val(gcd));
                }
                self.divide_by(&g);
            }
        }
    }

    /// Divide every coefficient and the constant by `g`, a positive rational.
    fn divide_by(&mut self, g: &RBig)
        requires
            rbig_view(*g).num > 0,
        ensures
            same_sols(rel_view(*final(self)), rel_view(*old(self))),
            same_vars(final(self).terms@, old(self).terms@),
            forall|j: int| 0 <= j < old(self).terms@.len() ==> req(
                rbig_view((#[trigger] final(self).terms@[j]).coeff),
                rdiv(rbig_view(old(self).terms@[j].coeff), rbig_view(*g)),
            ),
            req(rbig_view(final(self).constant), rdiv(rbig_view(old(self).constant), rbig_view(*g))),
            final(self).constraint_type == old(self).constraint_type,
    {
        let ghost s0 = old(self).terms@;
        let ghost k = rinv(rbig_view(*g));
        let n = self.terms.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == s0.len(),
                self.terms@.len() == n,
                i <= n,
                rbig_view(*g).num > 0,
                self.constant == old(self).constant,
                self.constraint_type == old(self).constraint_type,
                forall|j: int| #![trigger self.terms@[j]] 0 <= j < i ==> self.terms@[j].var == s0[j].var && req(
                    rbig_view(self.terms@[j].coeff),
                    rdiv(rbig_view(s0[j].coeff), rbig_view(*g)),
                ),
                forall|j: int| #![trigger self.terms@[j]] i <= j < n ==> self.terms@[j] == s0[j],
            decreases n - i,
        {
            let c = rbig_div(&self.terms[i].coeff, g);
            let v = self.terms[i].var;
            self.terms[i] = Mon { var: v, coeff: c };
            i = i + 1;
        }
        rbig_div_assign(&mut self.constant, g);
        proof {
            let a = rel_view(*final(self));
            let b = rel_view(*old(self));
            lemma_mons_wf(final(self).terms@);
            lemma_mons_wf(s0);
            lemma_rdiv_pos(b.constant, rbig_view(*g));
            assert forall|j: int| 0 <= j < b.terms.len() implies (#[trigger] a.terms[j]).0 == b.terms[j].0
                && req(a.terms[j].1, rmul(b.terms[j].1, k)) by {
                assert(a.terms[j] == mon_view(final(self).terms@[j]));
                assert(b.terms[j] == mon_view(s0[j]));
                lemma_rdiv_pos(b.terms[j].1, rbig_view(*g));
            }
            assert forall|val: spec_fn(Var) -> Rat|
                #![trigger rel_holds(val, a)]
                #![trigger rel_holds(val, b)]
                val_wf(val) implies rel_holds(val, a) == rel_holds(val, b) by {
                lemma_rel_scale(val, b, a, k);
            }
            assert(same_vars(final(self).terms@, s0)) by {
                assert forall|j: int| 0 <= j < n implies (#[trigger] final(self).terms@[j]).var == s0[j].var by {}
            }
        }
    }

    /// Tighten a normalized inequality over integer variables to the integer grid.
    ///
    /// When every variable is integer-typed (and, after [`Self::normalize`], every coefficient is
    /// an integer), `Σ aᵢxᵢ` only takes integer values. With `g = gcd(aᵢ)` the relation is
    /// rewritten as `Σ (aᵢ/g)xᵢ ⋈ c/g` and then:
    /// - `≤ c` becomes `≤ ⌊c⌋` and `< c` becomes `≤ ⌈c⌉ − 1`,
    /// - `≥ c` becomes `≥ ⌈c⌉` and `> c` becomes `≥ ⌊c⌋ + 1`.
    ///
    /// The result has the same integer solutions but a strictly smaller (or equal) rational
    /// relaxation. Without it, e.g. `−1 < x − y < 0` is feasible over the rationals and, if the
    /// system is otherwise unbounded, branch-and-bound on `x` and `y` never terminates; tightened,
    /// it is `x − y ≤ −1 ∧ x − y ≥ 0`, which the relaxation alone refutes.
    ///
    /// Equalities are left unchanged, but checked: `Σ aᵢxᵢ = c` has no integer solution when `g`
    /// does not divide `c` (e.g. `2x + 2y = 1`), and `true` is returned. Relations mentioning a
    /// non-integer variable, or whose coefficients are all zero, are left unchanged. The
    /// coefficients stay integral, relatively prime, and with positive leading term, so a
    /// normalized relation remains normalized.
    ///
    /// Returns `true` iff the relation is shown to have no integer solution.
    ///
    /// Verified: `true` means no integer solution (`int_unsat`); otherwise the integer
    /// solutions are unchanged (`int_same_sols`).
    pub fn tighten_integral(&mut self) -> (r: bool)
        ensures
            r ==> int_unsat(rel_view(*old(self))),
            !r ==> int_same_sols(rel_view(*final(self)), rel_view(*old(self))),
            same_vars(final(self).terms@, old(self).terms@),
    {
        proof {
            lemma_same_sols_refl(rel_view(*self));
        }
        let n = self.terms.len();
        if n == 0 {
            return false;
        }
        let mut i: usize = 0;
        while i < n
            invariant
                n == self.terms@.len(),
                i <= n,
                *self == *old(self),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.terms@[j]).var.typ == VarType::Int && rbig_view(
                    self.terms@[j].coeff,
                ).den == 1,
            decreases n - i,
        {
            if !(is_int_var(&self.terms[i].var) && rbig_is_int(&self.terms[i].coeff)) {
                return false;
            }
            i = i + 1;
        }
        let ghost s0 = self.terms@;
        let mut gcd = ibig_abs(rbig_numerator(&self.terms[0].coeff));
        proof {
            let x = rbig_view(s0[0].coeff).num;
            lemma_divides_self(x, 1);
        }
        i = 1;
        while i < n
            invariant
                n == self.terms@.len(),
                1 <= i <= n,
                *self == *old(self),
                s0 == self.terms@,
                ibig_val(gcd) >= 0,
                divides_all(s0, i as int, ibig_val(gcd)),
            decreases n - i,
        {
            let g2 = ibig_gcd(&gcd, rbig_numerator(&self.terms[i].coeff));
            proof {
                let (g, h, b) = (ibig_val(gcd), ibig_val(g2), rbig_view(s0[i as int].coeff).num);
                if h > 0 {
                    lemma_divides_self(0, h);
                    assert forall|j: int| 0 <= j < i + 1 implies rbig_view((#[trigger] s0[j]).coeff).num % h == 0 by {
                        if j < i && g > 0 {
                            lemma_divides_trans(rbig_view(s0[j].coeff).num, g, h);
                        }
                    }
                }
            }
            gcd = g2;
            i = i + 1;
        }
        // All coefficients are zero (`self` is not normalized): nothing to tighten.
        if ibig_eq(&gcd, &ibig_zero()) {
            return false;
        }
        let ghost gv = ibig_val(gcd);
        let g = rbig_from_ibig(gcd);
        proof {
            lemma_rbig_int(g, gv);
        }
        // The terms divided by `g`, which have integer coefficients.
        let ghost t1 = Seq::new(n as nat, |j: int| (s0[j].var, rdiv(rbig_view(s0[j].coeff), rat(gv))));
        proof {
            lemma_mons_wf(s0);
            assert forall|j: int| 0 <= j < n implies (#[trigger] t1[j]).0.typ == VarType::Int && ris_int(t1[j].1)
                && t1[j].1.wf() by {
                assert(s0[j].var.typ == VarType::Int);
                lemma_divided_int(rbig_view(s0[j].coeff), gv);
            }
            assert(terms_wf(t1)) by {
                assert forall|j: int| 0 <= j < t1.len() implies (#[trigger] t1[j]).1.wf() by {
                    lemma_divided_int(rbig_view(s0[j].coeff), gv);
                }
            }
        }
        if let Constraint::Eq = self.constraint_type {
            let q = rbig_div(&self.constant, &g);
            let r = !rbig_is_int(&q);
            proof {
                if r {
                    let r0 = rel_view(*self);
                    let k = rinv(rat(gv));
                    lemma_reduced_int(rbig_view(q));
                    lemma_rdiv_pos(r0.constant, rat(gv));
                    assert(scaled_by(r0.terms, t1, k)) by {
                        assert forall|j: int| 0 <= j < r0.terms.len() implies (#[trigger] t1[j]).0 == r0.terms[j].0
                            && req(t1[j].1, rmul(r0.terms[j].1, k)) by {
                            assert(r0.terms[j] == mon_view(s0[j]));
                            lemma_rdiv_pos(r0.terms[j].1, rat(gv));
                            lemma_req_refl(t1[j].1);
                        }
                    }
                    assert forall|val: spec_fn(Var) -> Rat| #[trigger] rel_holds(val, r0) implies !(val_wf(val)
                        && int_val(val)) by {
                        if val_wf(val) && int_val(val) {
                            let l0 = lsum(val, r0.terms);
                            lemma_lsum_wf(val, r0.terms);
                            lemma_lsum_wf(val, t1);
                            lemma_lsum_scale(val, r0.terms, t1, k);
                            lemma_rel_int_lsum(val, t1);
                            // l0 = c, so l0·k ~ c·k = c / g ~ q, which is not an integer.
                            lemma_req_refl(k);
                            lemma_rmul_cong(l0, r0.constant, k, k);
                            lemma_rat_ops_wf(l0, k);
                            lemma_rat_ops_wf(r0.constant, k);
                            lemma_req_trans(lsum(val, t1), rmul(l0, k), rmul(r0.constant, k));
                            lemma_req_symm(rbig_view(q), rmul(r0.constant, k));
                            lemma_req_trans(lsum(val, t1), rmul(r0.constant, k), rbig_view(q));
                            lemma_ris_int_cong(lsum(val, t1), rbig_view(q));
                        }
                    }
                }
            }
            return r;
        }
        let ghost r0 = rel_view(*self);
        self.divide_by(&g);
        let ghost r1 = rel_view(*self);
        let k = match self.constraint_type {
            Constraint::Le => rbig_floor(&self.constant),
            Constraint::Lt => ibig_sub(&rbig_ceil(&self.constant), &ibig_one()),
            Constraint::Ge => rbig_ceil(&self.constant),
            Constraint::Gt => ibig_add(&rbig_floor(&self.constant), &ibig_one()),
            Constraint::Eq => ibig_zero(),
        };
        let ct = match self.constraint_type {
            Constraint::Le | Constraint::Lt => Constraint::Le,
            Constraint::Ge | Constraint::Gt => Constraint::Ge,
            Constraint::Eq => Constraint::Eq,
        };
        let ghost kv = ibig_val(k);
        self.constraint_type = ct;
        self.constant = rbig_from_ibig(k);
        proof {
            let r2 = rel_view(*self);
            lemma_mons_wf(self.terms@);
            assert(r2.terms == r1.terms);
            // The divided coefficients are integers.
            assert forall|j: int| 0 <= j < n implies (#[trigger] r1.terms[j]).0.typ == VarType::Int && ris_int(
                r1.terms[j].1,
            ) by {
                assert(r1.terms[j] == mon_view(self.terms@[j]));
                assert(s0[j].var.typ == VarType::Int);
                lemma_divided_int(rbig_view(s0[j].coeff), gv);
                lemma_ris_int_cong(r1.terms[j].1, t1[j].1);
            }
            let c1 = r1.constant;
            lemma_rat_int(kv, kv);
            assert forall|val: spec_fn(Var) -> Rat|
                #![trigger rel_holds(val, r2)]
                #![trigger rel_holds(val, r0)]
                val_wf(val) && int_val(val) implies rel_holds(val, r2) == rel_holds(val, r0) by {
                let l1 = lsum(val, r1.terms);
                lemma_lsum_wf(val, r1.terms);
                lemma_rel_int_lsum(val, r1.terms);
                assert(rel_holds(val, r1) == rel_holds(val, r0));
                lemma_round(l1, c1);
                lemma_req_refl(l1);
                lemma_kind_cong(r2.kind, l1, l1, r2.constant, rat(kv));
            }
        }
        false
    }

    /// Convert relation bounds over the rationals to bounds over [QDelta].
    ///
    /// Replacing bounds for strict constraint types with non-strict bounds is done, as well as simply
    /// injecting rational bounds for already non-strict constraint types.
    ///
    /// Verified: a rational value of the terms is within the bounds exactly when it satisfies
    /// the relation (`in_qbounds`).
    pub(crate) fn to_qdelta_bounds(&self) -> (b: Bounds<QDelta>)
        ensures
            forall|l: Rat| l.wf() ==> #[trigger] in_qbounds(b, qof(l)) == kind_holds(
                kind_view(self.constraint_type),
                l,
                rbig_view(self.constant),
            ),
    {
        let constant = rbig_clone(&self.constant);
        let ghost c = rbig_view(constant);
        let b = match self.constraint_type {
            // non-strict relations are not adjusted by δ
            // s = c <=> c <= s && s <= c
            Constraint::Eq => Bounds {
                lower: Some(QDelta::of_rat(rbig_clone(&constant))),
                upper: Some(QDelta::of_rat(constant)),
            },
            Constraint::Le => Bounds { lower: None, upper: Some(QDelta::of_rat(constant)) },
            Constraint::Ge => Bounds { lower: Some(QDelta::of_rat(constant)), upper: None },
            // strict relations are adjusted either down or up by δ
            Constraint::Lt => {
                let x = QDelta::of_rat(constant);
                let d = QDelta::delta_value();
                let ghost (xv, dv) = (x@, d@);
                let hi = x.difference_owned(d);
                proof {
                    lemma_qdelta_wf(hi);
                    lemma_qd_ops_wf(xv, dv, c);
                    lemma_qd_ops_wf(qof(c), qdelta(), c);
                    lemma_qd_ops_cong(xv, qof(c), dv, qdelta(), c, c);
                    lemma_qeq_equiv(hi@, qsub(xv, dv), qsub(qof(c), qdelta()));
                }
                Bounds { lower: None, upper: Some(hi) }
            },
            Constraint::Gt => {
                let x = QDelta::of_rat(constant);
                let d = QDelta::delta_value();
                let ghost (xv, dv) = (x@, d@);
                let lo = x.sum_owned(d);
                proof {
                    lemma_qdelta_wf(lo);
                    lemma_qd_ops_wf(xv, dv, c);
                    lemma_qd_ops_wf(qof(c), qdelta(), c);
                    lemma_qd_ops_cong(xv, qof(c), dv, qdelta(), c, c);
                    lemma_qeq_equiv(lo@, qadd(xv, dv), qadd(qof(c), qdelta()));
                }
                Bounds { lower: Some(lo), upper: None }
            },
        };
        proof {
            lemma_qd_ops_wf(qof(c), qdelta(), c);
            assert forall|l: Rat| l.wf() implies #[trigger] in_qbounds(b, qof(l)) == kind_holds(
                kind_view(self.constraint_type),
                l,
                c,
            ) by {
                lemma_qd_ops_wf(qof(l), qdelta(), l);
                lemma_qd_embed(l, c);
                lemma_qd_embed(c, l);
                lemma_rle_total(l, c);
                lemma_qeq_equiv(qof(l), qof(l), qof(l));
                if let Some(lo) = b.lower {
                    lemma_qdelta_wf(lo);
                    match self.constraint_type {
                        Constraint::Gt => {
                            lemma_qd_strict_lower(l, c);
                            lemma_qeq_equiv(lo@, qadd(qof(c), qdelta()), qof(l));
                            lemma_qle_cong(lo@, qadd(qof(c), qdelta()), qof(l), qof(l));
                        },
                        _ => {
                            lemma_qeq_equiv(lo@, qof(c), qof(l));
                            lemma_qle_cong(lo@, qof(c), qof(l), qof(l));
                        },
                    }
                }
                if let Some(hi) = b.upper {
                    lemma_qdelta_wf(hi);
                    match self.constraint_type {
                        Constraint::Lt => {
                            lemma_qd_strict_upper(l, c);
                            lemma_qeq_equiv(hi@, qsub(qof(c), qdelta()), qof(l));
                            lemma_qle_cong(qof(l), qof(l), hi@, qsub(qof(c), qdelta()));
                        },
                        _ => {
                            lemma_qeq_equiv(hi@, qof(c), qof(l));
                            lemma_qle_cong(qof(l), qof(l), hi@, qof(c));
                        },
                    }
                }
            }
        }
        b
    }

    /// Normalize self
    ///
    /// Normalized means:
    /// - there is at least one term on the homogeneous side
    /// - term variables are unique and in order
    /// - coefficients a_i are integers, mutually relatively prime, and != 0
    /// - the leading coefficient of the terms is > 0
    ///
    /// Note: Structural and mathematical equality agree once a relation is normalized,
    /// but not in general.
    ///
    /// Verified: the result has the same rational solutions (`same_sols`), and its terms are
    /// sorted by variable, without repeats.
    pub fn normalize(&mut self)
        ensures
            same_sols(rel_view(*final(self)), rel_view(*old(self))),
            mons_sorted(final(self).terms@),
    {
        let ghost r0 = rel_view(*self);
        self.combine_terms();
        let ghost r1 = rel_view(*self);
        let ghost t1 = self.terms@;
        self.make_initial_term_positive();
        let ghost r2 = rel_view(*self);
        self.make_integral();
        proof {
            let r3 = rel_view(*self);
            assert forall|val: spec_fn(Var) -> Rat|
                #![trigger rel_holds(val, r3)]
                #![trigger rel_holds(val, r0)]
                val_wf(val) implies rel_holds(val, r3) == rel_holds(val, r0) by {
                assert(rel_holds(val, r3) == rel_holds(val, r2));
                assert(rel_holds(val, r2) == rel_holds(val, r1));
                assert(rel_holds(val, r1) == rel_holds(val, r0));
            }
            assert forall|a: int, b: int| #![trigger self.terms@[a], self.terms@[b]] 0 <= a < b < self.terms@.len() implies var_lt(
                self.terms@[a].var,
                self.terms@[b].var,
            ) by {
                assert(var_lt(t1[a].var, t1[b].var));
            }
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use dashu::Rational;
    use std::collections::HashMap;

    fn vars() -> Vec<Var> {
        let mut vs = Vec::new();
        for id in 0..5 {
            vs.push(Var::real(id));
            vs.push(Var::int(id));
        }
        vs
    }

    /// `var_cmp` is the derived `Ord` of `Var`, which `sort_by_key` used.
    #[test]
    fn var_cmp_is_the_derived_order() {
        for a in vars() {
            for b in vars() {
                assert_eq!(var_cmp(&a, &b), a.cmp(&b), "{a:?} vs {b:?}");
            }
        }
    }

    /// The `HashMap` code `combine_terms_helper` replaced.
    fn combine_with_hash_map(terms: &[Mon<Rational>]) -> Vec<Mon<Rational>> {
        let mut map = HashMap::new();
        for term in terms.iter() {
            map.entry(term.var)
                .and_modify(|c| *c += &term.coeff)
                .or_insert(term.coeff.clone());
        }
        let mut new_terms: Vec<Mon<Rational>> = map
            .iter()
            .filter(|(_, c)| !c.is_zero())
            .map(|(idx, c)| Mon::new(c.clone(), *idx))
            .collect();
        new_terms.sort_by_key(|a| a.var);
        new_terms
    }

    /// `combine_terms_helper` returns the same terms, in the same order, as the `HashMap`
    /// code, on random inputs (with repeats, cancellations and zero coefficients).
    #[test]
    fn combine_matches_hash_map() {
        let vs = vars();
        let mut x: u64 = 11;
        let mut next = || {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            x >> 33
        };
        for _ in 0..500 {
            let len = (next() % 12) as usize;
            let mut terms = Vec::new();
            for _ in 0..len {
                let v = vs[next() as usize % vs.len()];
                let num = (next() % 7) as i64 - 3;
                let den = (next() % 3) as i64 + 1;
                terms.push(Mon::new(Rational::from(num) / Rational::from(den), v));
            }
            assert_eq!(
                combine_terms_helper(&terms),
                combine_with_hash_map(&terms),
                "{terms:?}"
            );
        }
    }
}
