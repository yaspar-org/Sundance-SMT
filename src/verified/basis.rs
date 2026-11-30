// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified basis of the simplex (`arithmetic/lia/lra_solver.rs`): the tableau, which
//! variable owns each row and column, the definitions the rows were derived from, and the
//! solver's variable records (the assignment, the bounds and the owners).
//!
//! **The rows.** Every slack variable the solver adds stands for a linear form: a *definition*
//! `s = Σ aᵢ·xᵢ` (the ghost `defs`, in the order they were added). A tableau row `r` says
//! `x_b = Σ_c T[r][c]·y_c`, where `x_b` is the row's basic variable and `y_c` the column's
//! non-basic one. `Basis::inv` says that every row is a **linear identity implied by the
//! definitions**: it holds under every valuation of the variables that satisfies them
//! (`rows_ok`).
//!
//! **The assignment.** `Basis::inv` also says that the simplex's current `Q_δ` assignment (the
//! `val` of each variable record) **satisfies every row**: both its rational and its
//! infinitesimal parts do (`vals_ok`). The one exception is the time between
//! [`Basis::restore`], which puts back old rows without changing the values, and the next
//! [`Basis::set_non_basic_values`], which recomputes the basic variables; an exec flag
//! (`vals_fresh`) records it, and a conflict asked for in between is an error.
//!
//! Every change keeps both:
//! * [`Basis::from_eqs`] starts from rows that *are* the definitions (`s_r = Σ_c E[r][c]·y_c`)
//!   and computes the basic variables' values from them;
//! * [`Basis::add_col`] adds a non-basic variable, valued `0`, with a zero column;
//! * [`Basis::add_row`] adds a definition `s = Σ aᵢ·xᵢ` and its row, with every basic `xᵢ`
//!   replaced by its own row (`Σ_c T[r][c]·y_c`), which is equal to it under the identities,
//!   and values the slack by the row. Which row or column a variable owns comes from the
//!   solver's `var_to_idx` and the records' owners; `add_row` checks each such hint against its
//!   own vectors;
//! * [`Basis::pivot`] is `Matrix::pivot` (specified entry by entry) followed by the exchange of
//!   the two variables, and every row stays an identity by `lemma_row_replace` (`lemma_pivot_x`
//!   applies it to the definitions' valuations and to the assignment alike);
//! * [`Basis::update`] moves a non-basic variable and every basic variable along its column,
//!   and [`Basis::pivot_and_update`] does so with the step that brings a basic variable to a
//!   target value before pivoting (`lemma_shift_rows`);
//! * [`Basis::restore`] puts back a [`Snapshot`] taken earlier (the unit cube test undoes its
//!   pivots this way), and [`Basis::set_non_basic_values`] / [`Basis::recompute_basics`] value
//!   the basic variables by their rows.
//!
//! The definitions are well founded: every slack is fresh when it is added (its id is not among
//! the ids seen so far, `seen`), so a slack's definition mentions only variables that are not
//! slacks of it or of any later definition (`defs_wf`). A valuation of the other variables
//! therefore extends to the slacks, in the order they were added.
//!
//! **Conflicts.** [`Basis::conflict`] explains a row whose basic variable is outside one of its
//! bounds and cannot be moved back: it cites that bound and, for each non-basic variable of the
//! row, the bound that blocks it, and it checks that the variable is at (or past) that bound.
//! Verified: **the cited bounds are infeasible**, no rational valuation that satisfies the
//! definitions satisfies all of them (`infeasible`). This is the Farkas argument of
//! `sundance_spec::farkas`: under such a valuation the row holds (`rows_ok`), and so it does for
//! the assignment (`vals_ok`), and each term of the row is on the wrong side of its current
//! value. [`crosses_upper`] and [`crosses_lower`] decide the two-bound conflict of a new bound
//! that crosses the opposite one.
//!
//! **Branch-and-bound.** The basis also keeps the open nodes of the integer search of
//! `lia/lira_solver.rs` ([`Branching`]): [`Basis::branch_push`] opens a node on an integer
//! variable `x` with floor bound `k`, [`Basis::branch_install`] puts the bound of its next child
//! in place (`x <= k`, then `x >= k + 1`; a bound that crosses the opposite one prunes the
//! child at once, and a bound no tighter than the existing one is not asserted),
//! [`Basis::branch_leaf`] records the conflict of a child whose relaxation is infeasible,
//! [`Basis::branch_restore`] puts the replaced bound back, and [`Basis::branch_combine`] folds
//! the child's conflict into the node (the argument is in `verified/branch.rs`).
//! Verified: every conflict held is an integer conflict of the bounds of its node, and the
//! conflict [`Basis::branch_combine`] returns for the root is an **integer conflict of the
//! current bounds** (`int_infeasible`), which are again those the search started from. No
//! other bound can change while a node is open (asserting one is an error, and relaxing one
//! closes the search first), and no row or column can be added. The variables have distinct
//! ids, so the bound a branch replaces is the only bound of `x` on that side.
//!
//! **Bound reasons.** Every bound of every record carries a [`Reason`]: the SAT literal whose
//! constraint it came from, together with (ghost) the relation of that constraint; or
//! *permanent*, for a definitional bound, whose relation joins the permanent relations; or
//! *untracked*, which claims nothing (the bounds the solver asserts for itself). The bound trail
//! is kept here too: an entry holds a bound and its reason as they were before a tighter bound
//! replaced them, and backtracking ([`Basis::relax_above`]) puts both back at once. Verified
//! (`rs_ok`): **every bound is justified by its reason**, at the bounds the search started from
//! and in every trail entry: every integer valuation that satisfies the definitions and the
//! reason's relation satisfies the bound (`justifies`). Bounds go in only through
//! [`Basis::assert_rel`] (a relation prepared by [`prepare`] or [`NormRel::exact`], on a
//! variable checked to stand for its terms) and [`Basis::assert_untracked`]. The conflict
//! clauses of the incremental front end are built here, as [`Refutation`]s: the crossing of two
//! bounds ([`Basis::assert_rel`]), a constraint with no integer solution ([`prepare`]), and the
//! last conflict of the simplex or of branch-and-bound ([`Basis::explain`]), which the basis
//! keeps for as long as the bounds are those it was found for. Verified (the type invariant of
//! [`Refutation`]): the clause negates every literal it cites, and the cited literals'
//! relations have no common integer solution that satisfies the definitions and the permanent
//! relations (`refutes`). A conflict resting on an untracked bound is an error, never a clause.
//!
//! [`Basis::def_matches`] lets the slack cache of the incremental front end reuse a slack only
//! for the same linear form: it compares the form with an exec copy of the slack's definition.
//!
//! The fields are private, so the invariant is carried by encapsulation: every `&mut` method
//! keeps it. The only obligation on the (unverified) callers is that a [`Snapshot`] is restored
//! into the basis it was taken from, with no rows or columns added in between (shim obligation
//! S9, `VERIFICATION_PLAN.md`). Only the sparse tableau is verified; the dense one (used by the
//! from-scratch backend's tests) has no invariant, and its operations are the unverified code
//! they replaced.

use crate::arithmetic::lia::bounds::Bounds;
use crate::arithmetic::lia::linear_system::{Constraint, Mon, Rel};
use crate::arithmetic::lia::qdelta::QDelta;
use crate::arithmetic::lia::solver_result::{BoundRef, BoundSide, SolverError, SolverResult};
use crate::arithmetic::lia::tableau::{TableauError, TableauImpl, TableauKind, TableauResult};
use crate::arithmetic::lia::tableau_dense::TableauDense;
use crate::arithmetic::lia::variables::{Owner, Var, VarInfo, VarType};
use crate::utils::FastDeterministicHashSet;
#[cfg(verus_only)]
use crate::verified::branch::*;
#[cfg(verus_only)]
use crate::verified::collections_spec::*;
use crate::verified::dashu_spec::*;
#[cfg(verus_only)]
use crate::verified::linear_rel::*;
#[cfg(verus_only)]
use crate::verified::qdelta::lemma_qdelta_wf;
use crate::verified::sparse::*;
use dashu::integer::IBig;
use dashu::rational::RBig;
use std::cmp::Ordering;
#[cfg(verus_only)]
use sundance_spec::farkas::*;
#[cfg(verus_only)]
use sundance_spec::qdelta::*;
#[cfg(verus_only)]
use sundance_spec::rat::*;
use sundance_spec::rel::RelV;
#[cfg(verus_only)]
use sundance_spec::rel::*;
#[cfg(verus_only)]
use sundance_spec::tableau::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

broadcast use {
    group_collections_axioms,
    vstd::std_specs::hash::group_hash_axioms,
    group_dashu_axioms,
};

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

/// `TableauKind` (`lia/tableau.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExTableauKind(TableauKind);

/// `TableauImpl` (`lia/tableau.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExTableauImpl(TableauImpl);

/// `TableauDense` (`lia/tableau_dense.rs`): opaque; nothing is claimed about it.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTableauDense(TableauDense);

/// `TableauError` (`lia/tableau.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExTableauError(TableauError);

/// `SolverError` (`lia/solver_result.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExSolverError(SolverError);

/// `Owner` (`lia/variables.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExOwner(Owner);

/// `VarInfo` (`lia/variables.rs`): transparent. Any value, bounds and owner make a valid
/// record; what the basis claims about its records is in `Basis::inv`.
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(T)]
pub struct ExVarInfo<T>(VarInfo<T>);

/// `BoundSide` (`lia/solver_result.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExBoundSide(BoundSide);

/// `BoundRef` (`lia/solver_result.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExBoundRef(BoundRef);

// ---------------------------------------------------------------------------
// The meaning of the rows
// ---------------------------------------------------------------------------

/// A definition `s = Σ aᵢ·xᵢ`: the slack and the terms.
pub type Def = (Var, Seq<(Var, sundance_spec::rat::Rat)>);

/// Every definition holds under `val`.
pub open spec fn defs_hold(defs: Seq<Def>, val: spec_fn(Var) -> Rat) -> bool {
    forall|k: int| 0 <= k < defs.len() ==> req(val((#[trigger] defs[k]).0), lsum(val, defs[k].1))
}

/// The value of each variable index under `val`: the value of its variable.
pub open spec fn vx(vars: Seq<Var>, val: spec_fn(Var) -> Rat) -> spec_fn(int) -> real {
    |i: int| rv(val(vars[i]))
}

/// The value of column `c` under the values `x` of the variable indices: the value of its
/// non-basic variable.
pub open spec fn colx(nb: Seq<usize>, x: spec_fn(int) -> real) -> spec_fn(int) -> real {
    |c: int| x(nb[c] as int)
}

/// The value of column `c` under `val`.
pub open spec fn col_vals(nb: Seq<usize>, vars: Seq<Var>, val: spec_fn(Var) -> Rat) -> spec_fn(int) -> real {
    colx(nb, vx(vars, val))
}

/// The coefficients of row `r`.
pub open spec fn row_coefs(m: Matrix, r: int) -> spec_fn(int) -> real {
    |c: int| m.at(r, c)
}

/// Row `r` holds under the values `x` of the variable indices: `x(x_b) = Σ_c T[r][c]·x(y_c)`.
pub open spec fn row_holds_x(m: Matrix, basic: Seq<usize>, nb: Seq<usize>, x: spec_fn(int) -> real, r: int) -> bool {
    x(basic[r] as int) == sumr(row_terms(row_coefs(m, r), colx(nb, x)), m.nc())
}

/// Every row holds under `x`.
pub open spec fn rows_hold_x(m: Matrix, basic: Seq<usize>, nb: Seq<usize>, x: spec_fn(int) -> real) -> bool {
    forall|r: int| 0 <= r < m.nr() ==> #[trigger] row_holds_x(m, basic, nb, x, r)
}

/// Row `r` holds under `val`: `val(x_b) = Σ_c T[r][c]·val(y_c)`.
pub open spec fn row_holds(m: Matrix, basic: Seq<usize>, nb: Seq<usize>, vars: Seq<Var>, val: spec_fn(Var) -> Rat, r: int) -> bool {
    row_holds_x(m, basic, nb, vx(vars, val), r)
}

/// Every row holds under every valuation that satisfies the definitions.
pub open spec fn rows_ok(m: Matrix, basic: Seq<usize>, nb: Seq<usize>, vars: Seq<Var>, defs: Seq<Def>) -> bool {
    forall|val: spec_fn(Var) -> Rat|
        #![trigger defs_hold(defs, val)]
        val_wf(val) && defs_hold(defs, val) ==> forall|r: int|
            0 <= r < m.nr() ==> #[trigger] row_holds(m, basic, nb, vars, val, r)
}

/// The shape: a well-formed matrix, a variable for every row and column.
pub open spec fn shape_ok(m: Matrix, basic: Seq<usize>, nb: Seq<usize>, vars: Seq<Var>) -> bool {
    &&& m.wf()
    &&& basic.len() == m.nr()
    &&& nb.len() == m.nc()
    &&& m.nc() <= usize::MAX
    &&& forall|r: int| 0 <= r < basic.len() ==> (#[trigger] basic[r]) < vars.len()
    &&& forall|c: int| 0 <= c < nb.len() ==> (#[trigger] nb[c]) < vars.len()
}

/// The definitions are well founded: the slacks are distinct, and a definition mentions no
/// slack of itself or of a later definition. Every id is in `seen`.
pub open spec fn defs_wf(defs: Seq<Def>, vars: Seq<Var>, seen: Set<usize>) -> bool {
    &&& forall|k: int| 0 <= k < defs.len() ==> terms_wf((#[trigger] defs[k]).1)
    &&& forall|k: int| 0 <= k < defs.len() ==> seen.contains((#[trigger] defs[k]).0.id)
    &&& forall|k: int, i: int| 0 <= k < defs.len() && 0 <= i < defs[k].1.len() ==> seen.contains((#[trigger] defs[k].1[i]).0.id)
    &&& forall|k1: int, k2: int| 0 <= k1 < k2 < defs.len() ==> (#[trigger] defs[k1]).0 != (#[trigger] defs[k2]).0
    &&& forall|k1: int, k2: int, i: int|
        0 <= k1 <= k2 < defs.len() && 0 <= i < defs[k1].1.len() ==> (#[trigger] defs[k1].1[i]).0 != (#[trigger] defs[k2]).0
    &&& forall|i: int| 0 <= i < vars.len() ==> seen.contains((#[trigger] vars[i]).id)
}

/// The part of `defs_wf` about the definitions alone: well-formed coefficients, distinct slacks,
/// and no definition mentions the slack of itself or of a later definition. A valuation can then
/// be extended by the definitions in order (`verified/valuation.rs`).
pub open spec fn defs_ord(defs: Seq<Def>) -> bool {
    &&& forall|k: int| 0 <= k < defs.len() ==> terms_wf((#[trigger] defs[k]).1)
    &&& forall|k1: int, k2: int| 0 <= k1 < k2 < defs.len() ==> (#[trigger] defs[k1]).0 != (#[trigger] defs[k2]).0
    &&& forall|k1: int, k2: int, i: int|
        0 <= k1 <= k2 < defs.len() && 0 <= i < defs[k1].1.len() ==> (#[trigger] defs[k1].1[i]).0 != (#[trigger] defs[k2]).0
}

/// The term `(x, a)` of an `Int` slack's definition: `a` is an integer, and `x` is an `Int`
/// variable unless `a` is zero.
pub open spec fn term_int(t: (Var, Rat)) -> bool {
    &&& ris_int(t.1)
    &&& t.0.typ == VarType::Int || t.1.num == 0
}

/// The definition of an `Int` slack has integer coefficients over `Int` variables, so every
/// integral valuation that satisfies it gives the slack an integer value.
pub open spec fn def_int(d: Def) -> bool {
    d.0.typ == VarType::Int ==> forall|i: int| 0 <= i < d.1.len() ==> #[trigger] term_int(d.1[i])
}

/// Every definition is `def_int`.
pub open spec fn defs_int(defs: Seq<Def>) -> bool {
    forall|k: int| 0 <= k < defs.len() ==> #[trigger] def_int(defs[k])
}

/// `defs_wf` gives `defs_ord`.
pub proof fn lemma_defs_ord(defs: Seq<Def>, vars: Seq<Var>, seen: Set<usize>)
    requires
        defs_wf(defs, vars, seen),
    ensures
        defs_ord(defs),
{
}

/// `defs_int` holds for a prefix, and for one more `def_int` definition.
pub proof fn lemma_defs_int_push(defs: Seq<Def>, d: Def)
    requires
        defs_int(defs),
        def_int(d),
    ensures
        defs_int(defs.push(d)),
{
    assert forall|k: int| 0 <= k < defs.push(d).len() implies #[trigger] def_int(defs.push(d)[k]) by {
        if k < defs.len() {
            assert(defs.push(d)[k] == defs[k]);
        }
    }
}

/// The definition of row `r` of `from_eqs`: `basic[r] = Σ_c eqs[r][c]·non_basic[c]`.
pub open spec fn eq_def(basic: Seq<Var>, non_basic: Seq<Var>, eqs: Seq<Vec<RBig>>, r: int) -> Def {
    (basic[r], Seq::new(eqs[r]@.len(), |c: int| (non_basic[c], rbig_view(eqs[r]@[c]))))
}

/// Is every row of `from_eqs` `def_int`?
fn eqs_int(basic: &Vec<Var>, non_basic: &Vec<Var>, eqs: &Vec<Vec<RBig>>) -> (r: bool)
    ensures
        r ==> forall|k: int| 0 <= k < basic@.len() ==> #[trigger] def_int(eq_def(basic@, non_basic@, eqs@, k)),
{
    if basic.len() != eqs.len() {
        return false;
    }
    let mut k: usize = 0;
    while k < basic.len()
        invariant
            k <= basic@.len(),
            basic@.len() == eqs@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] def_int(eq_def(basic@, non_basic@, eqs@, j)),
        decreases basic@.len() - k,
    {
        match basic[k].typ {
            VarType::Real => {},
            VarType::Int => {
                let row = &eqs[k];
                if row.len() > non_basic.len() {
                    return false;
                }
                let ghost d = eq_def(basic@, non_basic@, eqs@, k as int);
                let mut c: usize = 0;
                while c < row.len()
                    invariant
                        c <= row@.len(),
                        row@.len() <= non_basic@.len(),
                        k < eqs@.len(),
                        row@ == eqs@[k as int]@,
                        d == eq_def(basic@, non_basic@, eqs@, k as int),
                        forall|j: int| 0 <= j < c ==> #[trigger] term_int(d.1[j]),
                    decreases row@.len() - c,
                {
                    if !coef_int(&non_basic[c], &row[c]) {
                        return false;
                    }
                    proof {
                        assert(d.1[c as int] == (non_basic@[c as int], rbig_view(row@[c as int])));
                    }
                    c = c + 1;
                }
            },
        }
        k = k + 1;
    }
    true
}

/// Is `slack = Σ terms` `def_int`? (Checked when a definition is added.)
fn mons_int(slack: &Var, terms: &Vec<Mon<RBig>>) -> (r: bool)
    ensures
        r ==> def_int((*slack, mons_view(terms@))),
{
    match slack.typ {
        VarType::Real => {
            return true;
        },
        VarType::Int => {},
    }
    let mut i: usize = 0;
    while i < terms.len()
        invariant
            i <= terms@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] term_int(mon_view(terms@[j])),
        decreases terms@.len() - i,
    {
        if !coef_int(&terms[i].var, &terms[i].coeff) {
            return false;
        }
        i = i + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < mons_view(terms@).len() implies #[trigger] term_int(mons_view(terms@)[j]) by {
            assert(mons_view(terms@)[j] == mon_view(terms@[j]));
        }
    }
    true
}

/// Is the term `a·x` of an `Int` slack's definition `term_int`?
fn coef_int(x: &Var, a: &RBig) -> (r: bool)
    ensures
        r ==> term_int((*x, rbig_view(*a))),
{
    if !rbig_is_int(a) {
        return false;
    }
    proof {
        let v = rbig_view(*a);
        assert(v.num % 1 == 0);
    }
    match x.typ {
        VarType::Int => true,
        VarType::Real => rbig_is_zero(a),
    }
}

/// `a` and `b` have the same variables and coefficients of equal value.
pub open spec fn terms_req(a: Seq<(Var, Rat)>, b: Seq<(Var, Rat)>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).0 == b[i].0 && req(a[i].1, b[i].1)
}

/// No variable index owns two rows, two columns, or a row and a column.
pub open spec fn owners_distinct(basic: Seq<usize>, nb: Seq<usize>) -> bool {
    &&& forall|r1: int, r2: int|
        0 <= r1 < basic.len() && 0 <= r2 < basic.len() && r1 != r2 ==> #[trigger] basic[r1] != #[trigger] basic[r2]
    &&& forall|c1: int, c2: int| 0 <= c1 < nb.len() && 0 <= c2 < nb.len() && c1 != c2 ==> #[trigger] nb[c1] != #[trigger] nb[c2]
    &&& forall|r: int, c: int| 0 <= r < basic.len() && 0 <= c < nb.len() ==> #[trigger] basic[r] != #[trigger] nb[c]
}

/// The `Q_δ` value `x` satisfies the `side` bound of `b` (an absent bound is satisfied).
pub open spec fn bound_sat(b: Bounds<QDelta>, side: BoundSide, x: QD) -> bool {
    match side {
        BoundSide::Lower => b.lower is Some ==> qle(b.lower->Some_0@, x),
        BoundSide::Upper => b.upper is Some ==> qle(x, b.upper->Some_0@),
    }
}

// ---------------------------------------------------------------------------
// Rows under values of the variable indices
// ---------------------------------------------------------------------------

/// Rows that hold under `x` hold under any `y` that agrees with `x` on the variable indices.
pub proof fn lemma_rows_hold_ext(m: Matrix, basic: Seq<usize>, nb: Seq<usize>, n: int, x: spec_fn(int) -> real, y: spec_fn(int) -> real)
    requires
        rows_hold_x(m, basic, nb, x),
        basic.len() == m.nr(),
        nb.len() == m.nc(),
        forall|r: int| 0 <= r < basic.len() ==> (#[trigger] basic[r]) < n,
        forall|c: int| 0 <= c < nb.len() ==> (#[trigger] nb[c]) < n,
        forall|i: int| 0 <= i < n ==> #[trigger] x(i) == y(i),
    ensures
        rows_hold_x(m, basic, nb, y),
{
    assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds_x(m, basic, nb, y, r) by {
        assert(row_holds_x(m, basic, nb, x, r));
        let (fx, fy) = (row_terms(row_coefs(m, r), colx(nb, x)), row_terms(row_coefs(m, r), colx(nb, y)));
        assert forall|c: int| 0 <= c < m.nc() implies #[trigger] fx(c) == fy(c) by {
            assert(nb[c] < n);
            assert(x(nb[c] as int) == y(nb[c] as int));
        }
        lemma_sumr_ext(fx, fy, m.nc());
        assert(basic[r] < n);
        assert(x(basic[r] as int) == y(basic[r] as int));
    }
}

/// **Shifting a column.** Moving the non-basic variable of `col` by `d`, and the basic variable
/// of every row `r` by `T[r][col]·d`, keeps every row.
pub proof fn lemma_shift_rows(m: Matrix, basic: Seq<usize>, nb: Seq<usize>, x0: spec_fn(int) -> real, x1: spec_fn(int) -> real, col: int, d: real)
    requires
        rows_hold_x(m, basic, nb, x0),
        basic.len() == m.nr(),
        nb.len() == m.nc(),
        0 <= col < m.nc(),
        x1(nb[col] as int) == x0(nb[col] as int) + d,
        forall|c: int| 0 <= c < m.nc() && c != col ==> x1(#[trigger] nb[c] as int) == x0(nb[c] as int),
        forall|r: int| 0 <= r < m.nr() ==> x1(#[trigger] basic[r] as int) == x0(basic[r] as int) + m.at(r, col) * d,
    ensures
        rows_hold_x(m, basic, nb, x1),
{
    assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds_x(m, basic, nb, x1, r) by {
        assert(row_holds_x(m, basic, nb, x0, r));
        let f0 = row_terms(row_coefs(m, r), colx(nb, x0));
        let f1 = row_terms(row_coefs(m, r), colx(nb, x1));
        assert forall|c: int| 0 <= c < m.nc() && c != col implies #[trigger] f0(c) == f1(c) by {
            assert(x1(nb[c] as int) == x0(nb[c] as int));
        }
        lemma_sumr_update(f0, f1, col, m.nc());
        let (a, v) = (m.at(r, col), x0(nb[col] as int));
        assert(a * (v + d) == a * v + a * d) by (nonlinear_arith);
        assert(x1(basic[r] as int) == x0(basic[r] as int) + m.at(r, col) * d);
    }
}

/// **The rows after a pivot.** If every row of `m0` (owned by `basic0` and `nb0`) holds under
/// `x`, so does every row of the pivoted matrix `m`, with the basic variable of `row` and the
/// non-basic variable of `col` exchanged (`lemma_row_replace`, row by row).
pub proof fn lemma_pivot_x(
    m0: Matrix,
    m: Matrix,
    basic0: Seq<usize>,
    nb0: Seq<usize>,
    basic: Seq<usize>,
    nb: Seq<usize>,
    row: int,
    col: int,
    x: spec_fn(int) -> real,
)
    requires
        0 <= row < m0.nr(),
        0 <= col < m0.nc(),
        m0.at(row, col) != 0real,
        m.nr() == m0.nr(),
        m.nc() == m0.nc(),
        forall|i: int, j: int| 0 <= i < m0.nr() && 0 <= j < m0.nc() ==> #[trigger] m.at(i, j) == pivot_at(m0.ats(), row, col, i, j),
        basic0.len() == m0.nr(),
        nb0.len() == m0.nc(),
        basic == basic0.update(row, nb0[col]),
        nb == nb0.update(col, basic0[row]),
        rows_hold_x(m0, basic0, nb0, x),
    ensures
        rows_hold_x(m, basic, nb, x),
{
    let a = m0.ats();
    let n = m0.nc();
    let ac = a(row, col);
    let ia = 1real / ac;
    assert(ia * ac == 1real) by (nonlinear_arith)
        requires
            ac != 0real,
            ia == 1real / ac,
    ;
    let v = colx(nb0, x);
    let v2 = colx(nb, x);
    let ar = row_coefs(m0, row);
    assert(row_holds_x(m0, basic0, nb0, x, row));
    let xr = x(basic0[row] as int);
    assert(v2(col) == xr);
    assert forall|c: int| 0 <= c < n && c != col implies #[trigger] v2(c) == v(c) by {
        assert(nb[c] == nb0[c]);
    }
    assert forall|i: int| 0 <= i < m.nr() implies #[trigger] row_holds_x(m, basic, nb, x, i) by {
        let d2 = row_coefs(m, i);
        if i == row {
            let e = unit(col);
            assert(d2(col) == ia);
            assert forall|c: int| 0 <= c < n && c != col implies #[trigger] d2(c) == e(c) - ar(c) * ia by {
                assert(m.at(i, c) == pivot_at(a, row, col, i, c));
            }
            lemma_row_replace(ar, e, d2, v, v2, n, col, xr, ia);
            lemma_unit_row(v, col, n);
            assert(basic[row] == nb0[col]);
        } else {
            let d = row_coefs(m0, i);
            let t = a(i, col) * ia;
            let ai = a(i, col);
            assert(t * ac == ai) by (nonlinear_arith)
                requires
                    t == ai * ia,
                    ia * ac == 1real,
            ;
            assert(d2(col) == t);
            assert forall|c: int| 0 <= c < n && c != col implies #[trigger] d2(c) == d(c) - ar(c) * t by {
                assert(m.at(i, c) == pivot_at(a, row, col, i, c));
            }
            lemma_row_replace(ar, d, d2, v, v2, n, col, xr, t);
            assert(row_holds_x(m0, basic0, nb0, x, i));
            assert(basic[i] == basic0[i]);
        }
    }
}

/// **Adding a column** with zero entries: rows that held under `x0` hold under any `x1` that
/// agrees with `x0` on the indices below `n`, which include every old owner.
pub proof fn lemma_add_col_x(
    m0: Matrix,
    m: Matrix,
    basic: Seq<usize>,
    nb0: Seq<usize>,
    nb: Seq<usize>,
    n: int,
    x0: spec_fn(int) -> real,
    x1: spec_fn(int) -> real,
)
    requires
        m0.wf(),
        rows_hold_x(m0, basic, nb0, x0),
        m.nr() == m0.nr(),
        m.nc() == m0.nc() + 1,
        forall|i: int, j: int| #[trigger] m.at(i, j) == m0.at(i, j),
        basic.len() == m0.nr(),
        nb0.len() == m0.nc(),
        nb.len() == nb0.len() + 1,
        forall|c: int| 0 <= c < nb0.len() ==> nb[c] == #[trigger] nb0[c],
        forall|r: int| 0 <= r < basic.len() ==> (#[trigger] basic[r]) < n,
        forall|c: int| 0 <= c < nb0.len() ==> (#[trigger] nb0[c]) < n,
        forall|i: int| 0 <= i < n ==> #[trigger] x0(i) == x1(i),
    ensures
        rows_hold_x(m, basic, nb, x1),
{
    let n0 = m0.nc();
    assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds_x(m, basic, nb, x1, r) by {
        assert(row_holds_x(m0, basic, nb0, x0, r));
        let f0 = row_terms(row_coefs(m0, r), colx(nb0, x0));
        let f = row_terms(row_coefs(m, r), colx(nb, x1));
        assert forall|c: int| 0 <= c < n0 implies #[trigger] f(c) == f0(c) by {
            assert(nb[c] == nb0[c]);
            assert(nb0[c] < n);
            assert(x0(nb0[c] as int) == x1(nb0[c] as int));
        }
        lemma_sumr_ext(f, f0, n0);
        m0.lemma_at_out(r, n0);
        let v = colx(nb, x1)(n0);
        assert(0real * v == 0real) by (nonlinear_arith);
        lemma_sumr_zero_last(f, n0);
        assert(basic[r] < n);
        assert(x0(basic[r] as int) == x1(basic[r] as int));
    }
}

/// The coefficients of a dense row, as reals.
pub open spec fn rbvs(row: Seq<RBig>) -> spec_fn(int) -> real {
    |c: int| rbv(row[c])
}

/// The rational parts of the values of variable records, as reals.
pub open spec fn vrs(vs: Seq<VarInfo<QDelta>>) -> spec_fn(int) -> real {
    |i: int| rv(vs[i].val@.rat)
}

/// The infinitesimal parts of the values of variable records, as reals.
pub open spec fn vis(vs: Seq<VarInfo<QDelta>>) -> spec_fn(int) -> real {
    |i: int| rv(vs[i].val@.inf)
}

/// **Adding a row** `coef` owned by the new index `n0`: the old rows still hold under any `x1`
/// that agrees with `x0` below `n0`, and so does the new one if `x1(n0)` is its value.
pub proof fn lemma_add_row_x(
    m0: Matrix,
    m: Matrix,
    basic0: Seq<usize>,
    basic: Seq<usize>,
    nb: Seq<usize>,
    n0: int,
    x0: spec_fn(int) -> real,
    x1: spec_fn(int) -> real,
    coef: spec_fn(int) -> real,
)
    requires
        rows_hold_x(m0, basic0, nb, x0),
        m.nr() == m0.nr() + 1,
        m.nc() == m0.nc(),
        forall|i: int, j: int| 0 <= i < m0.nr() ==> #[trigger] m.at(i, j) == m0.at(i, j),
        forall|j: int| 0 <= j < m0.nc() ==> #[trigger] m.at(m0.nr(), j) == coef(j),
        basic0.len() == m0.nr(),
        nb.len() == m0.nc(),
        basic == basic0.push(n0 as usize),
        forall|r: int| 0 <= r < basic0.len() ==> (#[trigger] basic0[r]) < n0,
        forall|c: int| 0 <= c < nb.len() ==> (#[trigger] nb[c]) < n0,
        forall|i: int| 0 <= i < n0 ==> #[trigger] x0(i) == x1(i),
        x1(n0) == sumr(row_terms(coef, colx(nb, x0)), m0.nc()),
        0 <= n0 <= usize::MAX,
    ensures
        rows_hold_x(m, basic, nb, x1),
{
    let nc = m0.nc();
    assert forall|c: int| 0 <= c < nc implies #[trigger] colx(nb, x0)(c) == colx(nb, x1)(c) by {
        assert(nb[c] < n0);
        assert(x0(nb[c] as int) == x1(nb[c] as int));
    }
    assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds_x(m, basic, nb, x1, r) by {
        let f1 = row_terms(row_coefs(m, r), colx(nb, x1));
        if r < m0.nr() {
            assert(row_holds_x(m0, basic0, nb, x0, r));
            let f0 = row_terms(row_coefs(m0, r), colx(nb, x0));
            assert forall|c: int| 0 <= c < nc implies #[trigger] f1(c) == f0(c) by {}
            lemma_sumr_ext(f1, f0, nc);
            assert(basic[r] == basic0[r]);
            assert(basic0[r] < n0);
            assert(x0(basic0[r] as int) == x1(basic0[r] as int));
        } else {
            let f0 = row_terms(coef, colx(nb, x0));
            assert forall|c: int| 0 <= c < nc implies #[trigger] f1(c) == f0(c) by {}
            lemma_sumr_ext(f1, f0, nc);
            assert(basic[r] == n0 as usize);
        }
    }
}

/// `Σ_c row[c]·v(nb[c])` under the values of `variables`.
fn dot_row(row: &Vec<RBig>, nb: &Vec<usize>, variables: &Vec<VarInfo<QDelta>>) -> (beta: QDelta)
    requires
        row@.len() == nb@.len(),
        forall|c: int| 0 <= c < nb@.len() ==> (#[trigger] nb@[c]) < variables@.len(),
    ensures
        rv(beta@.rat) == sumr(row_terms(rbvs(row@), colx(nb@, vrs(variables@))), nb@.len() as int),
        rv(beta@.inf) == sumr(row_terms(rbvs(row@), colx(nb@, vis(variables@))), nb@.len() as int),
{
    let ghost fr = row_terms(rbvs(row@), colx(nb@, vrs(variables@)));
    let ghost fi = row_terms(rbvs(row@), colx(nb@, vis(variables@)));
    let mut beta = QDelta::zero_value();
    proof {
        lemma_qd_parts(beta@, qzero(), qzero(), rzero());
        lemma_rv_int(0);
    }
    let mut c: usize = 0;
    while c < row.len()
        invariant
            c <= row@.len(),
            row@.len() == nb@.len(),
            forall|c: int| 0 <= c < nb@.len() ==> (#[trigger] nb@[c]) < variables@.len(),
            fr == row_terms(rbvs(row@), colx(nb@, vrs(variables@))),
            fi == row_terms(rbvs(row@), colx(nb@, vis(variables@))),
            rv(beta@.rat) == sumr(fr, c as int),
            rv(beta@.inf) == sumr(fi, c as int),
        decreases row@.len() - c,
    {
        let ghost b0 = beta@;
        let v = &variables[nb[c]].val;
        let ghost (vr, vi, a) = (rv(v@.rat), rv(v@.inf), rbv(row@[c as int]));
        if !rbig_is_zero(&row[c]) {
            let t = v.scaled(&row[c]);
            beta.add_in_place(&t);
            proof {
                lemma_qdelta_wf(*v);
                lemma_qd_parts(t@, v@, v@, rbig_view(row@[c as int]));
                lemma_qd_parts(beta@, b0, t@, rzero());
                assert(vr * a == a * vr && vi * a == a * vi) by (nonlinear_arith);
            }
        } else {
            proof {
                lemma_rbv_ops(row@[c as int], row@[c as int], row@[c as int]);
                assert(a * vr == 0real && a * vi == 0real) by (nonlinear_arith)
                    requires
                        a == 0real,
                ;
            }
        }
        c = c + 1;
    }
    beta
}

/// Rows hold in a matrix with the same entries.
pub proof fn lemma_rows_same_tab(m0: Matrix, m: Matrix, basic: Seq<usize>, nb: Seq<usize>, x: spec_fn(int) -> real)
    requires
        rows_hold_x(m0, basic, nb, x),
        m.same(&m0),
    ensures
        rows_hold_x(m, basic, nb, x),
{
    assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds_x(m, basic, nb, x, r) by {
        assert(row_holds_x(m0, basic, nb, x, r));
        lemma_sumr_ext(row_terms(row_coefs(m, r), colx(nb, x)), row_terms(row_coefs(m0, r), colx(nb, x)), m.nc());
    }
}

/// The parts of `Q_δ` results, as reals.
pub proof fn lemma_qd_parts(r: QD, x: QD, y: QD, k: Rat)
    requires
        x.wf(),
        y.wf(),
        k.wf(),
        r.wf(),
    ensures
        qeq(r, qadd(x, y)) ==> rv(r.rat) == rv(x.rat) + rv(y.rat) && rv(r.inf) == rv(x.inf) + rv(y.inf),
        qeq(r, qsub(x, y)) ==> rv(r.rat) == rv(x.rat) - rv(y.rat) && rv(r.inf) == rv(x.inf) - rv(y.inf),
        qeq(r, qscale(x, k)) ==> rv(r.rat) == rv(x.rat) * rv(k) && rv(r.inf) == rv(x.inf) * rv(k),
        qeq(r, x) ==> rv(r.rat) == rv(x.rat) && rv(r.inf) == rv(x.inf),
{
    lemma_rat_ops_wf(x.rat, y.rat);
    lemma_rat_ops_wf(x.inf, y.inf);
    lemma_rat_ops_wf(x.rat, k);
    lemma_rat_ops_wf(x.inf, k);
    lemma_rv_ops(x.rat, y.rat);
    lemma_rv_ops(x.inf, y.inf);
    lemma_rv_ops(x.rat, k);
    lemma_rv_ops(x.inf, k);
    lemma_rv_req(r.rat, radd(x.rat, y.rat));
    lemma_rv_req(r.inf, radd(x.inf, y.inf));
    lemma_rv_req(r.rat, rsub(x.rat, y.rat));
    lemma_rv_req(r.inf, rsub(x.inf, y.inf));
    lemma_rv_req(r.rat, rmul(x.rat, k));
    lemma_rv_req(r.inf, rmul(x.inf, k));
    lemma_rv_req(r.rat, x.rat);
    lemma_rv_req(r.inf, x.inf);
}

// ---------------------------------------------------------------------------
// Small helpers
// ---------------------------------------------------------------------------

/// `a == b` on variables.
pub fn var_eq(a: Var, b: Var) -> (r: bool)
    ensures
        r == (a == b),
{
    a.id == b.id && match (a.typ, b.typ) {
        (VarType::Real, VarType::Real) => true,
        (VarType::Int, VarType::Int) => true,
        _ => false,
    }
}

/// A copy of an owner.
fn owner_copy(o: &Owner) -> (r: Owner)
    ensures
        r == *o,
{
    match o {
        Owner::Basic(r) => Owner::Basic(*r),
        Owner::NonBasic(c) => Owner::NonBasic(*c),
    }
}

#[verifier::external_body]
pub(crate) fn solver_error(msg: &str) -> SolverError {
    SolverError(msg.to_string())
}

#[verifier::external_body]
fn solver_error_of(e: TableauError) -> SolverError {
    SolverError::from(e)
}

#[verifier::external_body]
fn tableau_error(e: SparseError) -> TableauError {
    TableauError(e.0)
}

#[verifier::external_body]
fn dense_error(msg: &str) -> TableauError {
    TableauError(msg.to_string())
}

/// The dense tableau's pivot (no claim).
#[verifier::external_body]
fn dense_pivot(t: &mut TableauDense, row: usize, col: usize) -> TableauResult<()> {
    crate::arithmetic::lia::tableau::Tableau::pivot(t, row, col)
}

/// A copy of a dense tableau (no claim).
#[verifier::external_body]
fn dense_clone(t: &TableauDense) -> TableauDense {
    t.clone()
}

/// A dense tableau with the given rows (no claim).
#[verifier::external_body]
fn dense_from_eqs(nrows: usize, ncols: usize, equations: &Vec<Vec<RBig>>) -> SolverResult<TableauImpl> {
    let mut tuples = Vec::new();
    for (r, row) in equations.iter().enumerate() {
        for (c, val) in row.iter().enumerate() {
            if !val.is_zero() {
                tuples.push((r, c, val.clone()));
            }
        }
    }
    Ok(TableauImpl::new(TableauKind::Dense, nrows, ncols, tuples)?)
}

/// A copy of the terms of a relation.
pub fn copy_terms(terms: &Vec<Mon<RBig>>) -> (r: Vec<Mon<RBig>>)
    ensures
        mons_view(r@) == mons_view(terms@),
{
    let mut out: Vec<Mon<RBig>> = Vec::new();
    let mut i: usize = 0;
    while i < terms.len()
        invariant
            i <= terms@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> mon_view(#[trigger] out@[k]) == mon_view(terms@[k]),
        decreases terms@.len() - i,
    {
        out.push(Mon { var: terms[i].var, coeff: rbig_clone(&terms[i].coeff) });
        i = i + 1;
    }
    proof {
        assert(mons_view(out@) =~= mons_view(terms@));
    }
    out
}

/// Terms with the same variables and equal coefficients have the same value.
pub proof fn lemma_lsum_terms_req(val: spec_fn(Var) -> Rat, a: Seq<(Var, Rat)>, b: Seq<(Var, Rat)>)
    requires
        val_wf(val),
        terms_wf(a),
        terms_wf(b),
        terms_req(a, b),
    ensures
        req(lsum(val, a), lsum(val, b)),
{
    lemma_lsum_rv(val, a);
    lemma_lsum_rv(val, b);
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] lsum_terms(val, a)(i) == lsum_terms(val, b)(i) by {
        assert(a[i].1.wf() && b[i].1.wf());
        lemma_rv_req(a[i].1, b[i].1);
    }
    lemma_sumr_ext(lsum_terms(val, a), lsum_terms(val, b), a.len() as int);
    lemma_lsum_wf(val, a);
    lemma_lsum_wf(val, b);
    lemma_rv_req(lsum(val, a), lsum(val, b));
}

/// The value of a row of a dense tableau under the current assignment (no claim).
#[verifier::external_body]
fn dense_row_value(t: &TableauImpl, nb: &Vec<usize>, variables: &Vec<VarInfo<QDelta>>, row: usize) -> QDelta {
    let mut rhs = QDelta::ZERO;
    for (col, coeff) in t.row_entries(row) {
        rhs += &variables[nb[col]].val * coeff;
    }
    rhs
}

/// Shift the basic variables of a dense tableau along `col` by `adj` (no claim).
#[verifier::external_body]
fn dense_shift_col(t: &TableauImpl, basic: &Vec<usize>, variables: &mut Vec<VarInfo<QDelta>>, col: usize, adj: &QDelta, skip: usize) {
    for (row, a) in t.col_entries(col) {
        if row != skip {
            let basic_idx = basic[row];
            let new_val = &variables[basic_idx].val + &(adj * a);
            variables[basic_idx].val = new_val;
        }
    }
}

/// The coefficient `(row, col)` of a dense tableau (no claim).
#[verifier::external_body]
fn dense_coef(t: &TableauImpl, row: usize, col: usize) -> Option<RBig> {
    crate::arithmetic::lia::tableau::Tableau::get(t, row, col).ok().cloned()
}

/// The conflict of a dense tableau's row, computed as before verification (no claim).
#[verifier::external_body]
fn dense_conflict(t: &TableauImpl, nb: &Vec<usize>, variables: &Vec<VarInfo<QDelta>>, row: usize, below_lower: bool) -> Vec<BoundRef> {
    let mut out = Vec::new();
    for (col, a) in t.row_entries(row) {
        let v = variables[nb[col]].var;
        out.push(if (a > &RBig::ZERO) == below_lower { BoundRef::upper(v) } else { BoundRef::lower(v) });
    }
    out
}

// ---------------------------------------------------------------------------
// Crossing bounds
// ---------------------------------------------------------------------------

/// A new lower bound `l` crosses the upper bound of `b` (`Bounds::above_upper`: `U < l`).
/// Verified: then no value is both at least `l` and at most `U`, so the two bounds are a
/// conflict on their own.
pub fn crosses_upper(b: &Bounds<QDelta>, l: &QDelta) -> (r: bool)
    ensures
        r ==> b.upper is Some && forall|x: QD| x.wf() ==> !(qle(l@, x) && #[trigger] qle(x, b.upper->Some_0@)),
{
    match &b.upper {
        Some(u) => {
            let r = matches!(u.compare(l), std::cmp::Ordering::Less);
            proof {
                if r {
                    lemma_qdelta_wf(*u);
                    lemma_qdelta_wf(*l);
                    assert forall|x: QD| x.wf() implies !(qle(l@, x) && #[trigger] qle(x, u@)) by {
                        if qle(l@, x) && qle(x, u@) {
                            lemma_qle_trans(l@, x, u@);
                            lemma_qle_total(u@, l@);
                        }
                    }
                }
            }
            r
        },
        None => false,
    }
}

/// A new upper bound `u` crosses the lower bound of `b` (`Bounds::below_lower`: `u < L`).
/// Verified: then no value is both at least `L` and at most `u`.
pub fn crosses_lower(b: &Bounds<QDelta>, u: &QDelta) -> (r: bool)
    ensures
        r ==> b.lower is Some && forall|x: QD| x.wf() ==> !(#[trigger] qle(b.lower->Some_0@, x) && qle(x, u@)),
{
    match &b.lower {
        Some(l) => {
            let r = matches!(u.compare(l), std::cmp::Ordering::Less);
            proof {
                if r {
                    lemma_qdelta_wf(*u);
                    lemma_qdelta_wf(*l);
                    assert forall|x: QD| x.wf() implies !(#[trigger] qle(l@, x) && qle(x, u@)) by {
                        if qle(l@, x) && qle(x, u@) {
                            lemma_qle_trans(l@, x, u@);
                            lemma_qle_total(u@, l@);
                        }
                    }
                }
            }
            r
        },
        None => false,
    }
}

// ---------------------------------------------------------------------------
// Sums over the entries of a sparse line
// ---------------------------------------------------------------------------

/// Some entry among the first `n` of `all` has index `c`.
pub open spec fn seen_in(all: Seq<(&usize, &RBig)>, n: int, c: int) -> bool {
    exists|q: int| 0 <= q < n && *all[q].0 == c
}

/// `f` on the indices among the first `n` entries of `all`, `0` elsewhere.
pub open spec fn part(f: spec_fn(int) -> real, all: Seq<(&usize, &RBig)>, n: int) -> spec_fn(int) -> real {
    |c: int| if seen_in(all, n, c) { f(c) } else { 0real }
}

/// The iteration of a line `m`: `all` lists its entries once each.
pub open spec fn lists(all: Seq<(&usize, &RBig)>, m: Map<usize, RBig>) -> bool {
    &&& all.len() == m.dom().len()
    &&& forall|q: int| 0 <= q < all.len() ==> m.contains_key(*(#[trigger] all[q]).0) && m[*all[q].0] == *all[q].1
    &&& forall|k: usize| #[trigger] m.contains_key(k) ==> all.contains((&k, &m[k]))
    &&& all.no_duplicates()
}

/// The entries of a line have distinct indices.
pub proof fn lemma_lists_distinct(all: Seq<(&usize, &RBig)>, m: Map<usize, RBig>, q1: int, q2: int)
    requires
        lists(all, m),
        0 <= q1 < all.len(),
        0 <= q2 < all.len(),
        *all[q1].0 == *all[q2].0,
    ensures
        q1 == q2,
{
    assert(m[*all[q1].0] == *all[q1].1);
    assert(m[*all[q2].0] == *all[q2].1);
    assert(all[q1] == all[q2]);
}

/// Every key of the line is the index of some entry.
pub proof fn lemma_lists_key(all: Seq<(&usize, &RBig)>, m: Map<usize, RBig>, k: usize)
    requires
        lists(all, m),
        m.contains_key(k),
    ensures
        seen_in(all, all.len() as int, k as int),
        exists|q: int| 0 <= q < all.len() && *all[q].0 == k && *all[q].1 == m[k],
{
    assert(all.contains((&k, &m[k])));
    let q = choose|q: int| 0 <= q < all.len() && all[q] == (&k, &m[k]);
    assert(*all[q].0 == k);
}

/// One more entry adds its term to the partial sum.
pub proof fn lemma_part_step(f: spec_fn(int) -> real, all: Seq<(&usize, &RBig)>, m: Map<usize, RBig>, n: int, nc: int)
    requires
        lists(all, m),
        0 <= n < all.len(),
        0 <= *all[n].0 < nc,
    ensures
        sumr(part(f, all, n + 1), nc) == sumr(part(f, all, n), nc) + f(*all[n].0 as int),
{
    let k = *all[n].0 as int;
    let (g0, g1) = (part(f, all, n), part(f, all, n + 1));
    assert(!seen_in(all, n, k)) by {
        if seen_in(all, n, k) {
            let q = choose|q: int| 0 <= q < n && *all[q].0 == k;
            lemma_lists_distinct(all, m, q, n);
        }
    }
    assert(seen_in(all, n + 1, k));
    assert forall|c: int| 0 <= c < nc && c != k implies #[trigger] g0(c) == g1(c) by {
        assert(seen_in(all, n + 1, c) == seen_in(all, n, c)) by {
            if seen_in(all, n + 1, c) {
                let q = choose|q: int| 0 <= q < n + 1 && *all[q].0 == c;
                assert(q != n);
            }
        }
    }
    lemma_sumr_update(g0, g1, k, nc);
}

/// With every entry seen, the partial sum of a function that is zero off the line's keys is the
/// whole sum.
pub proof fn lemma_part_full(f: spec_fn(int) -> real, all: Seq<(&usize, &RBig)>, m: Map<usize, RBig>, nc: int)
    requires
        lists(all, m),
        nc <= usize::MAX + 1,
        forall|c: int| 0 <= c < nc && !m.contains_key(c as usize) ==> #[trigger] f(c) == 0real,
    ensures
        sumr(part(f, all, all.len() as int), nc) == sumr(f, nc),
{
    let g = part(f, all, all.len() as int);
    assert forall|c: int| 0 <= c < nc implies #[trigger] g(c) == f(c) by {
        if m.contains_key(c as usize) {
            lemma_lists_key(all, m, c as usize);
        }
    }
    lemma_sumr_ext(g, f, nc);
}

/// Nothing seen: the partial sum is zero.
pub proof fn lemma_part_zero(f: spec_fn(int) -> real, all: Seq<(&usize, &RBig)>, nc: int)
    ensures
        sumr(part(f, all, 0), nc) == 0real,
{
    assert forall|c: int| 0 <= c < nc implies #[trigger] part(f, all, 0)(c) == 0real by {}
    lemma_sumr_zeros(part(f, all, 0), nc);
}

// ---------------------------------------------------------------------------
// Snapshots
// ---------------------------------------------------------------------------

/// A copy of the rows of a [`Basis`] and their owners ([`Basis::snapshot`]), with the variables
/// and definitions they were valid for.
pub struct Snapshot {
    tableau: TableauImpl,
    basic: Vec<usize>,
    non_basic: Vec<usize>,
    /// The owner recorded in each variable.
    owners: Vec<Owner>,
    vars: Ghost<Seq<Var>>,
    defs: Ghost<Seq<Def>>,
}

impl Snapshot {
    pub closed spec fn tab(&self) -> Matrix {
        match self.tableau {
            TableauImpl::Sparse(t) => t.matrix,
            TableauImpl::Dense(_) => arbitrary(),
        }
    }

    pub closed spec fn vars_g(&self) -> Seq<Var> {
        self.vars@
    }

    pub closed spec fn defs_g(&self) -> Seq<Def> {
        self.defs@
    }

    /// The rows were identities implied by the definitions, over the variables.
    pub closed spec fn valid(&self) -> bool {
        &&& self.tableau is Sparse
        &&& shape_ok(self.tab(), self.basic@, self.non_basic@, self.vars@)
        &&& owners_distinct(self.basic@, self.non_basic@)
        &&& rows_ok(self.tab(), self.basic@, self.non_basic@, self.vars@, self.defs@)
    }

    /// Read access to the saved tableau.
    pub fn tableau(&self) -> &TableauImpl {
        &self.tableau
    }

    /// The saved basic variables: row -> variable index.
    pub fn basic(&self) -> &Vec<usize> {
        &self.basic
    }

    /// The saved non-basic variables: column -> variable index.
    pub fn non_basic(&self) -> &Vec<usize> {
        &self.non_basic
    }
}

// ---------------------------------------------------------------------------
// The basis
// ---------------------------------------------------------------------------

/// One node of a branch-and-bound search on the integer variable of record `idx`: its floor
/// child bounds the variable by `x <= k`, its ceil child by `x >= k + 1`.
pub struct BranchNode {
    /// The record of the branch variable `x`.
    idx: usize,
    /// The floor bound.
    k: IBig,
    /// The current (or next) child is the ceil child.
    ceil: bool,
    /// A child is current: its bound was decided and the child is not yet combined.
    cur: bool,
    /// The current child's bounds are the node's with the child's side of `x` replaced by the
    /// branch bound (otherwise they are the node's: the existing bound was already as tight).
    owned: bool,
    /// The branch bound is in `x`'s record; `saved` holds the bound it replaced.
    installed: bool,
    saved: Option<QDelta>,
    /// The floor child's conflict, once the ceil child is next.
    floor_conflict: Vec<BoundRef>,
    /// The node's bounds, the current child's, and the floor child's.
    node: Ghost<Seq<Bounds<QDelta>>>,
    child: Ghost<Seq<Bounds<QDelta>>>,
    floor: Ghost<Seq<Bounds<QDelta>>>,
}

/// The state of a branch-and-bound search: the open nodes, root first, and the conflict of the
/// top node's current child once it is known.
pub struct Branching {
    nodes: Vec<BranchNode>,
    pending: Option<Vec<BoundRef>>,
}

impl Branching {
    /// No search.
    /// The number of open nodes.
    pub closed spec fn len(&self) -> int {
        self.nodes@.len() as int
    }

    pub closed spec fn idle(&self) -> bool {
        self.nodes@.len() == 0 && self.pending is None
    }

    pub fn empty() -> (r: Branching)
        ensures
            r.idle(),
    {
        Branching { nodes: Vec::new(), pending: None }
    }
}

/// What [`Basis::branch_combine`] did with the top node.
pub enum BranchNext {
    /// The floor child was pruned by a conflict citing its branch bound: the ceil child is next.
    Ceil,
    /// The node is pruned and closed, and its conflict is now its parent's current child's.
    Up,
    /// The root is pruned and closed: the conflict of the bounds the search started from.
    Root(Vec<BoundRef>),
}

/// The bounds of the variable records `vs`.
pub open spec fn bnds(vs: Seq<VarInfo<QDelta>>) -> Seq<Bounds<QDelta>> {
    Seq::new(vs.len(), |i: int| vs[i].bounds)
}

/// The variables have distinct ids.
pub open spec fn ids_distinct(vars: Seq<Var>) -> bool {
    forall|i: int, j: int| 0 <= i < vars.len() && 0 <= j < vars.len() && i != j ==> (#[trigger] vars[i]).id != (#[trigger] vars[j]).id
}

/// A node of the search: the branch variable is an integer variable, the current child's bounds
/// are the node's with the branch bound in place (or the node's), the bound saved is the
/// node's, and the floor conflict is a conflict of the floor child.
spec fn node_ok(n: BranchNode, vars: Seq<Var>, defs: Seq<Def>) -> bool {
    let i = n.idx as int;
    let kv = ibig_val(n.k);
    &&& i < vars.len()
    &&& vars[i].typ == VarType::Int
    &&& n.node@.len() == vars.len()
    &&& n.cur && n.owned ==> side_of(n.child@[i], n.ceil) is Some && n.child@ == set_side(
        n.node@,
        i,
        n.ceil,
        side_of(n.child@[i], n.ceil),
    ) && qeq(side_of(n.child@[i], n.ceil)->Some_0@, branch_val(kv, n.ceil))
    &&& n.cur && !n.owned ==> n.child@ == n.node@
    &&& n.installed ==> n.cur && n.owned && n.saved == side_of(n.node@[i], n.ceil)
    &&& n.ceil ==> side_of(n.floor@[i], false) is Some && n.floor@ == set_side(n.node@, i, false, side_of(n.floor@[i], false)) && qeq(
        side_of(n.floor@[i], false)->Some_0@,
        branch_val(kv, false),
    ) && int_inf(defs, vars, n.floor@, n.floor_conflict@)
}

/// A key for a bound reference (`id·4 + type·2 + side`), injective for ids below `usize::MAX / 4`.
fn bref_key(b: BoundRef) -> (r: Option<usize>)
    ensures
        r matches Some(k) ==> forall|b2: BoundRef| #[trigger] bref_key_spec(b2) == Some(k) ==> b2 == b,
        r == bref_key_spec(b),
{
    if b.var.id > usize::MAX / 4 - 1 {
        return None;
    }
    let t: usize = match b.var.typ {
        VarType::Real => 0,
        VarType::Int => 2,
    };
    let s: usize = match b.side {
        BoundSide::Lower => 0,
        BoundSide::Upper => 1,
    };
    Some(b.var.id * 4 + t + s)
}

spec fn bref_key_spec(b: BoundRef) -> Option<usize> {
    if b.var.id > usize::MAX / 4 - 1 {
        None
    } else {
        Some(
            (b.var.id * 4 + (match b.var.typ {
                VarType::Real => 0usize,
                VarType::Int => 2usize,
            }) + (match b.side {
                BoundSide::Lower => 0usize,
                BoundSide::Upper => 1usize,
            })) as usize,
        )
    }
}

/// `a == b` on bound references.
fn bref_eq(a: BoundRef, b: BoundRef) -> (r: bool)
    ensures
        r == (a == b),
{
    var_eq(a.var, b.var) && match (a.side, b.side) {
        (BoundSide::Lower, BoundSide::Lower) => true,
        (BoundSide::Upper, BoundSide::Upper) => true,
        _ => false,
    }
}

/// `c` cites `b`.
fn refs_contains(c: &Vec<BoundRef>, b: BoundRef) -> (r: bool)
    ensures
        r == c@.contains(b),
{
    let mut i: usize = 0;
    while i < c.len()
        invariant
            i <= c@.len(),
            forall|q: int| 0 <= q < i ==> c@[q] != b,
        decreases c@.len() - i,
    {
        if bref_eq(c[i], b) {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Push the references of `a` other than `skip` onto `out`, each once (`keys` holds the keys of
/// the references already in `out`).
fn push_except(out: &mut Vec<BoundRef>, keys: &mut FastDeterministicHashSet<usize>, a: &Vec<BoundRef>, skip: BoundRef)
    requires
        forall|k: usize| #[trigger] old(keys)@.contains(k) ==> exists|q: int| 0 <= q < old(out)@.len() && bref_key_spec(old(out)@[q]) == Some(k),
    ensures
        forall|k: usize| #[trigger] final(keys)@.contains(k) ==> exists|q: int| 0 <= q < final(out)@.len() && bref_key_spec(final(out)@[q]) == Some(k),
        forall|x: BoundRef| old(out)@.contains(x) ==> final(out)@.contains(x),
        forall|q: int| 0 <= q < a@.len() && a@[q] != skip ==> final(out)@.contains(#[trigger] a@[q]),
{
    let mut i: usize = 0;
    let ghost out0 = out@;
    while i < a.len()
        invariant
            i <= a@.len(),
            forall|k: usize| #[trigger] keys@.contains(k) ==> exists|q: int| 0 <= q < out@.len() && bref_key_spec(out@[q]) == Some(k),
            forall|x: BoundRef| out0.contains(x) ==> out@.contains(x),
            forall|q: int| 0 <= q < i && a@[q] != skip ==> out@.contains(#[trigger] a@[q]),
        decreases a@.len() - i,
    {
        let b = a[i];
        if !bref_eq(b, skip) {
            match bref_key(b) {
                Some(k) => {
                    if keys.contains(&k) {
                        proof {
                            let q = choose|q: int| 0 <= q < out@.len() && bref_key_spec(out@[q]) == Some(k);
                            assert(out@[q] == b);
                            assert(out@.contains(b));
                        }
                    } else {
                        let ghost before = out@;
                        out.push(b);
                        keys.insert(k);
                        proof {
                            assert(out@[before.len() as int] == b);
                            assert forall|x: BoundRef| before.contains(x) implies out@.contains(x) by {
                                let q = choose|q: int| 0 <= q < before.len() && before[q] == x;
                                assert(out@[q] == x);
                            }
                            assert forall|k2: usize| #[trigger] keys@.contains(k2) implies exists|q: int|
                                0 <= q < out@.len() && bref_key_spec(out@[q]) == Some(k2) by {
                                if k2 != k {
                                    let q = choose|q: int| 0 <= q < before.len() && bref_key_spec(before[q]) == Some(k2);
                                    assert(out@[q] == before[q]);
                                } else {
                                    assert(bref_key_spec(out@[before.len() as int]) == Some(k));
                                }
                            }
                        }
                    }
                },
                None => {
                    let ghost before = out@;
                    out.push(b);
                    proof {
                        assert(out@[before.len() as int] == b);
                        assert forall|x: BoundRef| before.contains(x) implies out@.contains(x) by {
                            let q = choose|q: int| 0 <= q < before.len() && before[q] == x;
                            assert(out@[q] == x);
                        }
                        assert forall|k2: usize| #[trigger] keys@.contains(k2) implies exists|q: int|
                            0 <= q < out@.len() && bref_key_spec(out@[q]) == Some(k2) by {
                            let q = choose|q: int| 0 <= q < before.len() && bref_key_spec(before[q]) == Some(k2);
                            assert(out@[q] == before[q]);
                        }
                    }
                },
            }
        }
        i = i + 1;
    }
}

/// The resolution of two branch conflicts: the references of `a` other than `ea` and those of
/// `b` other than `eb`, each once.
fn union_except(a: &Vec<BoundRef>, ea: BoundRef, b: &Vec<BoundRef>, eb: BoundRef) -> (r: Vec<BoundRef>)
    ensures
        forall|q: int| 0 <= q < a@.len() && a@[q] != ea ==> r@.contains(#[trigger] a@[q]),
        forall|q: int| 0 <= q < b@.len() && b@[q] != eb ==> r@.contains(#[trigger] b@[q]),
{
    let mut out: Vec<BoundRef> = Vec::new();
    let mut keys: FastDeterministicHashSet<usize> = FastDeterministicHashSet::default();
    push_except(&mut out, &mut keys, a, ea);
    let ghost mid = out@;
    push_except(&mut out, &mut keys, b, eb);
    proof {
        assert forall|q: int| 0 <= q < a@.len() && a@[q] != ea implies out@.contains(#[trigger] a@[q]) by {
            assert(mid.contains(a@[q]));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Bound reasons
// ---------------------------------------------------------------------------

/// Why a bound holds.
pub enum Why {
    /// No claim: a bound the solver asserted for itself (the unit cube test's tightened bounds,
    /// the from-scratch front end's input bounds). No conflict clause may rest on it.
    Untracked,
    /// The SAT literal whose constraint the bound came from.
    Lit(i32),
    /// A definitional bound (a quotient row's): its relation is one of the permanent relations,
    /// which hold whenever the definitions of the quotients do, so it cites no literal.
    Permanent,
}

/// The reason for one side of a variable's bounds: why it holds, and the relation it was derived
/// from (ghost; an `Untracked` reason claims nothing about it).
pub struct Reason {
    why: Why,
    rel: Ghost<RelV<Var>>,
}

/// An entry of the bound trail: the `side` bound of record `idx` and its reason before a bound
/// asserted at backtrack level `level` replaced them.
struct Undo {
    idx: usize,
    side: BoundSide,
    bound: Option<QDelta>,
    reason: Reason,
    level: usize,
}

/// The reasons for the records' bounds, the trail that restores bounds and reasons together on
/// backtracking, the permanent relations, and the last conflict found at the root.
pub struct Reasons {
    /// The reason for each record's lower bound, by index.
    lower: Vec<Reason>,
    /// The reason for each record's upper bound, by index.
    upper: Vec<Reason>,
    /// The bound trail, oldest first.
    trail: Vec<Undo>,
    /// The relations of every permanent bound asserted so far.
    perms: Ghost<Set<RelV<Var>>>,
    /// The literal and the relation of every literal reason asserted so far.
    lits: Ghost<Set<(i32, RelV<Var>)>>,
    /// The conflict of the last infeasible relaxation or branch-and-bound search, while the
    /// bounds are those it was found for.
    last: Option<Vec<BoundRef>>,
}

/// A literal reason's literal and relation are among the literal reasons asserted, `lits`.
spec fn lit_known(r: Reason, lits: Set<(i32, RelV<Var>)>) -> bool {
    r.why matches Why::Lit(l) ==> lits.contains((l, r.rel@))
}

/// The `Q_δ` value `x` satisfies the `side` bound `b` (an absent bound is satisfied).
pub open spec fn side_sat(b: Option<QDelta>, side: BoundSide, x: QD) -> bool {
    match side {
        BoundSide::Lower => b is Some ==> qle(b->Some_0@, x),
        BoundSide::Upper => b is Some ==> qle(x, b->Some_0@),
    }
}

/// Every relation of `perms` holds under `y`.
pub open spec fn perms_hold(perms: Set<RelV<Var>>, y: spec_fn(Var) -> Rat) -> bool {
    forall|r: RelV<Var>| #[trigger] perms.contains(r) ==> rel_holds(y, r)
}

/// **The conflict `cites`**: no integer valuation that satisfies the definitions and every
/// permanent relation satisfies the relation of every cited literal.
pub open spec fn refutes(defs: Seq<Def>, perms: Set<RelV<Var>>, cites: Seq<(i32, RelV<Var>)>) -> bool {
    forall|y: spec_fn(Var) -> Rat|
        val_wf(y) && int_val(y) && #[trigger] defs_hold(defs, y) && perms_hold(perms, y) ==> exists|k: int|
            0 <= k < cites.len() && !rel_holds(y, #[trigger] cites[k].1)
}

/// The reason `r` justifies the `side` bound `b` of `var`: every integer valuation that
/// satisfies the definitions and `r`'s relation satisfies the bound.
spec fn justifies(defs: Seq<Def>, var: Var, side: BoundSide, b: Option<QDelta>, r: Reason) -> bool {
    r.why is Untracked || forall|y: spec_fn(Var) -> Rat|
        val_wf(y) && int_val(y) && defs_hold(defs, y) && rel_holds(y, r.rel@) ==> #[trigger] side_sat(b, side, qof(y(var)))
}

/// A literal reason has a literal that can be negated; a permanent one's relation is permanent.
spec fn reason_wf(r: Reason, perms: Set<RelV<Var>>) -> bool {
    match r.why {
        Why::Untracked => true,
        Why::Lit(l) => l != 0 && l != i32::MIN,
        Why::Permanent => perms.contains(r.rel@),
    }
}

/// A trail entry names a record, and its reason justifies its bound.
spec fn undo_ok(e: Undo, defs: Seq<Def>, vars: Seq<Var>, perms: Set<RelV<Var>>, n: nat) -> bool {
    &&& e.idx < n
    &&& justifies(defs, vars[e.idx as int], e.side, e.bound, e.reason)
    &&& reason_wf(e.reason, perms)
}

/// The definitions `d0` hold whenever the longer `d1` do.
proof fn lemma_defs_prefix(d0: Seq<Def>, d1: Seq<Def>, y: spec_fn(Var) -> Rat)
    requires
        d0.is_prefix_of(d1),
        defs_hold(d1, y),
    ensures
        defs_hold(d0, y),
{
    assert forall|k: int| 0 <= k < d0.len() implies req(y((#[trigger] d0[k]).0), lsum(y, d0[k].1)) by {
        assert(d1[k] == d0[k]);
    }
}

/// A justification stays one when definitions are added.
proof fn lemma_justifies_prefix(d0: Seq<Def>, d1: Seq<Def>, var: Var, side: BoundSide, b: Option<QDelta>, r: Reason)
    requires
        justifies(d0, var, side, b, r),
        d0.is_prefix_of(d1),
    ensures
        justifies(d1, var, side, b, r),
{
    if !(r.why is Untracked) {
        assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && defs_hold(d1, y) && rel_holds(y, r.rel@) implies #[trigger] side_sat(
            b,
            side,
            qof(y(var)),
        ) by {
            lemma_defs_prefix(d0, d1, y);
        }
    }
}

/// The negation of a literal, as a literal.
pub open spec fn neg(l: i32) -> i32 {
    (-l) as i32
}

/// Strictly increasing.
pub open spec fn sorted_strict(s: Seq<i32>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
}

/// Insert `x` into the strictly increasing `v`, unless it is there already.
fn insert_sorted(v: &mut Vec<i32>, x: i32)
    requires
        sorted_strict(old(v)@),
    ensures
        sorted_strict(final(v)@),
        final(v)@.contains(x),
        forall|z: i32| old(v)@.contains(z) ==> #[trigger] final(v)@.contains(z),
        forall|z: i32| #[trigger] final(v)@.contains(z) ==> old(v)@.contains(z) || z == x,
{
    let mut lo: usize = 0;
    let mut hi: usize = v.len();
    while lo < hi
        invariant
            0 <= lo <= hi <= v@.len(),
            forall|i: int| 0 <= i < lo ==> #[trigger] v@[i] < x,
            forall|i: int| hi <= i < v@.len() ==> #[trigger] v@[i] >= x,
            sorted_strict(v@),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if v[mid] < x {
            proof {
                assert forall|i: int| 0 <= i < mid + 1 implies #[trigger] v@[i] < x by {
                    if i < mid {
                        assert(v@[i] < v@[mid as int]);
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert forall|i: int| mid <= i < v@.len() implies #[trigger] v@[i] >= x by {
                    if i > mid {
                        assert(v@[mid as int] < v@[i]);
                    }
                }
            }
            hi = mid;
        }
    }
    if lo < v.len() && v[lo] == x {
        proof {
            assert(v@[lo as int] == x);
        }
        return ;
    }
    let ghost s0 = v@;
    v.insert(lo, x);
    proof {
        let s = v@;
        assert(s == s0.insert(lo as int, x));
        assert(s[lo as int] == x);
        assert forall|z: i32| #[trigger] s.contains(z) implies s0.contains(z) || z == x by {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == z;
            if i < lo {
                assert(s0[i] == z);
            } else if i > lo {
                assert(s0[i - 1] == z);
            }
        }
        assert forall|z: i32| s0.contains(z) implies #[trigger] s.contains(z) by {
            let i = choose|i: int| 0 <= i < s0.len() && s0[i] == z;
            if i < lo {
                assert(s[i] == z);
            } else {
                assert(s[i + 1] == z);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < s.len() implies #[trigger] s[i] < #[trigger] s[j] by {
            if j < lo {
                assert(s0[i] < s0[j]);
            } else if j == lo {
                assert(s0[i] < x);
            } else if i < lo {
                assert(s0[i] < x);
                assert(s0[j - 1] >= x);
            } else if i == lo {
                assert(s0[j - 1] >= x);
                assert(s0[j - 1] != x) by {
                    if lo < s0.len() {
                        assert(s0[lo as int] != x);
                        if j - 1 > lo {
                            assert(s0[lo as int] < s0[j - 1]);
                        }
                    }
                }
            } else {
                assert(s0[i - 1] < s0[j - 1]);
            }
        }
    }
}

/// The literals a conflict cites, each with the relation of its constraint.
pub type Cites = Seq<(i32, RelV<Var>)>;

/// Every cited literal can be negated, and the clause holds its negation.
spec fn cites_in(cites: Seq<(i32, RelV<Var>)>, clause: Seq<i32>) -> bool {
    forall|k: int| 0 <= k < cites.len() ==> (#[trigger] cites[k]).0 != 0 && cites[k].0 != i32::MIN && clause.contains(neg(cites[k].0))
}

/// Every literal of the clause is the negation of a cited literal.
pub open spec fn only_cited(cites: Seq<(i32, RelV<Var>)>, clause: Seq<i32>) -> bool {
    forall|j: int| 0 <= j < clause.len() ==> is_cited(cites, #[trigger] clause[j])
}

/// `z` is the negation of a cited literal.
pub open spec fn is_cited(cites: Seq<(i32, RelV<Var>)>, z: i32) -> bool {
    exists|k: int| #![trigger cites[k]] 0 <= k < cites.len() && z == neg(cites[k].0)
}

/// `only_cited` survives citing more literals.
proof fn lemma_only_cited_prefix(c0: Seq<(i32, RelV<Var>)>, c1: Seq<(i32, RelV<Var>)>, clause: Seq<i32>)
    requires
        only_cited(c0, clause),
        c0.is_prefix_of(c1),
    ensures
        only_cited(c1, clause),
{
    assert forall|j: int| 0 <= j < clause.len() implies is_cited(c1, #[trigger] clause[j]) by {
        let k = choose|k: int| #![trigger c0[k]] 0 <= k < c0.len() && clause[j] == neg(c0[k].0);
        assert(c1[k] == c0[k]);
        assert(clause[j] == neg(c1[k].0));
    }
}

/// The bound `b` with reason `r` is accounted for by `cites`: a literal reason is cited, a
/// permanent one needs nothing, and a bound with no reason must be absent.
spec fn covered(r: Reason, b: Option<QDelta>, cites: Seq<(i32, RelV<Var>)>) -> bool {
    match r.why {
        Why::Untracked => b is None,
        Why::Lit(l) => cites.contains((l, r.rel@)),
        Why::Permanent => true,
    }
}

proof fn lemma_covered_prefix(r: Reason, b: Option<QDelta>, c0: Seq<(i32, RelV<Var>)>, c1: Seq<(i32, RelV<Var>)>)
    requires
        covered(r, b, c0),
        c0.is_prefix_of(c1),
    ensures
        covered(r, b, c1),
{
    if let Why::Lit(l) = r.why {
        let k = choose|k: int| 0 <= k < c0.len() && c0[k] == (l, r.rel@);
        assert(c1[k] == c0[k]);
    }
}

/// Under a valuation satisfying every cited relation and every permanent one, the relation of
/// a covered reason holds.
proof fn lemma_covered_holds(r: Reason, b: Option<QDelta>, cites: Seq<(i32, RelV<Var>)>, perms: Set<RelV<Var>>, y: spec_fn(Var) -> Rat)
    requires
        covered(r, b, cites),
        reason_wf(r, perms),
        perms_hold(perms, y),
        forall|k: int| 0 <= k < cites.len() ==> rel_holds(y, #[trigger] cites[k].1),
    ensures
        r.why is Untracked ==> b is None,
        !(r.why is Untracked) ==> rel_holds(y, r.rel@),
{
    if let Why::Lit(l) = r.why {
        let k = choose|k: int| 0 <= k < cites.len() && cites[k] == (l, r.rel@);
        assert(rel_holds(y, cites[k].1));
    }
}

/// Account for the bound `b` with reason `r` in the conflict clause: insert the negation of a
/// literal reason and cite it; an error for a bound with no reason.
#[allow(unused_variables)]  // `p` is used in proofs only
fn cite(clause: &mut Vec<i32>, cites: Ghost<Cites>, r: &Reason, b: &Option<QDelta>, p: Ghost<Set<RelV<Var>>>, lits: Ghost<
    Set<(i32, RelV<Var>)>,
>) -> (res: SolverResult<Ghost<Cites>>)
    requires
        sorted_strict(old(clause)@),
        cites_in(cites@, old(clause)@),
        only_cited(cites@, old(clause)@),
        reason_wf(*r, p@),
        lit_known(*r, lits@),
        forall|k: int| 0 <= k < cites@.len() ==> lits@.contains(#[trigger] cites@[k]),
    ensures
        res matches Ok(c2) ==> sorted_strict(final(clause)@) && cites_in(c2@, final(clause)@) && only_cited(c2@, final(clause)@)
            && covered(*r, *b, c2@) && cites@.is_prefix_of(c2@),
        res matches Ok(c2) ==> forall|k: int| 0 <= k < c2@.len() ==> lits@.contains(#[trigger] c2@[k]),
{
    match &r.why {
        Why::Untracked => {
            if b.is_some() {
                return Err(solver_error("explain: a cited bound has no reason"));
            }
            Ok(cites)
        },
        Why::Lit(l) => {
            let ghost k0 = clause@;
            insert_sorted(clause, -*l);
            let c2: Ghost<Seq<(i32, RelV<Var>)>> = Ghost(cites@.push((*l, r.rel@)));
            proof {
                assert forall|k: int| 0 <= k < c2@.len() implies (#[trigger] c2@[k]).0 != 0 && c2@[k].0 != i32::MIN && clause@.contains(neg(c2@[k].0)) by {
                    if k < cites@.len() {
                        assert(c2@[k] == cites@[k]);
                        assert(k0.contains(neg(cites@[k].0)));
                    }
                }
                assert(c2@[cites@.len() as int] == (*l, r.rel@));
                assert(cites@.is_prefix_of(c2@));
                assert forall|k: int| 0 <= k < c2@.len() implies lits@.contains(#[trigger] c2@[k]) by {
                    if k < cites@.len() {
                        assert(c2@[k] == cites@[k]);
                    }
                }
                assert forall|j: int| 0 <= j < clause@.len() implies is_cited(c2@, #[trigger] clause@[j]) by {
                    let z = clause@[j];
                    assert(clause@.contains(z));
                    if z == -*l {
                        assert(z == neg(c2@[cites@.len() as int].0));
                    } else {
                        let i = choose|i: int| 0 <= i < k0.len() && k0[i] == z;
                        let k = choose|k: int| 0 <= k < cites@.len() && k0[i] == neg(cites@[k].0);
                        assert(c2@[k] == cites@[k]);
                    }
                }
            }
            Ok(c2)
        },
        Why::Permanent => Ok(cites),
    }
}

/// A copy of a list of bound references.
fn copy_refs(c: &Vec<BoundRef>) -> (r: Vec<BoundRef>)
    ensures
        r@ == c@,
{
    let mut out: Vec<BoundRef> = Vec::new();
    let mut i: usize = 0;
    while i < c.len()
        invariant
            i <= c@.len(),
            out@ == c@.subrange(0, i as int),
        decreases c@.len() - i,
    {
        out.push(c[i]);
        proof {
            assert(out@ =~= c@.subrange(0, i + 1));
        }
        i = i + 1;
    }
    proof {
        assert(out@ =~= c@);
    }
    out
}

/// `n` reasons with no claim.
fn untracked(n: usize) -> (r: Vec<Reason>)
    ensures
        r@.len() == n,
        forall|i: int| 0 <= i < n ==> (#[trigger] r@[i]).why is Untracked,
{
    let mut out: Vec<Reason> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j]).why is Untracked,
        decreases n - i,
    {
        out.push(Reason { why: Why::Untracked, rel: Ghost(arbitrary()) });
        i = i + 1;
    }
    out
}

/// A relation prepared for bounding one variable: the normalized and tightened relation `rel`
/// derived from a constraint's relation `raw` (ghost), and the `Q_δ` bounds of `rel`'s terms.
/// Verified (the type invariant): `rel` has the same integer solutions as `raw`, and a rational
/// value of `rel`'s terms is within `bounds` exactly when it satisfies `rel`.
pub struct NormRel {
    rel: Rel<RBig>,
    bounds: Bounds<QDelta>,
    raw: Ghost<RelV<Var>>,
}

impl NormRel {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& int_same_sols(rel_view(self.rel), self.raw@)
        &&& forall|l: Rat| l.wf() ==> #[trigger] in_qbounds(self.bounds, qof(l)) == kind_holds(
            kind_view(self.rel.constraint_type),
            l,
            rbig_view(self.rel.constant),
        )
    }

    /// The terms of the relation (normalized: sorted by variable, coprime integer coefficients,
    /// the first one positive).
    pub fn terms(&self) -> &Vec<Mon<RBig>> {
        &self.rel.terms
    }

    /// The relation itself, bounded as it is: for a definitional row, whose slack is defined by
    /// these very terms.
    pub fn exact(rel: Rel<RBig>) -> (r: NormRel)
        ensures
            r.raw_s() == rel_view(rel),
    {
        let bounds = rel.to_qdelta_bounds();
        let ghost raw = rel_view(rel);
        proof {
            lemma_int_same_sols_refl(raw);
        }
        NormRel { rel, bounds, raw: Ghost(raw) }
    }
}

/// A relation has the same integer solutions as itself.
proof fn lemma_int_same_sols_refl(a: RelV<Var>)
    ensures
        int_same_sols(a, a),
{
}

/// What [`prepare`] made of a constraint's relation.
#[allow(clippy::large_enum_variant)]  // a short-lived value, as the relation it replaces was
pub enum Prepared {
    /// It has no variables and holds.
    Holds,
    /// It has no integer solution: the conflict of its literal alone.
    Conflict(Refutation),
    /// The relation to bound.
    Bounds(NormRel),
}

/// Prepare the relation `raw` of the constraint of literal `lit` for bounding: a relation with no
/// terms is decided by its constant; otherwise it is normalized ([`Rel::normalize`]) and
/// tightened to the integer grid ([`Rel::tighten_integral`]), which may find it has no integer
/// solution. An error if `lit` is `0` or `i32::MIN`.
pub fn prepare(raw: Rel<RBig>, lit: i32) -> (r: SolverResult<Prepared>)
    ensures
        r matches Ok(Prepared::Bounds(n)) ==> n.raw_s() == rel_view(raw),
        r matches Ok(Prepared::Conflict(c)) ==> c.cites_s() == seq![(lit, rel_view(raw))] && c.defs_s() == Seq::<Def>::empty()
            && c.perms_s() == Set::<RelV<Var>>::empty(),
{
    if lit == 0 || lit == i32::MIN {
        return Err(solver_error("lira-inc: a constraint's literal is 0 or i32::MIN"));
    }
    let ghost r0 = rel_view(raw);
    let mut rel = raw;
    if rel.terms.len() == 0 {
        let zero = rbig_zero();
        let o = rbig_cmp(&zero, &rel.constant);
        let holds = match rel.constraint_type {
            Constraint::Eq => matches!(o, Ordering::Equal),
            Constraint::Le => !matches!(o, Ordering::Greater),
            Constraint::Lt => matches!(o, Ordering::Less),
            Constraint::Ge => !matches!(o, Ordering::Less),
            Constraint::Gt => matches!(o, Ordering::Greater),
        };
        proof {
            let c = rbig_view(rel.constant);
            let z = rbig_view(zero);
            lemma_rle_total(z, c);
            lemma_kind_cong(r0.kind, z, rzero(), c, c);
            assert(holds == kind_holds(r0.kind, z, c));
            assert forall|y: spec_fn(Var) -> Rat| #[trigger] rel_holds(y, r0) == kind_holds(r0.kind, rzero(), c) by {
                assert(lsum(y, r0.terms) == rzero());
            }
        }
        if holds {
            return Ok(Prepared::Holds);
        }
        return Ok(Prepared::Conflict(Refutation::single(lit, Ghost(r0))));
    }
    rel.normalize();
    let ghost r1 = rel_view(rel);
    if rel.tighten_integral() {
        proof {
            assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) implies !#[trigger] rel_holds(y, r0) by {
                assert(rel_holds(y, r1) == rel_holds(y, r0));
                if rel_holds(y, r1) {
                    assert(!(val_wf(y) && int_val(y)));
                }
            }
        }
        return Ok(Prepared::Conflict(Refutation::single(lit, Ghost(r0))));
    }
    let bounds = rel.to_qdelta_bounds();
    proof {
        assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) implies #[trigger] rel_holds(y, rel_view(rel)) == rel_holds(y, r0) by {
            assert(rel_holds(y, rel_view(rel)) == rel_holds(y, r1));
            assert(rel_holds(y, r1) == rel_holds(y, r0));
        }
    }
    Ok(Prepared::Bounds(NormRel { rel, bounds, raw: Ghost(r0) }))
}

impl NormRel {
    pub closed spec fn raw_s(&self) -> RelV<Var> {
        self.raw@
    }
}

/// A conflict clause of the incremental front end, built by verified code from the reasons of
/// the bounds a conflict cites. Verified (the type invariant): the clause holds the negation of
/// every cited literal, and the cited literals' relations have no common integer solution that
/// satisfies the definitions and the permanent relations (`refutes`).
pub struct Refutation {
    clause: Vec<i32>,
    cites: Ghost<Seq<(i32, RelV<Var>)>>,
    defs: Ghost<Seq<Def>>,
    perms: Ghost<Set<RelV<Var>>>,
}

impl Refutation {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& forall|k: int|
            0 <= k < self.cites@.len() ==> (#[trigger] self.cites@[k]).0 != 0 && self.cites@[k].0 != i32::MIN && self.clause@.contains(neg(self.cites@[k].0))
        &&& only_cited(self.cites@, self.clause@)
        &&& refutes(self.defs@, self.perms@, self.cites@)
        &&& defs_ord(self.defs@)
        &&& defs_int(self.defs@)
    }

    pub closed spec fn clause_s(&self) -> Seq<i32> {
        self.clause@
    }

    /// The literals cited, each with the relation of its constraint.
    pub closed spec fn cites_s(&self) -> Seq<(i32, RelV<Var>)> {
        self.cites@
    }

    /// The definitions the conflict is about.
    pub closed spec fn defs_s(&self) -> Seq<Def> {
        self.defs@
    }

    /// The permanent relations it may rely on.
    pub closed spec fn perms_s(&self) -> Set<RelV<Var>> {
        self.perms@
    }

    /// What a refutation guarantees.
    pub proof fn lemma_sound(tracked &self)
        ensures
            forall|k: int| 0 <= k < self.cites_s().len() ==> self.clause_s().contains(neg((#[trigger] self.cites_s()[k]).0)),
            only_cited(self.cites_s(), self.clause_s()),
            refutes(self.defs_s(), self.perms_s(), self.cites_s()),
    {
        use_type_invariant(self);
    }

    /// The definitions can be satisfied by extending any valuation in order (they are
    /// `defs_ord`), and an integral one stays integral (`defs_int`); see `verified/valuation.rs`.
    pub proof fn lemma_defs(tracked &self)
        ensures
            defs_ord(self.defs_s()),
            defs_int(self.defs_s()),
    {
        use_type_invariant(self);
    }

    /// The conflict clause: the negated literals.
    pub fn clause(&self) -> (r: &Vec<i32>)
        ensures
            r@ == self.clause_s(),
    {
        &self.clause
    }

    /// What a refutation guarantees (`Self::lemma_sound` and `Self::lemma_defs`), for exec
    /// code. Does nothing.
    #[inline(always)]
    pub fn facts(&self)
        ensures
            forall|k: int| 0 <= k < self.cites_s().len() ==> (#[trigger] self.cites_s()[k]).0 != 0 && self.cites_s()[k].0 != i32::MIN
                && self.clause_s().contains(neg(self.cites_s()[k].0)),
            only_cited(self.cites_s(), self.clause_s()),
            refutes(self.defs_s(), self.perms_s(), self.cites_s()),
            defs_ord(self.defs_s()),
            defs_int(self.defs_s()),
    {
        proof {
            use_type_invariant(self);
        }
    }

    /// A copy.
    pub fn copy(&self) -> (r: Refutation)
        ensures
            r.clause_s() == self.clause_s(),
            r.cites_s() == self.cites_s(),
            r.defs_s() == self.defs_s(),
            r.perms_s() == self.perms_s(),
    {
        proof {
            use_type_invariant(self);
        }
        Refutation { clause: crate::verified::clause_buf::clone_clause(&self.clause), cites: self.cites, defs: self.defs, perms: self.perms }
    }

    /// The conflict of one literal whose relation has no integer solution.
    #[allow(unused_variables)]  // `raw` is used in proofs only
    fn single(lit: i32, raw: Ghost<RelV<Var>>) -> (r: Refutation)
        requires
            lit != 0 && lit != i32::MIN,
            forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) ==> !#[trigger] rel_holds(y, raw@),
        ensures
            r.cites_s() == seq![(lit, raw@)],
            r.defs_s() == Seq::<Def>::empty(),
            r.perms_s() == Set::<RelV<Var>>::empty(),
    {
        let mut clause = Vec::new();
        clause.push(-lit);
        let ghost cites = seq![(lit, raw@)];
        proof {
            assert(clause@[0] == neg(lit));
            assert(clause@[0] == neg(cites[0].0));
            assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && #[trigger] defs_hold(Seq::empty(), y) && perms_hold(
                Set::empty(),
                y,
            ) implies exists|k: int| 0 <= k < cites.len() && !rel_holds(y, #[trigger] cites[k].1) by {
                assert(!rel_holds(y, cites[0].1));
            }
        }
        Refutation { clause, cites: Ghost(cites), defs: Ghost(Seq::empty()), perms: Ghost(Set::empty()) }
    }
}

/// The tableau, the owners of its rows and columns, and the definitions behind it.
pub struct Basis {
    /// Low-level tableau representing equations b/w basic and non-basic variables. The tableau has
    /// rows and columns corresponding to the basic and non-basic variable vectors, not in the
    /// fixed variable order.
    tableau: TableauImpl,
    /// Basic variables: a mapping from row -> index in the solver's variables
    basic: Vec<usize>,
    /// Non-basic variables: a mapping from column -> index in the solver's variables
    non_basic: Vec<usize>,
    /// The variable of each index (the solver's `variables[i].var`).
    vars: Vec<Var>,
    /// Every variable id seen so far (of a variable, a slack, or a term of a definition).
    seen: FastDeterministicHashSet<usize>,
    /// The definitions added by `add_row`, `(slack, terms)`: the exec copy that `def_matches`
    /// compares with.
    forms: Vec<(Var, Vec<Mon<RBig>>)>,
    /// The definitions of the rows `from_eqs` built (they come first in `defs`).
    seed: Ghost<Seq<Def>>,
    /// The solver's variables, by index: the value the simplex assigns to each, its bounds, and
    /// whether it is basic or non-basic (`variables[i].var` is `vars[i]`).
    variables: Vec<VarInfo<QDelta>>,
    /// The assignment satisfies every row (`Basis::vals_ok`). It is false only from
    /// [`Basis::restore`] to the next [`Basis::set_non_basic_values`].
    vals_fresh: bool,
    /// The open nodes of a branch-and-bound search, with their bounds and conflicts.
    br: Branching,
    /// The reason for every bound, and the bound trail.
    rs: Reasons,
}

impl Basis {
    pub closed spec fn is_sparse(&self) -> bool {
        self.tableau is Sparse
    }

    /// The (sparse) tableau.
    pub closed spec fn tab(&self) -> Matrix {
        match self.tableau {
            TableauImpl::Sparse(t) => t.matrix,
            TableauImpl::Dense(_) => arbitrary(),
        }
    }

    pub closed spec fn basic_s(&self) -> Seq<usize> {
        self.basic@
    }

    pub closed spec fn nb_s(&self) -> Seq<usize> {
        self.non_basic@
    }

    pub closed spec fn vars_s(&self) -> Seq<Var> {
        self.vars@
    }

    pub closed spec fn seen_s(&self) -> Set<usize> {
        self.seen@
    }

    /// The definitions, in the order they were added.
    pub closed spec fn defs(&self) -> Seq<Def> {
        self.seed@ + Seq::new(self.forms@.len(), |k: int| (self.forms@[k].0, mons_view(self.forms@[k].1@)))
    }

    /// The number of rows.
    pub open spec fn nr(&self) -> int {
        self.basic_s().len() as int
    }

    /// The number of columns.
    pub open spec fn nc(&self) -> int {
        self.nb_s().len() as int
    }

    /// The basic variable of row `r`.
    pub open spec fn bvar(&self, r: int) -> Var {
        self.vars_s()[self.basic_s()[r] as int]
    }

    /// The non-basic variable of column `c`.
    pub open spec fn nbvar(&self, c: int) -> Var {
        self.vars_s()[self.nb_s()[c] as int]
    }

    /// The coefficient `T[r][c]`.
    pub open spec fn coef(&self, r: int, c: int) -> real {
        self.tab().at(r, c)
    }

    /// The solver's variable records, by index.
    pub closed spec fn vinfo(&self) -> Seq<VarInfo<QDelta>> {
        self.variables@
    }

    /// The branch-and-bound search state.
    pub closed spec fn br_s(&self) -> Branching {
        self.br
    }

    /// The reasons and the bound trail.
    pub closed spec fn rs_s(&self) -> Reasons {
        self.rs
    }

    /// The relations of the permanent bounds asserted so far.
    pub closed spec fn perms(&self) -> Set<RelV<Var>> {
        self.rs.perms@
    }

    /// The bounds the branch-and-bound search started from: the records' bounds, or the root
    /// node's while a search is open.
    pub closed spec fn root_bnds(&self) -> Seq<Bounds<QDelta>> {
        if self.br.nodes@.len() == 0 {
            bnds(self.vinfo())
        } else {
            self.br.nodes@[0].node@
        }
    }

    /// **Every bound is justified by its reason** (`justifies`): the reasons of each record's
    /// bounds at the root of the search, and those of every trail entry. The last conflict, if
    /// any, is an integer conflict of the current bounds, with no search open.
    #[verifier::opaque]
    pub closed spec fn rs_ok(&self) -> bool {
        let st = self.root_bnds();
        let n = self.vinfo().len();
        let defs = self.defs();
        let vars = self.vars_s();
        let p = self.rs.perms@;
        &&& self.rs.lower@.len() == n
        &&& self.rs.upper@.len() == n
        &&& forall|i: int|
            0 <= i < n ==> justifies(defs, vars[i], BoundSide::Lower, st[i].lower, #[trigger] self.rs.lower@[i]) && reason_wf(
                self.rs.lower@[i],
                p,
            )
        &&& forall|i: int|
            0 <= i < n ==> justifies(defs, vars[i], BoundSide::Upper, st[i].upper, #[trigger] self.rs.upper@[i]) && reason_wf(
                self.rs.upper@[i],
                p,
            )
        &&& forall|k: int| 0 <= k < self.rs.trail@.len() ==> undo_ok(#[trigger] self.rs.trail@[k], defs, vars, p, n)
        &&& self.rs.last is Some ==> self.br.nodes@.len() == 0 && self.int_infeasible(self.rs.last->Some_0@)
        &&& self.lits_known()
    }

    /// Every literal reason, of a record or of a trail entry, is among those asserted
    /// ([`Self::lit_rels`]).
    spec fn lits_known(&self) -> bool {
        let l = self.rs.lits@;
        &&& forall|i: int| 0 <= i < self.rs.lower@.len() ==> lit_known(#[trigger] self.rs.lower@[i], l)
        &&& forall|i: int| 0 <= i < self.rs.upper@.len() ==> lit_known(#[trigger] self.rs.upper@[i], l)
        &&& forall|k: int| 0 <= k < self.rs.trail@.len() ==> lit_known((#[trigger] self.rs.trail@[k]).reason, l)
    }

    /// The literal and the relation of every literal reason asserted so far: only
    /// [`Self::assert_rel`] adds to them. Every literal a conflict clause cites is one of them,
    /// with its relation.
    pub closed spec fn lit_rels(&self) -> Set<(i32, RelV<Var>)> {
        self.rs.lits@
    }

    /// The permanent relations and the literal reasons asserted are those of `old`.
    pub open spec fn claims_kept(&self, old: &Basis) -> bool {
        &&& self.perms() == old.perms()
        &&& self.lit_rels() == old.lit_rels()
    }

    /// The reasons are kept when nothing they depend on changes (the conflict, if kept, is one
    /// of the same bounds).
    proof fn lemma_rs_frame(b0: &Basis, b1: &Basis)
        requires
            b0.rs_ok(),
            b1.rs.lower == b0.rs.lower,
            b1.rs.upper == b0.rs.upper,
            b1.rs.trail == b0.rs.trail,
            b1.rs.perms == b0.rs.perms,
            b1.rs.lits == b0.rs.lits,
            b0.defs().is_prefix_of(b1.defs()),
            b0.vars_s().is_prefix_of(b1.vars_s()),
            b1.vinfo().len() == b0.vinfo().len(),
            b0.vinfo().len() == b0.vars_s().len(),
            b1.vars_s().len() == b0.vars_s().len(),
            b1.root_bnds() == b0.root_bnds(),
            b1.rs.last is Some ==> b1.br.nodes@.len() == 0 && b1.int_infeasible(b1.rs.last->Some_0@),
        ensures
            b1.rs_ok(),
    {
        reveal(Basis::rs_ok);
        let n = b0.vinfo().len();
        let st = b0.root_bnds();
        assert forall|i: int| 0 <= i < n implies justifies(b1.defs(), b1.vars_s()[i], BoundSide::Lower, st[i].lower, #[trigger] b1.rs.lower@[i]) by {
            assert(justifies(b0.defs(), b0.vars_s()[i], BoundSide::Lower, st[i].lower, b0.rs.lower@[i]));
            assert(b1.vars_s()[i] == b0.vars_s()[i]);
            lemma_justifies_prefix(b0.defs(), b1.defs(), b0.vars_s()[i], BoundSide::Lower, st[i].lower, b0.rs.lower@[i]);
        }
        assert forall|i: int| 0 <= i < n implies justifies(b1.defs(), b1.vars_s()[i], BoundSide::Upper, st[i].upper, #[trigger] b1.rs.upper@[i]) by {
            assert(justifies(b0.defs(), b0.vars_s()[i], BoundSide::Upper, st[i].upper, b0.rs.upper@[i]));
            assert(b1.vars_s()[i] == b0.vars_s()[i]);
            lemma_justifies_prefix(b0.defs(), b1.defs(), b0.vars_s()[i], BoundSide::Upper, st[i].upper, b0.rs.upper@[i]);
        }
        assert forall|k: int| 0 <= k < b1.rs.trail@.len() implies undo_ok(#[trigger] b1.rs.trail@[k], b1.defs(), b1.vars_s(), b1.rs.perms@, n) by {
            let e = b0.rs.trail@[k];
            assert(undo_ok(e, b0.defs(), b0.vars_s(), b0.rs.perms@, n));
            assert(b1.vars_s()[e.idx as int] == b0.vars_s()[e.idx as int]);
            lemma_justifies_prefix(b0.defs(), b1.defs(), b0.vars_s()[e.idx as int], e.side, e.bound, e.reason);
        }
    }

    /// The reasons are kept when only what they do not depend on changes.
    proof fn lemma_rs_keep(b0: &Basis, b1: &Basis)
        requires
            b0.rs_ok(),
            b0.vinfo().len() == b0.vars_s().len(),
            b1.rs == b0.rs,
            b1.defs() == b0.defs(),
            b1.vars_s() == b0.vars_s(),
            b1.vinfo().len() == b0.vinfo().len(),
            b1.br.nodes@.len() == b0.br.nodes@.len(),
            b1.root_bnds() == b0.root_bnds(),
        ensures
            b1.rs_ok(),
    {
        reveal(Basis::rs_ok);
        if b1.rs.last is Some {
            assert(bnds(b1.vinfo()) == b1.root_bnds());
            assert(bnds(b0.vinfo()) == b0.root_bnds());
        }
        Self::lemma_rs_frame(b0, b1);
    }

    /// A new record with no bound and no reason, and possibly a new definition, with no search
    /// open: the reasons carry over.
    proof fn lemma_rs_grow(b0: &Basis, b1: &Basis)
        requires
            b0.rs_ok(),
            b0.br.nodes@.len() == 0,
            b1.br.nodes@.len() == 0,
            b0.defs().is_prefix_of(b1.defs()),
            b0.vars_s().is_prefix_of(b1.vars_s()),
            b0.vinfo().len() == b0.vars_s().len(),
            b1.vinfo().len() == b0.vinfo().len() + 1,
            b1.vars_s().len() == b1.vinfo().len(),
            forall|i: int| 0 <= i < b0.vinfo().len() ==> (#[trigger] b1.vinfo()[i]).bounds == b0.vinfo()[i].bounds,
            b1.rs.lower@.len() == b1.vinfo().len(),
            b1.rs.upper@.len() == b1.vinfo().len(),
            forall|i: int| 0 <= i < b0.vinfo().len() ==> #[trigger] b1.rs.lower@[i] == b0.rs.lower@[i],
            forall|i: int| 0 <= i < b0.vinfo().len() ==> #[trigger] b1.rs.upper@[i] == b0.rs.upper@[i],
            b1.rs.lower@[b0.vinfo().len() as int].why is Untracked,
            b1.rs.upper@[b0.vinfo().len() as int].why is Untracked,
            b1.rs.trail == b0.rs.trail,
            b1.rs.perms == b0.rs.perms,
            b1.rs.lits == b0.rs.lits,
            b1.rs.last is None,
        ensures
            b1.rs_ok(),
    {
        reveal(Basis::rs_ok);
        let n0 = b0.vinfo().len();
        let st = bnds(b1.vinfo());
        let st0 = bnds(b0.vinfo());
        assert(b1.root_bnds() == st);
        assert(b0.root_bnds() == st0);
        let p = b1.rs.perms@;
        assert forall|i: int| 0 <= i < b1.vinfo().len() implies justifies(b1.defs(), b1.vars_s()[i], BoundSide::Lower, st[i].lower, #[trigger] b1.rs.lower@[i])
            && reason_wf(b1.rs.lower@[i], p) by {
            if i < n0 {
                assert(st[i] == st0[i]) by {
                    assert(st[i] == b1.vinfo()[i].bounds);
                    assert(st0[i] == b0.vinfo()[i].bounds);
                }
                assert(b1.vars_s()[i] == b0.vars_s()[i]);
                assert(justifies(b0.defs(), b0.vars_s()[i], BoundSide::Lower, st0[i].lower, b0.rs.lower@[i]));
                lemma_justifies_prefix(b0.defs(), b1.defs(), b0.vars_s()[i], BoundSide::Lower, st0[i].lower, b0.rs.lower@[i]);
            }
        }
        assert forall|i: int| 0 <= i < b1.vinfo().len() implies justifies(b1.defs(), b1.vars_s()[i], BoundSide::Upper, st[i].upper, #[trigger] b1.rs.upper@[i])
            && reason_wf(b1.rs.upper@[i], p) by {
            if i < n0 {
                assert(st[i] == st0[i]) by {
                    assert(st[i] == b1.vinfo()[i].bounds);
                    assert(st0[i] == b0.vinfo()[i].bounds);
                }
                assert(b1.vars_s()[i] == b0.vars_s()[i]);
                assert(justifies(b0.defs(), b0.vars_s()[i], BoundSide::Upper, st0[i].upper, b0.rs.upper@[i]));
                lemma_justifies_prefix(b0.defs(), b1.defs(), b0.vars_s()[i], BoundSide::Upper, st0[i].upper, b0.rs.upper@[i]);
            }
        }
        assert forall|k: int| 0 <= k < b1.rs.trail@.len() implies undo_ok(#[trigger] b1.rs.trail@[k], b1.defs(), b1.vars_s(), p, b1.vinfo().len()) by {
            let e = b0.rs.trail@[k];
            assert(undo_ok(e, b0.defs(), b0.vars_s(), p, n0));
            assert(b1.vars_s()[e.idx as int] == b0.vars_s()[e.idx as int]);
            lemma_justifies_prefix(b0.defs(), b1.defs(), b0.vars_s()[e.idx as int], e.side, e.bound, e.reason);
        }
        let l = b1.rs.lits@;
        assert forall|i: int| 0 <= i < b1.rs.lower@.len() implies lit_known(#[trigger] b1.rs.lower@[i], l) by {
            if i < n0 {
                assert(lit_known(b0.rs.lower@[i], l));
            }
        }
        assert forall|i: int| 0 <= i < b1.rs.upper@.len() implies lit_known(#[trigger] b1.rs.upper@[i], l) by {
            if i < n0 {
                assert(lit_known(b0.rs.upper@[i], l));
            }
        }
    }

    /// The last conflict found at the root ([`Self::last_conflict`]), the one [`Self::explain`]
    /// explains.
    pub closed spec fn last_s(&self) -> Option<Seq<BoundRef>> {
        match self.rs.last {
            Some(c) => Some(c@),
            None => None,
        }
    }

    /// The number of open branch-and-bound nodes.
    pub closed spec fn depth(&self) -> int {
        self.br.nodes@.len() as int
    }

    pub closed spec fn fresh(&self) -> bool {
        self.vals_fresh
    }

    /// The rational part of the assignment, by variable index.
    pub open spec fn xr(&self) -> spec_fn(int) -> real {
        vrs(self.vinfo())
    }

    /// The infinitesimal part of the assignment, by variable index.
    pub open spec fn xi(&self) -> spec_fn(int) -> real {
        vis(self.vinfo())
    }

    /// The assignment satisfies every row: both of its parts do.
    pub open spec fn vals_ok(&self) -> bool {
        &&& rows_hold_x(self.tab(), self.basic_s(), self.nb_s(), self.xr())
        &&& rows_hold_x(self.tab(), self.basic_s(), self.nb_s(), self.xi())
    }

    /// Every row is a linear identity implied by the definitions, and, unless a snapshot was
    /// just restored, the assignment satisfies every row.
    pub open spec fn inv(&self) -> bool {
        &&& self.is_sparse()
        &&& shape_ok(self.tab(), self.basic_s(), self.nb_s(), self.vars_s())
        &&& defs_wf(self.defs(), self.vars_s(), self.seen_s())
        &&& defs_int(self.defs())
        &&& rows_ok(self.tab(), self.basic_s(), self.nb_s(), self.vars_s(), self.defs())
        &&& owners_distinct(self.basic_s(), self.nb_s())
        &&& self.vinfo().len() == self.vars_s().len()
        &&& forall|i: int| 0 <= i < self.vinfo().len() ==> (#[trigger] self.vinfo()[i]).var == self.vars_s()[i]
        &&& self.fresh() ==> self.vals_ok()
        &&& ids_distinct(self.vars_s())
        &&& self.br_ok()
        &&& self.rs_ok()
    }

    /// Only the values of the variables changed: the rows, owners, definitions, bounds and
    /// variables are those of `old`.
    pub open spec fn same_but_vals(&self, old: &Basis) -> bool {
        &&& self.tab() == old.tab()
        &&& self.basic_s() == old.basic_s()
        &&& self.nb_s() == old.nb_s()
        &&& self.vars_s() == old.vars_s()
        &&& self.defs() == old.defs()
        &&& self.nforms() == old.nforms()
        &&& self.br_s() == old.br_s()
        &&& self.rs_s() == old.rs_s()
        &&& self.vinfo().len() == old.vinfo().len()
        &&& forall|i: int|
            0 <= i < self.vinfo().len() ==> (#[trigger] self.vinfo()[i]).bounds == old.vinfo()[i].bounds && self.vinfo()[i].owner
                == old.vinfo()[i].owner && self.vinfo()[i].var == old.vinfo()[i].var
    }

    /// Row `r` holds under `val`.
    pub open spec fn row_holds(&self, val: spec_fn(Var) -> Rat, r: int) -> bool {
        row_holds(self.tab(), self.basic_s(), self.nb_s(), self.vars_s(), val, r)
    }

    /// The number of definitions added by `add_row`.
    pub closed spec fn nforms(&self) -> int {
        self.forms@.len() as int
    }

    pub closed spec fn nseed(&self) -> int {
        self.seed@.len() as int
    }

    /// Read access to the tableau.
    pub fn tableau(&self) -> &TableauImpl {
        &self.tableau
    }

    /// Basic variables: row -> variable index.
    pub fn basic(&self) -> &Vec<usize> {
        &self.basic
    }

    /// Non-basic variables: column -> variable index.
    pub fn non_basic(&self) -> &Vec<usize> {
        &self.non_basic
    }

    /// The number of definitions added by `add_row` (the next one gets this index).
    pub fn num_forms(&self) -> (r: usize)
        ensures
            r == self.nforms(),
    {
        self.forms.len()
    }

    /// Read access to the variable records, by index.
    pub fn variables(&self) -> (r: &Vec<VarInfo<QDelta>>)
        ensures
            r@ == self.vinfo(),
    {
        &self.variables
    }

    /// The basis is `b0` with other bounds and reasons and the same values, with no search open
    /// and every bound justified: the invariant carries over.
    proof fn lemma_frame(b0: &Basis, b1: &Basis)
        requires
            b0.inv(),
            b1.tableau == b0.tableau,
            b1.basic == b0.basic,
            b1.non_basic == b0.non_basic,
            b1.vars == b0.vars,
            b1.seen == b0.seen,
            b1.forms == b0.forms,
            b1.seed == b0.seed,
            b1.vals_fresh == b0.vals_fresh,
            b1.br.nodes@.len() == 0,
            b1.variables@.len() == b0.variables@.len(),
            forall|i: int|
                0 <= i < b1.variables@.len() ==> (#[trigger] b1.variables@[i]).val == b0.variables@[i].val && b1.variables@[i].var
                    == b0.variables@[i].var,
            b1.rs_ok(),
        ensures
            b1.inv(),
    {
        assert(b1.defs() =~= b0.defs());
        let n = b0.variables@.len() as int;
        assert forall|i: int| 0 <= i < n implies #[trigger] b0.xr()(i) == b1.xr()(i) && b0.xi()(i) == b1.xi()(i) by {
            assert(b1.variables@[i].val == b0.variables@[i].val);
        }
        if b0.vals_fresh {
            lemma_rows_hold_ext(b0.tab(), b0.basic_s(), b0.nb_s(), n, b0.xr(), b1.xr());
            lemma_rows_hold_ext(b0.tab(), b0.basic_s(), b0.nb_s(), n, b0.xi(), b1.xi());
        }
        assert forall|i: int| 0 <= i < n implies (#[trigger] b1.vinfo()[i]).var == b1.vars_s()[i] by {
            assert(b1.variables@[i].var == b0.variables@[i].var);
        }
        Self::lemma_br_empty(b1);
    }

    /// Only the last conflict changed, to one of the current bounds: the invariant carries over.
    proof fn lemma_last_only(b0: &Basis, b1: &Basis)
        requires
            b0.inv(),
            b1.tableau == b0.tableau,
            b1.basic == b0.basic,
            b1.non_basic == b0.non_basic,
            b1.vars == b0.vars,
            b1.seen == b0.seen,
            b1.forms == b0.forms,
            b1.seed == b0.seed,
            b1.vals_fresh == b0.vals_fresh,
            b1.variables == b0.variables,
            b1.br == b0.br,
            b1.rs.lower == b0.rs.lower,
            b1.rs.upper == b0.rs.upper,
            b1.rs.trail == b0.rs.trail,
            b1.rs.perms == b0.rs.perms,
            b1.rs.lits == b0.rs.lits,
            b1.rs.last is Some ==> b1.br.nodes@.len() == 0 && b1.int_infeasible(b1.rs.last->Some_0@),
        ensures
            b1.inv(),
    {
        assert(b1.defs() =~= b0.defs());
        Self::lemma_rs_frame(b0, b1);
        reveal(Basis::br_ok);
    }

    /// Put `val` in place as the `side` bound of record `idx`, with `reason`, if it is tighter than
    /// the current one (the old bound and its reason go on the trail, at `level`). Then, unless
    /// the bound was not tighter and `skip_loose` is set, a non-basic variable outside the new
    /// bound is moved onto it. `Some(true)`: the variable's value satisfies the new bound.
    fn put_bound(&mut self, idx: usize, side: BoundSide, val: &QDelta, reason: Reason, level: usize, skip_loose: bool) -> (r: SolverResult<
        Option<bool>,
    >)
        requires
            old(self).inv(),
            old(self).depth() == 0,
            idx < old(self).vinfo().len(),
            reason_wf(reason, old(self).rs.perms@),
            lit_known(reason, old(self).rs.lits@),
            justifies(old(self).defs(), old(self).vars_s()[idx as int], side, Some(*val), reason),
        ensures
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).nforms() == old(self).nforms(),
            final(self).depth() == 0,
            final(self).rs.perms == old(self).rs.perms,
            final(self).rs.lits == old(self).rs.lits,
    {
        proof {
            reveal(Basis::rs_ok);
        }
        let lower = match side {
            BoundSide::Lower => true,
            BoundSide::Upper => false,
        };
        let tighter = if lower {
            match &self.variables[idx].bounds.lower {
                None => true,
                Some(l) => matches!(l.compare(val), Ordering::Less),
            }
        } else {
            match &self.variables[idx].bounds.upper {
                None => true,
                Some(u) => matches!(val.compare(u), Ordering::Less),
            }
        };
        if tighter {
            let ghost b0 = *self;
            let ghost r0 = reason;
            let mut slot = Some(val.duplicate());
            let mut why = reason;
            if lower {
                core::mem::swap(&mut self.variables[idx].bounds.lower, &mut slot);
                core::mem::swap(&mut self.rs.lower[idx], &mut why);
            } else {
                core::mem::swap(&mut self.variables[idx].bounds.upper, &mut slot);
                core::mem::swap(&mut self.rs.upper[idx], &mut why);
            }
            let ghost e = Undo { idx, side, bound: slot, reason: why, level };
            self.rs.trail.push(Undo { idx, side, bound: slot, reason: why, level });
            self.rs.last = None;
            proof {
                reveal(Basis::rs_ok);
                let i = idx as int;
                let n = b0.vinfo().len();
                let st = bnds(self.vinfo());
                let st0 = bnds(b0.vinfo());
                let defs = self.defs();
                let vars = self.vars_s();
                assert(defs =~= b0.defs());
                assert(self.root_bnds() == st);
                assert(b0.root_bnds() == st0);
                let p = self.rs.perms@;
                // The new bound is justified by its reason.
                let nb = if lower {
                    st[i].lower
                } else {
                    st[i].upper
                };
                assert(nb is Some && nb->Some_0@ == val@) by {
                    assert(st[i] == self.vinfo()[i].bounds);
                }
                if !(r0.why is Untracked) {
                    assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && defs_hold(defs, y) && rel_holds(y, r0.rel@) implies #[trigger] side_sat(
                        nb,
                        side,
                        qof(y(vars[i])),
                    ) by {
                        assert(side_sat(Some(*val), side, qof(y(vars[i]))));
                    }
                }
                assert(justifies(defs, vars[i], side, nb, r0));
                assert forall|j: int| 0 <= j < n implies justifies(defs, vars[j], BoundSide::Lower, st[j].lower, #[trigger] self.rs.lower@[j])
                    && reason_wf(self.rs.lower@[j], p) by {
                    assert(st[j] == self.vinfo()[j].bounds);
                    assert(st0[j] == b0.vinfo()[j].bounds);
                    if j != i || !lower {
                        assert(self.rs.lower@[j] == b0.rs.lower@[j]);
                        assert(st[j].lower == st0[j].lower);
                    }
                }
                assert forall|j: int| 0 <= j < n implies justifies(defs, vars[j], BoundSide::Upper, st[j].upper, #[trigger] self.rs.upper@[j])
                    && reason_wf(self.rs.upper@[j], p) by {
                    assert(st[j] == self.vinfo()[j].bounds);
                    assert(st0[j] == b0.vinfo()[j].bounds);
                    if j != i || lower {
                        assert(self.rs.upper@[j] == b0.rs.upper@[j]);
                        assert(st[j].upper == st0[j].upper);
                    }
                }
                // The entry holds the old bound and its reason.
                assert(undo_ok(e, defs, vars, p, n)) by {
                    assert(st0[i] == b0.vinfo()[i].bounds);
                    if lower {
                        assert(justifies(defs, vars[i], BoundSide::Lower, st0[i].lower, b0.rs.lower@[i]));
                    } else {
                        assert(justifies(defs, vars[i], BoundSide::Upper, st0[i].upper, b0.rs.upper@[i]));
                    }
                }
                assert forall|k: int| 0 <= k < self.rs.trail@.len() implies undo_ok(#[trigger] self.rs.trail@[k], defs, vars, p, n) by {
                    if k < b0.rs.trail@.len() {
                        assert(self.rs.trail@[k] == b0.rs.trail@[k]);
                    } else {
                        assert(self.rs.trail@[k] == e);
                    }
                }
                // Every literal reason is still a known one: the new reason is, and the old one
                // moved to the trail.
                let l = self.rs.lits@;
                assert(lit_known(e.reason, l)) by {
                    if lower {
                        assert(lit_known(b0.rs.lower@[i], l));
                    } else {
                        assert(lit_known(b0.rs.upper@[i], l));
                    }
                }
                assert forall|j: int| 0 <= j < self.rs.lower@.len() implies lit_known(#[trigger] self.rs.lower@[j], l) by {
                    if j != i || !lower {
                        assert(self.rs.lower@[j] == b0.rs.lower@[j]);
                        assert(lit_known(b0.rs.lower@[j], l));
                    }
                }
                assert forall|j: int| 0 <= j < self.rs.upper@.len() implies lit_known(#[trigger] self.rs.upper@[j], l) by {
                    if j != i || lower {
                        assert(self.rs.upper@[j] == b0.rs.upper@[j]);
                        assert(lit_known(b0.rs.upper@[j], l));
                    }
                }
                assert forall|k: int| 0 <= k < self.rs.trail@.len() implies lit_known((#[trigger] self.rs.trail@[k]).reason, l) by {
                    if k < b0.rs.trail@.len() {
                        assert(self.rs.trail@[k] == b0.rs.trail@[k]);
                        assert(lit_known(b0.rs.trail@[k].reason, l));
                    } else {
                        assert(self.rs.trail@[k] == e);
                    }
                }
                assert(self.rs_ok());
                Self::lemma_frame(&b0, self);
            }
        } else if skip_loose {
            return Ok(None);
        }
        let satisfied = if lower {
            !matches!(val.compare(&self.variables[idx].val), Ordering::Greater)
        } else {
            !matches!(self.variables[idx].val.compare(val), Ordering::Greater)
        };
        if satisfied {
            return Ok(Some(true));
        }
        let col = match &self.variables[idx].owner {
            Owner::NonBasic(c) => Some(*c),
            Owner::Basic(_) => None,
        };
        if let Some(c) = col {
            self.update(c, val)?;
        }
        Ok(None)
    }

    /// Assert `val` as the `side` bound of record `idx`, with no reason (the old
    /// `LRASolver::assert_lower` / `assert_upper`): `Some(false)` if it crosses the opposite
    /// bound (nothing is asserted), `Some(true)` if the variable's value satisfies it. A bound
    /// that is not tighter is not asserted. An error while a branch-and-bound search is open.
    pub fn assert_untracked(&mut self, idx: usize, side: BoundSide, val: &QDelta, level: usize) -> (r: SolverResult<Option<bool>>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).nforms() == old(self).nforms(),
    {
        if self.br.nodes.len() > 0 {
            return Err(solver_error("assert bound: a branch-and-bound search is open"));
        }
        if idx >= self.variables.len() {
            return Err(solver_error("assert bound: no such variable"));
        }
        let crossed = match side {
            BoundSide::Lower => crosses_upper(&self.variables[idx].bounds, val),
            BoundSide::Upper => crosses_lower(&self.variables[idx].bounds, val),
        };
        if crossed {
            return Ok(Some(false));
        }
        self.put_bound(idx, side, val, Reason { why: Why::Untracked, rel: Ghost(arbitrary()) }, level, false)
    }

    /// Record `idx`'s variable stands for `terms`: its value is theirs under every valuation that
    /// satisfies the definitions.
    pub open spec fn stands_for(&self, idx: int, terms: Seq<(Var, Rat)>) -> bool {
        forall|y: spec_fn(Var) -> Rat| val_wf(y) && #[trigger] defs_hold(self.defs(), y) ==> req(y(self.vars_s()[idx]), lsum(y, terms))
    }

    /// Assert the bounds of the prepared relation `n` (lower first) on record `idx`, whose
    /// variable must stand for `n`'s terms: the variable itself (`form` is `None`, and the terms
    /// are `1·x`) or the slack of the `form`-th definition added by [`Self::add_row`]
    /// ([`Self::def_matches`]). The reason is the literal `lit`, or, for `None`, a permanent bound
    /// (its relation becomes a permanent relation). A side that crosses the opposite bound is not
    /// asserted: its conflict is returned. With a literal, a bound no tighter than the current one
    /// is skipped. Verified: every bound asserted is justified by `n`'s relation. An error if a
    /// branch-and-bound search is open, if the variable does not stand for the terms, if the
    /// literal is `0` or `i32::MIN`, or if a crossed bound has no reason.
    #[allow(unused_variables)]  // the literal is recorded in ghost state only
    pub fn assert_rel(&mut self, idx: usize, form: Option<usize>, n: &NormRel, lit: Option<i32>, level: usize) -> (r: SolverResult<
        Option<Refutation>,
    >)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).nforms() == old(self).nforms(),
            old(self).perms().subset_of(final(self).perms()),
            r is Ok && lit is None ==> final(self).perms().contains(n.raw_s()),
            r matches Ok(Some(c)) ==> c.defs_s() == final(self).defs() && c.perms_s() == final(self).perms(),
            // Only the reason given is added.
            lit is Some ==> final(self).perms() == old(self).perms(),
            lit is None ==> final(self).perms().subset_of(old(self).perms().insert(n.raw_s())),
            old(self).lit_rels().subset_of(final(self).lit_rels()),
            lit matches Some(l) ==> final(self).lit_rels().subset_of(old(self).lit_rels().insert((l, n.raw_s()))),
            lit is None ==> final(self).lit_rels() == old(self).lit_rels(),
            r matches Ok(Some(c)) ==> forall|k: int|
                0 <= k < c.cites_s().len() ==> final(self).lit_rels().contains(#[trigger] c.cites_s()[k]),
    {
        if self.br.nodes.len() > 0 {
            return Err(solver_error("assert bound: a branch-and-bound search is open"));
        }
        if idx >= self.variables.len() {
            return Err(solver_error("assert bound: no such variable"));
        }
        match lit {
            Some(l) => {
                if l == 0 || l == i32::MIN {
                    return Err(solver_error("assert bound: the literal is 0 or i32::MIN"));
                }
            },
            None => {},
        }
        proof {
            use_type_invariant(n);
        }
        let x = self.vars[idx];
        let one = rbig_one();
        let stands = match form {
            None => n.rel.terms.len() == 1 && var_eq(n.rel.terms[0].var, x) && rbig_eq(&n.rel.terms[0].coeff, &one),
            Some(k) => match self.def_matches(k, n.rel.terms.as_slice()) {
                Some(s) => var_eq(s, x),
                None => false,
            },
        };
        if !stands {
            return Err(solver_error("assert bound: the variable does not stand for the relation's terms"));
        }
        proof {
            if form is None {
                lemma_req_trans(rbig_view(n.rel.terms@[0].coeff), rbig_view(one), rone());
            }
        }
        let ghost ts = mons_view(n.rel.terms@);
        proof {
            lemma_mons_wf(n.rel.terms@);
            self.lemma_stands(idx as int, form, n.rel.terms@);
        }
        let ghost raw = n.raw@;
        if lit.is_none() {
            let ghost b0 = *self;
            self.rs.perms = Ghost(self.rs.perms@.insert(raw));
            proof {
                reveal(Basis::rs_ok);
                let p0 = b0.rs.perms@;
                let p = self.rs.perms@;
                assert forall|i: int| 0 <= i < self.vinfo().len() implies reason_wf(#[trigger] self.rs.lower@[i], p) by {
                    assert(reason_wf(b0.rs.lower@[i], p0));
                }
                assert forall|i: int| 0 <= i < self.vinfo().len() implies reason_wf(#[trigger] self.rs.upper@[i], p) by {
                    assert(reason_wf(b0.rs.upper@[i], p0));
                }
                assert forall|k: int| 0 <= k < self.rs.trail@.len() implies undo_ok(
                    #[trigger] self.rs.trail@[k],
                    self.defs(),
                    self.vars_s(),
                    p,
                    self.vinfo().len(),
                ) by {
                    assert(undo_ok(b0.rs.trail@[k], b0.defs(), b0.vars_s(), p0, b0.vinfo().len()));
                }
                assert(self.defs() =~= b0.defs());
                assert(self.rs_ok());
                assert(self.inv()) by {
                    reveal(Basis::br_ok);
                }
            }
        }
        if let Some(l) = lit {
            let ghost b0 = *self;
            self.rs.lits = Ghost(self.rs.lits@.insert((l, raw)));
            proof {
                reveal(Basis::rs_ok);
                let l0 = b0.rs.lits@;
                let l1 = self.rs.lits@;
                assert forall|i: int| 0 <= i < self.rs.lower@.len() implies lit_known(#[trigger] self.rs.lower@[i], l1) by {
                    assert(lit_known(b0.rs.lower@[i], l0));
                }
                assert forall|i: int| 0 <= i < self.rs.upper@.len() implies lit_known(#[trigger] self.rs.upper@[i], l1) by {
                    assert(lit_known(b0.rs.upper@[i], l0));
                }
                assert forall|k: int| 0 <= k < self.rs.trail@.len() implies lit_known((#[trigger] self.rs.trail@[k]).reason, l1) by {
                    assert(lit_known(b0.rs.trail@[k].reason, l0));
                }
                assert(self.defs() =~= b0.defs());
                assert(self.rs_ok());
                assert(self.inv()) by {
                    reveal(Basis::br_ok);
                }
            }
        }
        if let Some(v) = &n.bounds.lower {
            proof {
                self.lemma_norm_side(idx as int, n, BoundSide::Lower, *v);
            }
            if let Some(c) = self.assert_side_rel(idx, BoundSide::Lower, v, lit, Ghost(raw), level)? {
                return Ok(Some(c));
            }
        }
        if let Some(v) = &n.bounds.upper {
            proof {
                self.lemma_norm_side(idx as int, n, BoundSide::Upper, *v);
            }
            if let Some(c) = self.assert_side_rel(idx, BoundSide::Upper, v, lit, Ghost(raw), level)? {
                return Ok(Some(c));
            }
        }
        Ok(None)
    }

    /// Why record `idx` stands for the terms `assert_rel` checked.
    proof fn lemma_stands(&self, idx: int, form: Option<usize>, terms: Seq<Mon<RBig>>)
        requires
            self.inv(),
            0 <= idx < self.vinfo().len(),
            form is None ==> terms.len() == 1 && terms[0].var == self.vars_s()[idx] && req(rbig_view(terms[0].coeff), rone()),
            form is Some ==> exists|kk: int|
                0 <= kk < self.defs().len() && (#[trigger] self.defs()[kk]).0 == self.vars_s()[idx] && terms_req(
                    self.defs()[kk].1,
                    mons_view(terms),
                ),
        ensures
            self.stands_for(idx, mons_view(terms)),
    {
        let ts = mons_view(terms);
        lemma_mons_wf(terms);
        let x = self.vars_s()[idx];
        assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && #[trigger] defs_hold(self.defs(), y) implies req(y(x), lsum(y, ts)) by {
            lemma_val_wf(y, x);
            if form is None {
                let c = ts[0].1;
                assert(ts[0] == mon_view(terms[0]));
                let yx = y(x);
                lemma_rat_ops_wf(c, yx);
                lemma_rat_ops_wf(rzero(), rmul(c, yx));
                lemma_rv_ops(c, yx);
                lemma_rv_ops(rzero(), rmul(c, yx));
                lemma_rv_int(0);
                lemma_rv_req(c, rone());
                assert(lsum(y, ts) == radd(rsum(y, ts, 0), tval(y, ts[0])));
                assert(rv(lsum(y, ts)) == rv(yx));
                lemma_lsum_wf(y, ts);
                lemma_rv_req(yx, lsum(y, ts));
            } else {
                let kk = choose|kk: int|
                    0 <= kk < self.defs().len() && (#[trigger] self.defs()[kk]).0 == x && terms_req(self.defs()[kk].1, ts);
                let d = self.defs()[kk];
                assert(req(y(d.0), lsum(y, d.1)));
                assert(terms_wf(d.1));
                lemma_lsum_terms_req(y, d.1, ts);
                lemma_lsum_wf(y, d.1);
                lemma_lsum_wf(y, ts);
                lemma_req_trans(y(x), lsum(y, d.1), lsum(y, ts));
            }
        }
    }

    /// A side of a prepared relation's bounds is justified by its relation, for a variable that
    /// stands for its terms.
    proof fn lemma_norm_side(&self, idx: int, n: &NormRel, side: BoundSide, v: QDelta)
        requires
            self.inv(),
            0 <= idx < self.vinfo().len(),
            n.wf(),
            self.stands_for(idx, mons_view(n.rel.terms@)),
            side is Lower ==> n.bounds.lower == Some(v),
            side is Upper ==> n.bounds.upper == Some(v),
        ensures
            forall|y: spec_fn(Var) -> Rat|
                val_wf(y) && int_val(y) && defs_hold(self.defs(), y) && rel_holds(y, n.raw@) ==> #[trigger] side_sat(
                    Some(v),
                    side,
                    qof(y(self.vars_s()[idx])),
                ),
    {
        let ts = mons_view(n.rel.terms@);
        lemma_mons_wf(n.rel.terms@);
        let x = self.vars_s()[idx];
        assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && defs_hold(self.defs(), y) && rel_holds(y, n.raw@) implies #[trigger] side_sat(
            Some(v),
            side,
            qof(y(x)),
        ) by {
            assert(rel_holds(y, rel_view(n.rel)) == rel_holds(y, n.raw@));
            let l = lsum(y, ts);
            lemma_lsum_wf(y, ts);
            lemma_val_wf(y, x);
            assert(rel_view(n.rel).terms == ts);
            assert(in_qbounds(n.bounds, qof(l)));
            assert(req(y(x), l));
            lemma_qdelta_wf(v);
            lemma_req_refl(rzero());
            assert(qeq(qof(y(x)), qof(l)));
            assert(qof(y(x)).wf() && qof(l).wf());
            if side is Lower {
                lemma_qle_cong(v@, v@, qof(l), qof(y(x)));
            } else {
                lemma_qle_cong(qof(l), qof(y(x)), v@, v@);
            }
        }
    }

    /// One side of `assert_rel`: the conflict if `v` crosses the opposite bound, otherwise
    /// [`Self::put_bound`] with the reason of `lit` (or a permanent one) and `raw`.
    fn assert_side_rel(&mut self, idx: usize, side: BoundSide, v: &QDelta, lit: Option<i32>, raw: Ghost<RelV<Var>>, level: usize) -> (r:
        SolverResult<Option<Refutation>>)
        requires
            old(self).inv(),
            old(self).depth() == 0,
            idx < old(self).vinfo().len(),
            lit matches Some(l) ==> l != 0 && l != i32::MIN,
            lit matches Some(l) ==> old(self).lit_rels().contains((l, raw@)),
            lit is None ==> old(self).perms().contains(raw@),
            forall|y: spec_fn(Var) -> Rat|
                val_wf(y) && int_val(y) && defs_hold(old(self).defs(), y) && rel_holds(y, raw@) ==> #[trigger] side_sat(
                    Some(*v),
                    side,
                    qof(y(old(self).vars_s()[idx as int])),
                ),
        ensures
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).nforms() == old(self).nforms(),
            final(self).depth() == 0,
            final(self).perms() == old(self).perms(),
            final(self).lit_rels() == old(self).lit_rels(),
            r matches Ok(Some(c)) ==> c.defs_s() == final(self).defs() && c.perms_s() == final(self).perms(),
            r matches Ok(Some(c)) ==> forall|k: int|
                0 <= k < c.cites_s().len() ==> final(self).lit_rels().contains(#[trigger] c.cites_s()[k]),
    {
        proof {
            reveal(Basis::rs_ok);
        }
        let crossed = match side {
            BoundSide::Lower => crosses_upper(&self.variables[idx].bounds, v),
            BoundSide::Upper => crosses_lower(&self.variables[idx].bounds, v),
        };
        if crossed {
            let opp = match side {
                BoundSide::Lower => &self.rs.upper[idx],
                BoundSide::Upper => &self.rs.lower[idx],
            };
            let mut clause: Vec<i32> = Vec::new();
            let ghost mut cites: Seq<(i32, RelV<Var>)> = Seq::empty();
            match lit {
                Some(l) => {
                    clause.push(-l);
                    proof {
                        cites = cites.push((l, raw@));
                    }
                },
                None => {},
            }
            match &opp.why {
                Why::Untracked => {
                    return Err(solver_error("lira-inc: crossed bound has no reason"));
                },
                Why::Lit(l2) => {
                    clause.push(-*l2);
                    proof {
                        cites = cites.push((*l2, opp.rel@));
                    }
                },
                Why::Permanent => {},
            }
            proof {
                self.lemma_crossing(idx as int, side, *v, lit, raw@, clause@, cites);
                lemma_defs_ord(self.defs(), self.vars_s(), self.seen_s());
                // Both cites are known literal reasons.
                assert(self.lits_known());
                if opp.why is Lit {
                    assert(lit_known(*opp, self.rs.lits@));
                }
                assert forall|k: int| 0 <= k < cites.len() implies self.lit_rels().contains(#[trigger] cites[k]) by {}
            }
            return Ok(Some(Refutation { clause, cites: Ghost(cites), defs: Ghost(self.defs()), perms: Ghost(self.rs.perms@) }));
        }
        let why = match lit {
            Some(l) => Why::Lit(l),
            None => Why::Permanent,
        };
        let reason = Reason { why, rel: raw };
        proof {
            assert(justifies(self.defs(), self.vars_s()[idx as int], side, Some(*v), reason));
        }
        self.put_bound(idx, side, v, reason, level, lit.is_some())?;
        Ok(None)
    }

    /// The conflict of a new bound crossing the opposite one: the literal of the new bound (if
    /// any) and that of the opposite one (if it is not permanent).
    proof fn lemma_crossing(&self, idx: int, side: BoundSide, v: QDelta, lit: Option<i32>, raw: RelV<Var>, clause: Seq<i32>, cites: Seq<(i32, RelV<Var>)>)
        requires
            self.inv(),
            self.depth() == 0,
            0 <= idx < self.vinfo().len(),
            lit matches Some(l) ==> l != 0 && l != i32::MIN,
            lit is None ==> self.perms().contains(raw),
            forall|y: spec_fn(Var) -> Rat|
                val_wf(y) && int_val(y) && defs_hold(self.defs(), y) && rel_holds(y, raw) ==> #[trigger] side_sat(
                    Some(v),
                    side,
                    qof(y(self.vars_s()[idx])),
                ),
            side is Lower ==> self.vinfo()[idx].bounds.upper is Some && forall|x: QD|
                x.wf() ==> !(qle(v@, x) && #[trigger] qle(x, self.vinfo()[idx].bounds.upper->Some_0@)),
            side is Upper ==> self.vinfo()[idx].bounds.lower is Some && forall|x: QD|
                x.wf() ==> !(#[trigger] qle(self.vinfo()[idx].bounds.lower->Some_0@, x) && qle(x, v@)),
            ({
                let opp = if side is Lower {
                    self.rs.upper@[idx]
                } else {
                    self.rs.lower@[idx]
                };
                let c0: Seq<(i32, RelV<Var>)> = if lit is Some {
                    seq![(lit->Some_0, raw)]
                } else {
                    Seq::empty()
                };
                let k0: Seq<i32> = if lit is Some {
                    seq![neg(lit->Some_0)]
                } else {
                    Seq::empty()
                };
                &&& !(opp.why is Untracked)
                &&& opp.why matches Why::Lit(l2) ==> cites == c0.push((l2, opp.rel@)) && clause == k0.push(neg(l2))
                &&& opp.why is Permanent ==> cites == c0 && clause == k0
            }),
        ensures
            forall|k: int|
                0 <= k < cites.len() ==> (#[trigger] cites[k]).0 != 0 && cites[k].0 != i32::MIN && clause.contains(neg(cites[k].0)),
            only_cited(cites, clause),
            refutes(self.defs(), self.perms(), cites),
    {
        reveal(Basis::rs_ok);
        assert forall|j: int| 0 <= j < clause.len() implies is_cited(cites, #[trigger] clause[j]) by {
            assert(clause[j] == neg(cites[j].0));
        }
        let i = idx;
        let x = self.vars_s()[i];
        let st = bnds(self.vinfo());
        assert(self.root_bnds() == st);
        assert(st[i] == self.vinfo()[i].bounds);
        let opp = if side is Lower {
            self.rs.upper@[i]
        } else {
            self.rs.lower@[i]
        };
        let oside = if side is Lower {
            BoundSide::Upper
        } else {
            BoundSide::Lower
        };
        let ob = if side is Lower {
            st[i].upper
        } else {
            st[i].lower
        };
        assert(justifies(self.defs(), x, oside, ob, opp) && reason_wf(opp, self.perms()));
        assert forall|k: int| 0 <= k < cites.len() implies (#[trigger] cites[k]).0 != 0 && cites[k].0 != i32::MIN && clause.contains(neg(cites[k].0)) by {
            if lit is Some && k == 0 {
                assert(clause[0] == neg(cites[k].0));
            } else {
                assert(clause[clause.len() - 1] == neg(cites[k].0));
            }
        }
        assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && #[trigger] defs_hold(self.defs(), y) && perms_hold(self.perms(), y) implies exists|
            k: int,
        | 0 <= k < cites.len() && !rel_holds(y, #[trigger] cites[k].1) by {
            if forall|k: int| 0 <= k < cites.len() ==> rel_holds(y, #[trigger] cites[k].1) {
                // The new bound holds.
                if lit is Some {
                    assert(cites[0].1 == raw);
                } else {
                    assert(self.perms().contains(raw));
                }
                assert(rel_holds(y, raw));
                assert(side_sat(Some(v), side, qof(y(x))));
                // So does the opposite one.
                if opp.why is Permanent {
                    assert(self.perms().contains(opp.rel@));
                } else {
                    assert(cites[cites.len() - 1].1 == opp.rel@);
                }
                assert(rel_holds(y, opp.rel@));
                assert(side_sat(ob, oside, qof(y(x))));
                lemma_val_wf(y, x);
                lemma_req_refl(rzero());
                assert(qof(y(x)).wf());
            }
        }
    }

    /// Relax the bounds asserted at backtrack levels above `level`: pop the trail entries of those
    /// levels, newest first, putting back each bound together with its reason. (A
    /// branch-and-bound search open at that point, which never happens, is closed first.)
    pub fn relax_above(&mut self, level: usize)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).nforms() == old(self).nforms(),
            final(self).claims_kept(old(self)),
    {
        let ghost b00 = *self;
        loop
            invariant
                self.inv(),
                self.defs() == b00.defs(),
                self.vars_s() == b00.vars_s(),
                self.nforms() == b00.nforms(),
                self.claims_kept(&b00),
            decreases self.rs.trail@.len(),
        {
            let n = self.rs.trail.len();
            if n == 0 || self.rs.trail[n - 1].level <= level {
                break ;
            }
            if self.br.nodes.len() > 0 {
                self.branch_abort();
            }
            let ghost b0 = *self;
            let e = match self.rs.trail.pop() {
                Some(e) => e,
                None => {
                    break ;
                },
            };
            let idx = e.idx;
            let side = e.side;
            let bound = e.bound;
            let reason = e.reason;
            proof {
                reveal(Basis::rs_ok);
                assert(b0.rs.trail@[n - 1] == e);
                assert(undo_ok(e, b0.defs(), b0.vars_s(), b0.rs.perms@, b0.vinfo().len()));
            }
            let ghost r0 = reason;
            let ghost bd = bound;
            match side {
                BoundSide::Lower => {
                    self.variables[idx].bounds.lower = bound;
                    self.rs.lower[idx] = reason;
                },
                BoundSide::Upper => {
                    self.variables[idx].bounds.upper = bound;
                    self.rs.upper[idx] = reason;
                },
            }
            self.rs.last = None;
            proof {
                reveal(Basis::rs_ok);
                let i = idx as int;
                let nn = b0.vinfo().len();
                let st = bnds(self.vinfo());
                let st0 = bnds(b0.vinfo());
                let defs = self.defs();
                let vars = self.vars_s();
                let p = self.rs.perms@;
                assert(defs =~= b0.defs());
                assert(self.root_bnds() == st);
                assert(b0.root_bnds() == st0);
                assert forall|j: int| 0 <= j < nn implies justifies(defs, vars[j], BoundSide::Lower, st[j].lower, #[trigger] self.rs.lower@[j])
                    && reason_wf(self.rs.lower@[j], p) by {
                    assert(st[j] == self.vinfo()[j].bounds);
                    assert(st0[j] == b0.vinfo()[j].bounds);
                    if j != i || !(side is Lower) {
                        assert(self.rs.lower@[j] == b0.rs.lower@[j]);
                        assert(st[j].lower == st0[j].lower);
                    } else {
                        assert(st[j].lower == bd);
                        assert(self.rs.lower@[j] == r0);
                    }
                }
                assert forall|j: int| 0 <= j < nn implies justifies(defs, vars[j], BoundSide::Upper, st[j].upper, #[trigger] self.rs.upper@[j])
                    && reason_wf(self.rs.upper@[j], p) by {
                    assert(st[j] == self.vinfo()[j].bounds);
                    assert(st0[j] == b0.vinfo()[j].bounds);
                    if j != i || !(side is Upper) {
                        assert(self.rs.upper@[j] == b0.rs.upper@[j]);
                        assert(st[j].upper == st0[j].upper);
                    } else {
                        assert(st[j].upper == bd);
                        assert(self.rs.upper@[j] == r0);
                    }
                }
                assert forall|k: int| 0 <= k < self.rs.trail@.len() implies undo_ok(#[trigger] self.rs.trail@[k], defs, vars, p, nn) by {
                    assert(self.rs.trail@[k] == b0.rs.trail@[k]);
                }
                // The restored reason was a known one, on the trail.
                let l = self.rs.lits@;
                assert(lit_known(r0, l)) by {
                    assert(lit_known(b0.rs.trail@[n - 1].reason, l));
                }
                assert forall|j: int| 0 <= j < self.rs.lower@.len() implies lit_known(#[trigger] self.rs.lower@[j], l) by {
                    if j != i || !(side is Lower) {
                        assert(self.rs.lower@[j] == b0.rs.lower@[j]);
                        assert(lit_known(b0.rs.lower@[j], l));
                    }
                }
                assert forall|j: int| 0 <= j < self.rs.upper@.len() implies lit_known(#[trigger] self.rs.upper@[j], l) by {
                    if j != i || !(side is Upper) {
                        assert(self.rs.upper@[j] == b0.rs.upper@[j]);
                        assert(lit_known(b0.rs.upper@[j], l));
                    }
                }
                assert forall|k: int| 0 <= k < self.rs.trail@.len() implies lit_known((#[trigger] self.rs.trail@[k]).reason, l) by {
                    assert(self.rs.trail@[k] == b0.rs.trail@[k]);
                    assert(lit_known(b0.rs.trail@[k].reason, l));
                }
                assert(self.rs_ok());
                Self::lemma_frame(&b0, self);
            }
        }
    }

    /// [`Self::conflict`], remembered as the last conflict when no branch-and-bound search is open
    /// (the root relaxation's, which [`Self::explain`] explains).
    pub fn conflict_at_root(&mut self, row: usize) -> (r: SolverResult<Vec<BoundRef>>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).nforms() == old(self).nforms(),
            final(self).depth() == old(self).depth(),
            r matches Ok(c) ==> old(self).infeasible(c@),
            r matches Ok(c) ==> old(self).depth() == 0 ==> final(self).last_s() == Some(c@),
    {
        let c = self.conflict(row)?;
        if self.br.nodes.len() == 0 {
            let copy = copy_refs(&c);
            let ghost b0 = *self;
            proof {
                self.lemma_infeasible_int(c@);
            }
            self.rs.last = Some(copy);
            proof {
                Self::lemma_last_only(&b0, self);
            }
        }
        Ok(c)
    }

    /// The literal of the reason for the `side` bound of record `idx`, if the reason is one.
    pub fn bound_lit(&self, idx: usize, side: BoundSide) -> Option<i32> {
        let rs = match side {
            BoundSide::Lower => &self.rs.lower,
            BoundSide::Upper => &self.rs.upper,
        };
        if idx >= rs.len() {
            return None;
        }
        match &rs[idx].why {
            Why::Lit(l) => Some(*l),
            _ => None,
        }
    }

    /// The last conflict found at the root, while the bounds are those it was found for.
    pub fn last_conflict(&self) -> (r: Option<&Vec<BoundRef>>)
        ensures
            r matches Some(c) ==> self.last_s() == Some(c@),
            r is None ==> self.last_s() is None,
    {
        match &self.rs.last {
            Some(c) => Some(c),
            None => None,
        }
    }

    /// **The conflict clause of the last conflict** ([`Self::last_conflict`]): the negated
    /// literals of the reasons of both bounds of every variable the conflict cites (a superset
    /// of the bounds it cites), each once, in increasing order. `hints[k]` is the record of the
    /// `k`-th cited variable; it is checked. Verified: the literals' relations have no common
    /// integer solution that satisfies the definitions and the permanent relations. An error if
    /// there is no last conflict, if a hint is wrong, or if a cited bound has no reason.
    pub fn explain(&self, hints: &Vec<usize>) -> (r: SolverResult<Refutation>)
        requires
            self.inv(),
        ensures
            r matches Ok(c) ==> c.defs_s() == self.defs() && c.perms_s() == self.perms(),
            r is Ok ==> self.last_s() is Some,
            r matches Ok(c) ==> forall|k: int| 0 <= k < c.cites_s().len() ==> self.lit_rels().contains(#[trigger] c.cites_s()[k]),
    {
        let c = match &self.rs.last {
            Some(c) => c,
            None => {
                return Err(solver_error("explain: no conflict"));
            },
        };
        if hints.len() != c.len() {
            return Err(solver_error("explain: wrong number of hints"));
        }
        let mut clause: Vec<i32> = Vec::new();
        let mut cites: Ghost<Seq<(i32, RelV<Var>)>> = Ghost(Seq::empty());
        let ghost p = self.rs.perms@;
        let ghost ls = self.rs.lits@;
        proof {
            reveal(Basis::rs_ok);
        }
        let mut k: usize = 0;
        while k < c.len()
            invariant
                self.inv(),
                self.rs.last is Some,
                self.rs.last->Some_0@ == c@,
                self.depth() == 0,
                p == self.rs.perms@,
                ls == self.rs.lits@,
                forall|q: int| 0 <= q < cites@.len() ==> ls.contains(#[trigger] cites@[q]),
                k <= c@.len(),
                hints@.len() == c@.len(),
                sorted_strict(clause@),
                cites_in(cites@, clause@),
                only_cited(cites@, clause@),
                forall|q: int|
                    0 <= q < k ==> (#[trigger] hints@[q]) < self.vinfo().len() && self.vars_s()[hints@[q] as int] == c@[q].var
                        && covered(self.rs.lower@[hints@[q] as int], self.vinfo()[hints@[q] as int].bounds.lower, cites@) && covered(
                        self.rs.upper@[hints@[q] as int],
                        self.vinfo()[hints@[q] as int].bounds.upper,
                        cites@,
                    ),
            decreases c@.len() - k,
        {
            let i = hints[k];
            if i >= self.variables.len() || !var_eq(self.vars[i], c[k].var) {
                return Err(solver_error("explain: wrong hint"));
            }
            proof {
                reveal(Basis::rs_ok);
                assert(self.vinfo().len() == self.rs.lower@.len());
                assert(lit_known(self.rs.lower@[i as int], ls));
                assert(lit_known(self.rs.upper@[i as int], ls));
            }
            let ghost c0 = cites@;
            cites = cite(&mut clause, cites, &self.rs.lower[i], &self.variables[i].bounds.lower, Ghost(p), Ghost(ls))?;
            let ghost c1 = cites@;
            cites = cite(&mut clause, cites, &self.rs.upper[i], &self.variables[i].bounds.upper, Ghost(p), Ghost(ls))?;
            proof {
                assert(c0.is_prefix_of(cites@));
                assert forall|q: int|
                    0 <= q < k + 1 implies (#[trigger] hints@[q]) < self.vinfo().len() && self.vars_s()[hints@[q] as int] == c@[q].var
                        && covered(self.rs.lower@[hints@[q] as int], self.vinfo()[hints@[q] as int].bounds.lower, cites@) && covered(
                        self.rs.upper@[hints@[q] as int],
                        self.vinfo()[hints@[q] as int].bounds.upper,
                        cites@,
                    ) by {
                    if q < k {
                        lemma_covered_prefix(self.rs.lower@[hints@[q] as int], self.vinfo()[hints@[q] as int].bounds.lower, c0, cites@);
                        lemma_covered_prefix(self.rs.upper@[hints@[q] as int], self.vinfo()[hints@[q] as int].bounds.upper, c0, cites@);
                    } else {
                        lemma_covered_prefix(self.rs.lower@[i as int], self.vinfo()[i as int].bounds.lower, c1, cites@);
                    }
                }
            }
            k = k + 1;
        }
        proof {
            self.lemma_explain(c@, hints@, cites@);
            lemma_defs_ord(self.defs(), self.vars_s(), self.seen_s());
        }
        Ok(Refutation { clause, cites, defs: Ghost(self.defs()), perms: Ghost(p) })
    }

    /// Why [`Self::explain`]'s literals are a conflict: under a valuation satisfying all their
    /// relations (and the permanent ones), every bound of the cited variables holds, so the last
    /// conflict, an integer conflict of these bounds, would not be one.
    proof fn lemma_explain(&self, c: Seq<BoundRef>, hints: Seq<usize>, cites: Seq<(i32, RelV<Var>)>)
        requires
            self.inv(),
            self.rs.last is Some,
            self.rs.last->Some_0@ == c,
            hints.len() == c.len(),
            forall|q: int|
                0 <= q < c.len() ==> (#[trigger] hints[q]) < self.vinfo().len() && self.vars_s()[hints[q] as int] == c[q].var && covered(
                    self.rs.lower@[hints[q] as int],
                    self.vinfo()[hints[q] as int].bounds.lower,
                    cites,
                ) && covered(self.rs.upper@[hints[q] as int], self.vinfo()[hints[q] as int].bounds.upper, cites),
        ensures
            refutes(self.defs(), self.perms(), cites),
    {
        reveal(Basis::rs_ok);
        let st = bnds(self.vinfo());
        let vars = self.vars_s();
        let defs = self.defs();
        assert(self.root_bnds() == st);
        assert(self.int_infeasible(c));
        assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && #[trigger] defs_hold(defs, y) && perms_hold(self.perms(), y) implies exists|
            k: int,
        | 0 <= k < cites.len() && !rel_holds(y, #[trigger] cites[k].1) by {
            if forall|k: int| 0 <= k < cites.len() ==> rel_holds(y, #[trigger] cites[k].1) {
                assert forall|q: int| 0 <= q < c.len() implies sat_in(st, vars, y, #[trigger] c[q]) by {
                    let h = hints[q] as int;
                    assert forall|j: int| 0 <= j < st.len() && j < vars.len() && vars[j] == c[q].var implies bound_sat(
                        #[trigger] st[j],
                        c[q].side,
                        qof(y(c[q].var)),
                    ) by {
                        if j != h {
                            assert(vars[j].id != vars[h].id);
                        }
                        assert(st[h] == self.vinfo()[h].bounds);
                        let rl = self.rs.lower@[h];
                        let ru = self.rs.upper@[h];
                        assert(justifies(defs, vars[h], BoundSide::Lower, st[h].lower, rl) && reason_wf(rl, self.perms()));
                        assert(justifies(defs, vars[h], BoundSide::Upper, st[h].upper, ru) && reason_wf(ru, self.perms()));
                        lemma_covered_holds(rl, st[h].lower, cites, self.perms(), y);
                        lemma_covered_holds(ru, st[h].upper, cites, self.perms(), y);
                        if !(rl.why is Untracked) {
                            assert(side_sat(st[h].lower, BoundSide::Lower, qof(y(vars[h]))));
                        }
                        if !(ru.why is Untracked) {
                            assert(side_sat(st[h].upper, BoundSide::Upper, qof(y(vars[h]))));
                        }
                    }
                }
                assert(exists|k: int| 0 <= k < c.len() && !sat_in(st, vars, y, #[trigger] c[k]));
            }
        }
    }

    /// `x_b += T[r][col]·adj` for the basic variable `x_b` of every row `r` other than `skip`.
    /// Nothing else changes.
    fn shift_col(&mut self, col: usize, adj: &QDelta, skip: usize)
        requires
            old(self).inv(),
            col < old(self).nc(),
        ensures
            final(self).br == old(self).br,
            final(self).tableau == old(self).tableau,
            final(self).basic == old(self).basic,
            final(self).non_basic == old(self).non_basic,
            final(self).vars == old(self).vars,
            final(self).seen == old(self).seen,
            final(self).forms == old(self).forms,
            final(self).seed == old(self).seed,
            final(self).rs == old(self).rs,
            final(self).vals_fresh == old(self).vals_fresh,
            final(self).variables@.len() == old(self).variables@.len(),
            forall|i: int|
                0 <= i < final(self).variables@.len() ==> (#[trigger] final(self).variables@[i]).var == old(self).variables@[i].var
                    && final(self).variables@[i].bounds == old(self).variables@[i].bounds && final(self).variables@[i].owner
                    == old(self).variables@[i].owner,
            forall|c: int| 0 <= c < old(self).nc() ==> final(self).variables@[#[trigger] old(self).nb_s()[c] as int].val == old(
                self,
            ).variables@[old(self).nb_s()[c] as int].val,
            forall|r: int|
                0 <= r < old(self).nr() && r != skip ==> final(self).xr()(#[trigger] old(self).basic_s()[r] as int) == old(self).xr()(
                    old(self).basic_s()[r] as int,
                ) + old(self).tab().at(r, col as int) * rv(adj@.rat) && final(self).xi()(old(self).basic_s()[r] as int) == old(
                    self,
                ).xi()(old(self).basic_s()[r] as int) + old(self).tab().at(r, col as int) * rv(adj@.inf),
            0 <= skip < old(self).nr() ==> final(self).variables@[old(self).basic_s()[skip as int] as int].val == old(
                self,
            ).variables@[old(self).basic_s()[skip as int] as int].val,
    {
        let ghost b0 = *self;
        match &self.tableau {
            TableauImpl::Sparse(t) => {
                let line = t.matrix.col_line(col);
                let ghost m = line@;
                let ghost mat = t.matrix;
                let mut it = line.iter();
                let ghost all = it.remaining();
                let ghost mut n: int = 0;
                proof {
                    assert(lists(all, m));
                }
                loop
                    invariant
                        0 <= n <= all.len(),
                        it.remaining() == all.skip(n),
                        it.obeys_prophetic_iter_laws(),
                        lists(all, m),
                        mat == b0.tab(),
                        b0.inv(),
                        col < b0.nc(),
                        forall|i: usize| #[trigger] m.contains_key(i) ==> (i as int) < mat.nr() && mat.at(i as int, col as int) == rbv(m[i]),
                        self.tableau == b0.tableau,
                        self.basic == b0.basic,
                        self.non_basic == b0.non_basic,
                        self.vars == b0.vars,
                        self.seen == b0.seen,
                        self.forms == b0.forms,
                        self.seed == b0.seed,
                        self.rs == b0.rs,
                        self.vals_fresh == b0.vals_fresh,
                        self.variables@.len() == b0.variables@.len(),
                        forall|i: int|
                            0 <= i < self.variables@.len() ==> (#[trigger] self.variables@[i]).var == b0.variables@[i].var
                                && self.variables@[i].bounds == b0.variables@[i].bounds && self.variables@[i].owner
                                == b0.variables@[i].owner,
                        forall|c: int| 0 <= c < b0.nc() ==> self.variables@[#[trigger] b0.nb_s()[c] as int].val == b0.variables@[b0.nb_s()[c] as int].val,
                        forall|r: int|
                            0 <= r < b0.nr() ==> self.xr()(#[trigger] b0.basic_s()[r] as int) == b0.xr()(b0.basic_s()[r] as int) + (if seen_in(
                                all,
                                n,
                                r,
                            ) && r != skip {
                                mat.at(r, col as int)
                            } else {
                                0real
                            }) * rv(adj@.rat) && self.xi()(b0.basic_s()[r] as int) == b0.xi()(b0.basic_s()[r] as int) + (if seen_in(
                                all,
                                n,
                                r,
                            ) && r != skip {
                                mat.at(r, col as int)
                            } else {
                                0real
                            }) * rv(adj@.inf),
                        0 <= skip < b0.nr() ==> self.variables@[b0.basic_s()[skip as int] as int].val == b0.variables@[b0.basic_s()[skip as int] as int].val,
                    ensures
                        n == all.len(),
                    decreases m.dom().len() - n,
                {
                    match it.next() {
                        Some((r, a)) => {
                            let ghost rq = *r as int;
                            proof {
                                assert(all.skip(n)[0] == all[n]);
                                assert(all[n] == (r, a));
                                assert(m.contains_key(*r));
                                assert(!seen_in(all, n, rq)) by {
                                    if seen_in(all, n, rq) {
                                        let q = choose|q: int| 0 <= q < n && *all[q].0 == rq;
                                        lemma_lists_distinct(all, m, q, n);
                                    }
                                }
                            }
                            if *r != skip {
                                let bidx = self.basic[*r];
                                let ghost before = self.variables@;
                                let delta = adj.scaled(a);
                                let nv = self.variables[bidx].val.sum(&delta);
                                self.variables[bidx].val = nv;
                                proof {
                                    let k = bidx as int;
                                    lemma_qdelta_wf(*adj);
                                    lemma_qdelta_wf(before[k].val);
                                    lemma_qd_parts(delta@, adj@, adj@, rbig_view(*a));
                                    lemma_qd_parts(nv@, before[k].val@, delta@, rzero());
                                    assert(self.xr()(k) == vrs(before)(k) + rv(adj@.rat) * mat.at(rq, col as int));
                                    let (p, q1, q2) = (rv(adj@.rat), rv(adj@.inf), mat.at(rq, col as int));
                                    assert(p * q2 == q2 * p && q1 * q2 == q2 * q1) by (nonlinear_arith);
                                    assert forall|r2: int| 0 <= r2 < b0.nr() && r2 != rq implies b0.basic_s()[r2] != bidx by {}
                                    assert forall|c: int| 0 <= c < b0.nc() implies b0.nb_s()[c] != bidx by {}
                                }
                            } else {
                                proof {
                                    assert(self.variables@ == self.variables@);
                                }
                            }
                            proof {
                                assert forall|r2: int| 0 <= r2 < b0.nr() implies seen_in(all, n + 1, r2) == (seen_in(all, n, r2) || r2 == rq) by {
                                    if seen_in(all, n + 1, r2) && r2 != rq {
                                        let q = choose|q: int| 0 <= q < n + 1 && *all[q].0 == r2;
                                        assert(q != n);
                                    }
                                    if r2 == rq {
                                        assert(*all[n].0 == r2);
                                    }
                                }
                                n = n + 1;
                            }
                        },
                        None => {
                            proof {
                                assert(all.skip(n).len() == 0);
                            }
                            break ;
                        },
                    }
                }
                proof {
                    assert(b0.basic.len() == b0.basic@.len());
                    assert forall|r: int| 0 <= r < b0.nr() && !seen_in(all, n, r) implies mat.at(r, col as int) == 0real by {
                        if m.contains_key(r as usize) {
                            lemma_lists_key(all, m, r as usize);
                        }
                    }
                    let (p, q) = (rv(adj@.rat), rv(adj@.inf));
                    assert(0real * p == 0real && 0real * q == 0real) by (nonlinear_arith);
                }
            },
            TableauImpl::Dense(_) => {
                dense_shift_col(&self.tableau, &self.basic, &mut self.variables, col, adj, skip);
            },
        }
    }

    /// Move the non-basic variable of `col` to `val`, and every basic variable along with it
    /// (`x_b += T[r][col]·(val − y)`), so the assignment still satisfies every row. An error if
    /// there is no column `col`.
    pub fn update(&mut self, col: usize, val: &QDelta) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).same_but_vals(old(self)),
            final(self).fresh() == old(self).fresh(),
    {
        if col >= self.non_basic.len() {
            return Err(solver_error("update: column out of range"));
        }
        let ghost b0 = *self;
        let nb_idx = self.non_basic[col];
        let adjustment = val.difference(&self.variables[nb_idx].val);
        self.shift_col(col, &adjustment, usize::MAX);
        let ghost b1 = *self;
        self.variables[nb_idx].val = val.duplicate();
        proof {
            let n = self.vinfo().len() as int;
            let (bs, nbs, m) = (b0.basic_s(), b0.nb_s(), b0.tab());
            assert forall|i: int| 0 <= i < n implies (#[trigger] self.vinfo()[i]).var == self.vars_s()[i] by {
                assert(self.vinfo()[i].var == b1.vinfo()[i].var);
            }
            assert(self.same_but_vals(&b0)) by {
                assert forall|i: int| 0 <= i < n implies (#[trigger] self.vinfo()[i]).bounds == b0.vinfo()[i].bounds && self.vinfo()[i].owner
                    == b0.vinfo()[i].owner && self.vinfo()[i].var == b0.vinfo()[i].var by {
                    assert(self.vinfo()[i].var == b1.vinfo()[i].var);
                }
            }
            if self.vals_fresh {
                let old_v = b0.vinfo()[nb_idx as int].val;
                lemma_qdelta_wf(*val);
                lemma_qdelta_wf(old_v);
                lemma_qd_parts(adjustment@, val@, old_v@, rzero());
                assert forall|c: int| 0 <= c < b0.nc() && c != col implies self.xr()(#[trigger] nbs[c] as int) == b0.xr()(nbs[c] as int) && self.xi()(
                    nbs[c] as int,
                ) == b0.xi()(nbs[c] as int) by {
                    assert(nbs[c] != nb_idx);
                    assert(b1.variables@[nbs[c] as int].val == b0.variables@[nbs[c] as int].val);
                }
                assert forall|r: int| 0 <= r < b0.nr() implies self.xr()(#[trigger] bs[r] as int) == b0.xr()(bs[r] as int) + m.at(r, col as int)
                    * rv(adjustment@.rat) && self.xi()(bs[r] as int) == b0.xi()(bs[r] as int) + m.at(r, col as int) * rv(adjustment@.inf) by {
                    assert(bs[r] != nb_idx);
                    assert(b0.basic.len() == b0.basic@.len());
                    assert(r != usize::MAX);
                }
                lemma_shift_rows(m, bs, nbs, b0.xr(), self.xr(), col as int, rv(adjustment@.rat));
                lemma_shift_rows(m, bs, nbs, b0.xi(), self.xi(), col as int, rv(adjustment@.inf));
            }
            Self::lemma_br_keep(&b0, self);
        }
        Ok(())
    }

    /// Pivot on `(row, col)` and update the assignment: the basic variable of `row` is set to
    /// `val`, the non-basic variable of `col` moves by `θ = (val − x_b)/T[row][col]`, every other
    /// basic variable by `T[r][col]·θ`, and the two variables exchange places. The assignment
    /// still satisfies every row. An error if `(row, col)` is out of range or its entry is zero.
    pub fn pivot_and_update(&mut self, row: usize, col: usize, val: &QDelta) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).nforms() == old(self).nforms(),
            final(self).nr() == old(self).nr(),
            final(self).nc() == old(self).nc(),
            final(self).fresh() == old(self).fresh(),
    {
        if row >= self.basic.len() || col >= self.non_basic.len() {
            return Err(solver_error("pivot_and_update: position out of range"));
        }
        let ghost b0 = *self;
        let one = rbig_one();
        let a_inv = match &self.tableau {
            TableauImpl::Sparse(t) => match t.matrix.get(row, col) {
                Some(a) => {
                    if rbig_is_zero(a) {
                        return Err(solver_error("pivot_and_update: zero pivot"));
                    }
                    let ai = rbig_div(&one, a);
                    proof {
                        lemma_rbv_ops(*a, *a, *a);
                        lemma_rbv_inv(ai, *a, one);
                    }
                    ai
                },
                None => return Err(solver_error("pivot_and_update: position out of range")),
            },
            TableauImpl::Dense(_) => match dense_coef(&self.tableau, row, col) {
                Some(a) => {
                    if rbig_is_zero(&a) {
                        return Err(solver_error("pivot_and_update: zero pivot"));
                    }
                    rbig_div(&one, &a)
                },
                None => return Err(solver_error("pivot_and_update: position out of range")),
            },
        };
        let ghost ac = b0.tab().at(row as int, col as int);
        assert(ac != 0real && rbv(a_inv) == 1real / ac);
        let basic_idx = self.basic[row];
        let nb_idx = self.non_basic[col];
        // theta = (val - x_b) / a
        let diff = val.difference(&self.variables[basic_idx].val);
        let ghost dq = diff@;
        let theta = diff.scaled_owned(&a_inv);
        let ghost old_b = self.variables@[basic_idx as int].val;
        let ghost old_nb = self.variables@[nb_idx as int].val;
        // Update basic var assignment
        self.variables[basic_idx].val = val.duplicate();
        // Update non-basic var assignment and re-compute all basic variable assignments except for
        // the one of `row`
        let new_non_basic_val = self.variables[nb_idx].val.sum(&theta);
        self.variables[nb_idx].val = new_non_basic_val;
        let fresh0 = self.vals_fresh;
        self.vals_fresh = false;
        let ghost b1 = *self;
        proof {
            let n = self.vinfo().len() as int;
            assert forall|i: int| 0 <= i < n implies (#[trigger] self.vinfo()[i]).var == self.vars_s()[i] && self.vinfo()[i].bounds
                == b0.vinfo()[i].bounds && self.vinfo()[i].owner == b0.vinfo()[i].owner by {
                assert(self.vinfo()[i].var == b0.vinfo()[i].var);
            }
            Self::lemma_br_keep(&b0, self);
        }
        self.shift_col(col, &theta, row);
        self.vals_fresh = fresh0;
        proof {
            let n = self.vinfo().len() as int;
            let (bs, nbs, m) = (b0.basic_s(), b0.nb_s(), b0.tab());
            assert forall|i: int| 0 <= i < n implies (#[trigger] self.vinfo()[i]).var == self.vars_s()[i] by {
                assert(self.vinfo()[i].var == b1.vinfo()[i].var);
            }
            assert(b1.variables@[basic_idx as int].val@ == val@);
            assert(b1.variables@[nb_idx as int].val == new_non_basic_val);
            assert forall|i: int| 0 <= i < n && i != basic_idx && i != nb_idx implies #[trigger] b1.variables@[i].val == b0.variables@[i].val by {}
            if self.vals_fresh {
                lemma_qdelta_wf(*val);
                lemma_qdelta_wf(old_b);
                lemma_qdelta_wf(old_nb);
                lemma_qd_parts(dq, val@, old_b@, rzero());
                lemma_qd_parts(theta@, dq, dq, rbig_view(a_inv));
                lemma_qd_parts(new_non_basic_val@, old_nb@, theta@, rzero());
                let (tr, ti) = (rv(theta@.rat), rv(theta@.inf));
                let ia = rbv(a_inv);
                let (dr, di) = (rv(val@.rat) - rv(old_b@.rat), rv(val@.inf) - rv(old_b@.inf));
                assert(ac * tr == dr && ac * ti == di) by (nonlinear_arith)
                    requires
                        tr == dr * ia,
                        ti == di * ia,
                        ia == 1real / ac,
                        ac != 0real,
                ;
                assert(basic_idx != nb_idx);
                assert(bs[row as int] == basic_idx && nbs[col as int] == nb_idx);
                assert(self.variables@[nb_idx as int].val == b1.variables@[nb_idx as int].val);
                assert forall|c: int| 0 <= c < b0.nc() && c != col implies self.xr()(#[trigger] nbs[c] as int) == b0.xr()(nbs[c] as int) && self.xi()(
                    nbs[c] as int,
                ) == b0.xi()(nbs[c] as int) by {
                    assert(nbs[c] != nb_idx);
                    assert(nbs[c] != basic_idx);
                    assert(self.variables@[nbs[c] as int].val == b1.variables@[nbs[c] as int].val);
                    assert(b1.variables@[nbs[c] as int].val == b0.variables@[nbs[c] as int].val);
                }
                assert forall|r: int| 0 <= r < b0.nr() implies self.xr()(#[trigger] bs[r] as int) == b0.xr()(bs[r] as int) + m.at(r, col as int)
                    * tr && self.xi()(bs[r] as int) == b0.xi()(bs[r] as int) + m.at(r, col as int) * ti by {
                    assert(bs[r] != nb_idx);
                    if r != row {
                        assert(bs[r] != basic_idx);
                        assert(b1.variables@[bs[r] as int].val == b0.variables@[bs[r] as int].val);
                        assert(self.xr()(bs[r] as int) == b1.xr()(bs[r] as int) + b1.tab().at(r, col as int) * tr);
                    } else {
                        assert(self.variables@[basic_idx as int].val == b1.variables@[basic_idx as int].val);
                    }
                }
                lemma_shift_rows(m, bs, nbs, b0.xr(), self.xr(), col as int, tr);
                lemma_shift_rows(m, bs, nbs, b0.xi(), self.xi(), col as int, ti);
            }
            assert forall|i: int| 0 <= i < n implies (#[trigger] self.vinfo()[i]).bounds == b0.vinfo()[i].bounds by {
                assert(self.vinfo()[i].bounds == b1.vinfo()[i].bounds);
            }
            Self::lemma_br_keep(&b0, self);
        }
        match self.pivot(row, col) {
            Ok(()) => Ok(()),
            Err(e) => Err(solver_error_of(e)),
        }
    }

    /// The value of row `r`'s linear form under the current assignment, `Σ_c T[r][c]·v(y_c)`.
    pub fn row_value(&self, r: usize) -> (v: QDelta)
        requires
            self.inv(),
            r < self.nr(),
        ensures
            rv(v@.rat) == sumr(row_terms(row_coefs(self.tab(), r as int), colx(self.nb_s(), self.xr())), self.nc()),
            rv(v@.inf) == sumr(row_terms(row_coefs(self.tab(), r as int), colx(self.nb_s(), self.xi())), self.nc()),
    {
        match &self.tableau {
            TableauImpl::Sparse(t) => {
                let line = t.matrix.row_line(r);
                let ghost m = line@;
                let ghost mat = t.matrix;
                let ghost nc = self.nc();
                let ghost fr = row_terms(row_coefs(mat, r as int), colx(self.nb_s(), self.xr()));
                let ghost fi = row_terms(row_coefs(mat, r as int), colx(self.nb_s(), self.xi()));
                let mut acc = QDelta::zero_value();
                let mut it = line.iter();
                let ghost all = it.remaining();
                let ghost mut n: int = 0;
                proof {
                    assert(lists(all, m));
                    lemma_qd_parts(acc@, qzero(), qzero(), rzero());
                    lemma_rv_int(0);
                    lemma_part_zero(fr, all, nc);
                    lemma_part_zero(fi, all, nc);
                }
                loop
                    invariant
                        0 <= n <= all.len(),
                        it.remaining() == all.skip(n),
                        it.obeys_prophetic_iter_laws(),
                        lists(all, m),
                        mat == self.tab(),
                        self.inv(),
                        r < self.nr(),
                        nc == self.nc(),
                        fr == row_terms(row_coefs(mat, r as int), colx(self.nb_s(), self.xr())),
                        fi == row_terms(row_coefs(mat, r as int), colx(self.nb_s(), self.xi())),
                        forall|j: usize| #[trigger] m.contains_key(j) ==> (j as int) < mat.nc() && mat.at(r as int, j as int) == rbv(m[j]),
                        rv(acc@.rat) == sumr(part(fr, all, n), nc),
                        rv(acc@.inf) == sumr(part(fi, all, n), nc),
                    ensures
                        n == all.len(),
                    decreases m.dom().len() - n,
                {
                    match it.next() {
                        Some((c, a)) => {
                            proof {
                                assert(all.skip(n)[0] == all[n]);
                                assert(all[n] == (c, a));
                                assert(m.contains_key(*c));
                            }
                            let ghost a0 = acc@;
                            let v = &self.variables[self.non_basic[*c]].val;
                            let t = v.scaled(a);
                            acc.add_in_place(&t);
                            proof {
                                lemma_qdelta_wf(*v);
                                lemma_qd_parts(t@, v@, v@, rbig_view(*a));
                                lemma_qd_parts(acc@, a0, t@, rzero());
                                lemma_part_step(fr, all, m, n, nc);
                                lemma_part_step(fi, all, m, n, nc);
                                let (p, q, w) = (rv(v@.rat), rv(v@.inf), rbv(*a));
                                assert(p * w == w * p && q * w == w * q) by (nonlinear_arith);
                                n = n + 1;
                            }
                        },
                        None => {
                            proof {
                                assert(all.skip(n).len() == 0);
                            }
                            break ;
                        },
                    }
                }
                proof {
                    assert forall|c: int| 0 <= c < nc && !m.contains_key(c as usize) implies #[trigger] fr(c) == 0real && fi(c) == 0real by {
                        let (p, q) = (colx(self.nb_s(), self.xr())(c), colx(self.nb_s(), self.xi())(c));
                        assert(0real * p == 0real && 0real * q == 0real) by (nonlinear_arith);
                    }
                    lemma_part_full(fr, all, m, nc);
                    lemma_part_full(fi, all, m, nc);
                }
                acc
            },
            TableauImpl::Dense(_) => dense_row_value(&self.tableau, &self.non_basic, &self.variables, r),
        }
    }

    /// Set the value of every basic variable to the value of its row, so the assignment
    /// satisfies every row.
    pub fn recompute_basics(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).fresh(),
            final(self).same_but_vals(old(self)),
    {
        let ghost b0 = *self;
        self.vals_fresh = false;
        proof {
            Self::lemma_br_keep(&b0, self);
        }
        let mut row: usize = 0;
        while row < self.basic.len()
            invariant
                row <= b0.nr(),
                b0.inv(),
                self.inv(),
                !self.vals_fresh,
                self.same_but_vals(&b0),
                self.tableau == b0.tableau,
                self.basic == b0.basic,
                self.non_basic == b0.non_basic,
                self.vars == b0.vars,
                self.seen == b0.seen,
                self.forms == b0.forms,
                self.seed == b0.seed,
                self.rs == b0.rs,
                forall|c: int| 0 <= c < b0.nc() ==> self.variables@[#[trigger] b0.nb_s()[c] as int].val == b0.variables@[b0.nb_s()[c] as int].val,
                forall|r: int| 0 <= r < row ==> #[trigger] row_holds_x(self.tab(), self.basic_s(), self.nb_s(), self.xr(), r)
                    && row_holds_x(self.tab(), self.basic_s(), self.nb_s(), self.xi(), r),
            decreases b0.nr() - row,
        {
            let v = self.row_value(row);
            let bidx = self.basic[row];
            let ghost before = *self;
            self.variables[bidx].val = v;
            proof {
                let n = self.vinfo().len() as int;
                let (bs, nbs, m) = (b0.basic_s(), b0.nb_s(), b0.tab());
                assert forall|c: int| 0 <= c < b0.nc() implies self.variables@[#[trigger] nbs[c] as int].val == b0.variables@[nbs[c] as int].val by {
                    assert(nbs[c] != bidx);
                }
                assert forall|i: int| 0 <= i < n implies (#[trigger] self.vinfo()[i]).var == self.vars_s()[i] by {
                    assert(self.vinfo()[i].var == before.vinfo()[i].var);
                }
                assert(self.same_but_vals(&b0)) by {
                    assert forall|i: int| 0 <= i < n implies (#[trigger] self.vinfo()[i]).bounds == b0.vinfo()[i].bounds
                        && self.vinfo()[i].owner == b0.vinfo()[i].owner && self.vinfo()[i].var == b0.vinfo()[i].var by {
                        assert(self.vinfo()[i].var == before.vinfo()[i].var);
                    }
                }
                assert forall|c: int| 0 <= c < m.nc() implies #[trigger] colx(nbs, self.xr())(c) == colx(nbs, before.xr())(c)
                    && colx(nbs, self.xi())(c) == colx(nbs, before.xi())(c) by {
                    assert(nbs[c] != bidx);
                }
                lemma_sumr_ext(row_terms(row_coefs(m, row as int), colx(nbs, self.xr())), row_terms(row_coefs(m, row as int), colx(nbs, before.xr())), m.nc());
                lemma_sumr_ext(row_terms(row_coefs(m, row as int), colx(nbs, self.xi())), row_terms(row_coefs(m, row as int), colx(nbs, before.xi())), m.nc());
                assert forall|r: int| 0 <= r < row + 1 implies #[trigger] row_holds_x(self.tab(), self.basic_s(), self.nb_s(), self.xr(), r)
                    && row_holds_x(self.tab(), self.basic_s(), self.nb_s(), self.xi(), r) by {
                    if r < row {
                        assert(row_holds_x(m, bs, nbs, before.xr(), r));
                        assert(row_holds_x(m, bs, nbs, before.xi(), r));
                        assert(bs[r] != bidx);
                        lemma_sumr_ext(row_terms(row_coefs(m, r), colx(nbs, self.xr())), row_terms(row_coefs(m, r), colx(nbs, before.xr())), m.nc());
                        lemma_sumr_ext(row_terms(row_coefs(m, r), colx(nbs, self.xi())), row_terms(row_coefs(m, r), colx(nbs, before.xi())), m.nc());
                    }
                }
                Self::lemma_br_keep(&b0, self);
            }
            row = row + 1;
        }
        let ghost pre = *self;
        proof {
            assert(row == b0.nr());
            assert forall|r: int| 0 <= r < pre.nr() implies #[trigger] row_holds_x(pre.tab(), pre.basic_s(), pre.nb_s(), pre.xi(), r)
                && row_holds_x(pre.tab(), pre.basic_s(), pre.nb_s(), pre.xr(), r) by {
                assert(row_holds_x(pre.tab(), pre.basic_s(), pre.nb_s(), pre.xr(), r));
            }
            assert(pre.vals_ok());
        }
        self.vals_fresh = true;
        proof {
            assert(self.tab() == pre.tab() && self.vinfo() == pre.vinfo());
            assert(self.vals_ok());
            assert(shape_ok(self.tab(), self.basic_s(), self.nb_s(), self.vars_s()));
            assert(defs_wf(self.defs(), self.vars_s(), self.seen_s()));
            assert(rows_ok(self.tab(), self.basic_s(), self.nb_s(), self.vars_s(), self.defs()));
            assert(owners_distinct(self.basic_s(), self.nb_s()));
            Self::lemma_br_keep(&b0, self);
        }
    }

    /// Set the non-basic variable of each column `c < vals.len()` to `vals[c]`, then every basic
    /// variable to the value of its row ([`Self::recompute_basics`]).
    pub fn set_non_basic_values(&mut self, vals: Vec<QDelta>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).fresh(),
            final(self).same_but_vals(old(self)),
    {
        let ghost b0 = *self;
        self.vals_fresh = false;
        proof {
            Self::lemma_br_keep(&b0, self);
        }
        let mut vals = vals;
        let mut c = vals.len();
        while c > 0
            invariant
                c == vals@.len(),
                b0.inv(),
                self.inv(),
                !self.vals_fresh,
                self.same_but_vals(&b0),
                self.tableau == b0.tableau,
                self.basic == b0.basic,
                self.non_basic == b0.non_basic,
                self.vars == b0.vars,
                self.seen == b0.seen,
                self.forms == b0.forms,
                self.seed == b0.seed,
                self.rs == b0.rs,
            decreases c,
        {
            c = c - 1;
            match vals.pop() {
                Some(v) => {
                    if c < self.non_basic.len() {
                        let idx = self.non_basic[c];
                        let ghost before = *self;
                        self.variables[idx].val = v;
                        proof {
                            let n = self.vinfo().len() as int;
                            assert forall|i: int| 0 <= i < n implies (#[trigger] self.vinfo()[i]).var == self.vars_s()[i] by {
                                assert(self.vinfo()[i].var == before.vinfo()[i].var);
                            }
                            assert(self.same_but_vals(&b0)) by {
                                assert forall|i: int| 0 <= i < n implies (#[trigger] self.vinfo()[i]).bounds == b0.vinfo()[i].bounds
                                    && self.vinfo()[i].owner == b0.vinfo()[i].owner && self.vinfo()[i].var == b0.vinfo()[i].var by {
                                    assert(self.vinfo()[i].var == before.vinfo()[i].var);
                                }
                            }
                            Self::lemma_br_keep(&b0, self);
                        }
                    }
                },
                None => {
                    break ;
                },
            }
        }
        self.recompute_basics();
    }

    /// The valuation `y` satisfies the bound `b` cites: the `b.side` bound of every variable
    /// index whose variable is `b.var`.
    pub open spec fn cited_sat(&self, y: spec_fn(Var) -> Rat, b: BoundRef) -> bool {
        forall|j: int|
            0 <= j < self.vinfo().len() && (#[trigger] self.vinfo()[j]).var == b.var ==> bound_sat(self.vinfo()[j].bounds, b.side, qof(y(b.var)))
    }

    /// **The bounds `c` are infeasible**: no rational valuation that satisfies the definitions
    /// satisfies every bound in `c`.
    pub open spec fn infeasible(&self, c: Seq<BoundRef>) -> bool {
        forall|y: spec_fn(Var) -> Rat|
            val_wf(y) && #[trigger] defs_hold(self.defs(), y) ==> exists|k: int| 0 <= k < c.len() && !self.cited_sat(y, #[trigger] c[k])
    }

    /// Citing more bounds keeps them infeasible: the incremental front end cites both bounds of
    /// every variable in a conflict, a superset of what [`Self::conflict`] returns.
    pub proof fn lemma_infeasible_superset(&self, c: Seq<BoundRef>, c2: Seq<BoundRef>)
        requires
            self.infeasible(c),
            forall|k: int| 0 <= k < c.len() ==> c2.contains(#[trigger] c[k]),
        ensures
            self.infeasible(c2),
    {
        assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && #[trigger] defs_hold(self.defs(), y) implies exists|k: int|
            0 <= k < c2.len() && !self.cited_sat(y, #[trigger] c2[k]) by {
            let k = choose|k: int| 0 <= k < c.len() && !self.cited_sat(y, #[trigger] c[k]);
            assert(c2.contains(c[k]));
            let k2 = choose|k2: int| 0 <= k2 < c2.len() && c2[k2] == c[k];
            assert(!self.cited_sat(y, c2[k2]));
        }
    }

    /// What the conflict of `row` checked for column `c` (with the basic variable below its
    /// lower bound if `below`, above its upper bound otherwise): unless the coefficient is zero,
    /// the non-basic variable is at (or past) the bound that blocks it, and `out` cites it.
    pub open spec fn col_checked(&self, out: Seq<BoundRef>, row: int, c: int, below: bool) -> bool {
        let a = self.tab().at(row, c);
        let i = self.nb_s()[c] as int;
        let v = self.vinfo()[i];
        a != 0real ==> if (a > 0real) == below {
            &&& v.bounds.upper is Some
            &&& qle(v.bounds.upper->Some_0@, v.val@)
            &&& out.contains(BoundRef { var: v.var, side: BoundSide::Upper })
        } else {
            &&& v.bounds.lower is Some
            &&& qle(v.val@, v.bounds.lower->Some_0@)
            &&& out.contains(BoundRef { var: v.var, side: BoundSide::Lower })
        }
    }

    /// **The Farkas argument for a conflict row** (`sundance_spec::farkas`): the basic variable
    /// of `row` is below its lower bound (`below`) or above its upper bound, `out` cites that
    /// bound and every column passed the check, so the cited bounds are infeasible.
    proof fn lemma_conflict(&self, out: Seq<BoundRef>, row: int, below: bool)
        requires
            self.inv(),
            self.fresh(),
            0 <= row < self.nr(),
            ({
                let v = self.vinfo()[self.basic_s()[row] as int];
                if below {
                    &&& v.bounds.lower is Some
                    &&& qlt(v.val@, v.bounds.lower->Some_0@)
                    &&& out.contains(BoundRef { var: v.var, side: BoundSide::Lower })
                } else {
                    &&& v.bounds.upper is Some
                    &&& qlt(v.bounds.upper->Some_0@, v.val@)
                    &&& out.contains(BoundRef { var: v.var, side: BoundSide::Upper })
                }
            }),
            forall|c: int| 0 <= c < self.nc() ==> #[trigger] self.col_checked(out, row, c, below),
        ensures
            self.infeasible(out),
    {
        let m = self.tab();
        let (bs, nbs, vars) = (self.basic_s(), self.nb_s(), self.vars_s());
        let n = self.nc();
        let bidx = bs[row] as int;
        let bv = self.vinfo()[bidx];
        let a = row_coefs(m, row);
        let (vr, vi) = (colx(nbs, self.xr()), colx(nbs, self.xi()));
        assert(row_holds_x(m, bs, nbs, self.xr(), row));
        assert(row_holds_x(m, bs, nbs, self.xi(), row));
        assert(bv.var == vars[bidx]);
        lemma_qdelta_wf(bv.val);
        assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && #[trigger] defs_hold(self.defs(), y) implies exists|k: int|
            0 <= k < out.len() && !self.cited_sat(y, #[trigger] out[k]) by {
            if forall|k: int| 0 <= k < out.len() ==> self.cited_sat(y, #[trigger] out[k]) {
                assert(row_holds(m, bs, nbs, vars, y, row));
                let yc = col_vals(nbs, vars, y);
                let y0 = rv(y(vars[bidx]));
                let yb = y(bv.var);
                assert(yb.wf());
                lemma_qof_rv(yb);
                // Each column's term.
                assert forall|c: int| 0 <= c < n implies (if below {
                    ple(a(c) * #[trigger] yc(c), 0real, a(c) * vr(c), a(c) * vi(c))
                } else {
                    ple(a(c) * vr(c), a(c) * vi(c), a(c) * yc(c), 0real)
                }) by {
                    let i = nbs[c] as int;
                    let v = self.vinfo()[i];
                    assert(self.col_checked(out, row, c, below));
                    assert(v.var == vars[i]);
                    let yv = y(v.var);
                    assert(yv.wf());
                    lemma_qof_rv(yv);
                    lemma_qdelta_wf(v.val);
                    assert(yc(c) == rv(yv));
                    assert(vr(c) == rv(v.val@.rat) && vi(c) == rv(v.val@.inf));
                    if a(c) == 0real {
                        let (p, q, w) = (yc(c), vr(c), vi(c));
                        assert(0real * p == 0real && 0real * q == 0real && 0real * w == 0real) by (nonlinear_arith);
                    } else {
                        let side = if (a(c) > 0real) == below { BoundSide::Upper } else { BoundSide::Lower };
                        let br = BoundRef { var: v.var, side };
                        assert(out.contains(br));
                        let k = choose|k: int| 0 <= k < out.len() && out[k] == br;
                        assert(self.cited_sat(y, out[k]));
                        assert(bound_sat(v.bounds, side, qof(yv)));
                        if (a(c) > 0real) == below {
                            let u = v.bounds.upper->Some_0;
                            lemma_qdelta_wf(u);
                            lemma_qle_ple(qof(yv), u@);
                            lemma_qle_ple(u@, v.val@);
                            if below {
                                lemma_col_below(a(c), yc(c), rv(u@.rat), rv(u@.inf), vr(c), vi(c));
                            } else {
                                lemma_col_above(a(c), yc(c), rv(u@.rat), rv(u@.inf), vr(c), vi(c));
                            }
                        } else {
                            let l = v.bounds.lower->Some_0;
                            lemma_qdelta_wf(l);
                            lemma_qle_ple(l@, qof(yv));
                            lemma_qle_ple(v.val@, l@);
                            if below {
                                lemma_col_below(a(c), yc(c), rv(l@.rat), rv(l@.inf), vr(c), vi(c));
                            } else {
                                lemma_col_above(a(c), yc(c), rv(l@.rat), rv(l@.inf), vr(c), vi(c));
                            }
                        }
                    }
                }
                // The basic variable's bound.
                assert(self.xr()(bidx) == rv(bv.val@.rat) && self.xi()(bidx) == rv(bv.val@.inf));
                if below {
                    let l = bv.bounds.lower->Some_0;
                    lemma_qdelta_wf(l);
                    let k = choose|k: int| 0 <= k < out.len() && out[k] == BoundRef { var: bv.var, side: BoundSide::Lower };
                    assert(self.cited_sat(y, out[k]));
                    assert(bound_sat(bv.bounds, BoundSide::Lower, qof(yb)));
                    lemma_qle_ple(l@, qof(yb));
                    lemma_qle_total(bv.val@, l@);
                    lemma_qle_ple(l@, bv.val@);
                    lemma_farkas_below(a, n, vr, vi, self.xr()(bidx), self.xi()(bidx), yc, y0, rv(l@.rat), rv(l@.inf));
                } else {
                    let u = bv.bounds.upper->Some_0;
                    lemma_qdelta_wf(u);
                    let k = choose|k: int| 0 <= k < out.len() && out[k] == BoundRef { var: bv.var, side: BoundSide::Upper };
                    assert(self.cited_sat(y, out[k]));
                    assert(bound_sat(bv.bounds, BoundSide::Upper, qof(yb)));
                    lemma_qle_ple(qof(yb), u@);
                    lemma_qle_total(u@, bv.val@);
                    lemma_qle_ple(bv.val@, u@);
                    lemma_farkas_above(a, n, vr, vi, self.xr()(bidx), self.xi()(bidx), yc, y0, rv(u@.rat), rv(u@.inf));
                }
            }
        }
    }

    /// **The conflict of a row** whose basic variable is outside one of its bounds and cannot be
    /// moved back by its row: that bound, and, for each non-basic variable of the row, the bound
    /// that blocks it (below a lower bound: `U(y)` if the coefficient is positive, `L(y)` if it
    /// is negative; above an upper bound: the other way around). Verified: the cited bounds are
    /// infeasible together with the definitions (the Farkas argument, `lemma_conflict`). An
    /// error if the basic variable is within its bounds, if a non-basic variable is not at the
    /// bound it is cited for, or if the assignment has not been recomputed since a restore.
    pub fn conflict(&self, row: usize) -> (r: SolverResult<Vec<BoundRef>>)
        requires
            self.inv(),
        ensures
            r matches Ok(c) ==> self.infeasible(c@),
    {
        if row >= self.basic.len() {
            return Err(solver_error("compute_conflict: expected basic variable"));
        }
        let bv = &self.variables[self.basic[row]];
        let below = match &bv.bounds.lower {
            Some(l) => matches!(bv.val.compare(l), std::cmp::Ordering::Less),
            None => false,
        };
        let above = match &bv.bounds.upper {
            Some(u) => matches!(bv.val.compare(u), std::cmp::Ordering::Greater),
            None => false,
        };
        if !below && !above {
            return Err(solver_error("compute_conflict: expected basic variable that violates its bounds"));
        }
        let mut out: Vec<BoundRef> = Vec::new();
        out.push(if below {
            BoundRef { var: bv.var, side: BoundSide::Lower }
        } else {
            BoundRef { var: bv.var, side: BoundSide::Upper }
        });
        let ghost first = out@[0];
        match &self.tableau {
            TableauImpl::Sparse(t) => {
                if !self.vals_fresh {
                    return Err(solver_error("compute_conflict: the assignment was not recomputed"));
                }
                let zero = rbig_zero();
                let line = t.matrix.row_line(row);
                let ghost m = line@;
                let ghost mat = t.matrix;
                let mut it = line.iter();
                let ghost all = it.remaining();
                let ghost mut n: int = 0;
                proof {
                    assert(lists(all, m));
                }
                loop
                    invariant
                        0 <= n <= all.len(),
                        it.remaining() == all.skip(n),
                        it.obeys_prophetic_iter_laws(),
                        lists(all, m),
                        mat == self.tab(),
                        self.inv(),
                        row < self.nr(),
                        req(rbig_view(zero), rzero()),
                        forall|j: usize| #[trigger] m.contains_key(j) ==> (j as int) < mat.nc() && mat.at(row as int, j as int) == rbv(m[j]),
                        out@.len() >= 1,
                        out@[0] == first,
                        forall|c: int| 0 <= c < self.nc() && seen_in(all, n, c) ==> #[trigger] self.col_checked(out@, row as int, c, below),
                    ensures
                        n == all.len(),
                    decreases m.dom().len() - n,
                {
                    match it.next() {
                        Some((c, a)) => {
                            proof {
                                assert(all.skip(n)[0] == all[n]);
                                assert(all[n] == (c, a));
                                assert(m.contains_key(*c));
                            }
                            let ghost out0 = out@;
                            let nv = &self.variables[self.non_basic[*c]];
                            if rbig_is_zero(a) {
                                // A zero coefficient contributes nothing; cite what the unverified
                                // code cited.
                                out.push(if below {
                                    BoundRef { var: nv.var, side: BoundSide::Lower }
                                } else {
                                    BoundRef { var: nv.var, side: BoundSide::Upper }
                                });
                                proof {
                                    lemma_rbv_ops(*a, *a, *a);
                                }
                            } else {
                                let pos = matches!(rbig_cmp(a, &zero), std::cmp::Ordering::Greater);
                                proof {
                                    lemma_rbv_ops(*a, *a, *a);
                                    lemma_rv_le(rbig_view(zero), rbig_view(*a));
                                    lemma_rv_req(rbig_view(zero), rzero());
                                    lemma_rv_int(0);
                                    lemma_rv_req(rbig_view(zero), rbig_view(*a));
                                    assert(pos == (rbv(*a) > 0real));
                                }
                                if pos == below {
                                    let ok = match &nv.bounds.upper {
                                        Some(u) => !matches!(u.compare(&nv.val), std::cmp::Ordering::Greater),
                                        None => false,
                                    };
                                    if !ok {
                                        return Err(solver_error("compute_conflict: a non-basic variable is not at its upper bound"));
                                    }
                                    proof {
                                        let u = nv.bounds.upper->Some_0;
                                        lemma_qle_total(u@, nv.val@);
                                    }
                                    out.push(BoundRef { var: nv.var, side: BoundSide::Upper });
                                } else {
                                    let ok = match &nv.bounds.lower {
                                        Some(l) => !matches!(nv.val.compare(l), std::cmp::Ordering::Greater),
                                        None => false,
                                    };
                                    if !ok {
                                        return Err(solver_error("compute_conflict: a non-basic variable is not at its lower bound"));
                                    }
                                    proof {
                                        let l = nv.bounds.lower->Some_0;
                                        lemma_qle_total(nv.val@, l@);
                                    }
                                    out.push(BoundRef { var: nv.var, side: BoundSide::Lower });
                                }
                            }
                            proof {
                                let cq = *c as int;
                                assert(out@[out@.len() - 1] == out@.last());
                                assert forall|x: BoundRef| out0.contains(x) implies out@.contains(x) by {
                                    let k = choose|k: int| 0 <= k < out0.len() && out0[k] == x;
                                    assert(out@[k] == x);
                                }
                                assert(out@.contains(out@.last())) by {
                                    assert(out@[out@.len() - 1] == out@.last());
                                }
                                assert forall|c2: int| 0 <= c2 < self.nc() && seen_in(all, n + 1, c2) implies #[trigger] self.col_checked(
                                    out@,
                                    row as int,
                                    c2,
                                    below,
                                ) by {
                                    if c2 == cq {
                                        assert(self.nb_s()[cq] == self.non_basic@[cq]);
                                    } else {
                                        let q = choose|q: int| 0 <= q < n + 1 && *all[q].0 == c2;
                                        assert(q != n);
                                        assert(seen_in(all, n, c2));
                                        assert(self.col_checked(out0, row as int, c2, below));
                                    }
                                }
                                n = n + 1;
                            }
                        },
                        None => {
                            proof {
                                assert(all.skip(n).len() == 0);
                            }
                            break ;
                        },
                    }
                }
                proof {
                    assert forall|c: int| 0 <= c < self.nc() implies #[trigger] self.col_checked(out@, row as int, c, below) by {
                        if m.contains_key(c as usize) {
                            lemma_lists_key(all, m, c as usize);
                        }
                    }
                    let bvq = self.vinfo()[self.basic_s()[row as int] as int];
                    assert(out@.contains(first)) by {
                        assert(out@[0] == first);
                    }
                    if below {
                        let l = bvq.bounds.lower->Some_0;
                        lemma_qle_total(bvq.val@, l@);
                    } else {
                        let u = bvq.bounds.upper->Some_0;
                        lemma_qle_total(u@, bvq.val@);
                    }
                    self.lemma_conflict(out@, row as int, below);
                }
            },
            TableauImpl::Dense(_) => {
                let mut rest = dense_conflict(&self.tableau, &self.non_basic, &self.variables, row, below);
                out.append(&mut rest);
            },
        }
        Ok(out)
    }

    /// Build the basis of the rows `basic[r] = Σ_c equations[r][c]·non_basic[c]` over the
    /// given variable records, numbered non-basic first. Every variable id must be distinct (and
    /// below `usize::MAX`); otherwise this is an error. The values of the basic variables are
    /// computed from their rows (sparse tableau only; the dense one keeps the given values).
    pub fn from_eqs(
        kind: TableauKind,
        basic_info: Vec<VarInfo<QDelta>>,
        non_basic_info: Vec<VarInfo<QDelta>>,
        equations: &Vec<Vec<RBig>>,
    ) -> (r: SolverResult<Basis>)
        ensures
            r matches Ok(b) ==> (kind is Sparse ==> b.inv() && b.fresh()) && b.nr() == basic_info@.len() && b.nc()
                == non_basic_info@.len() && b.nforms() == 0,
            // Nothing is asserted yet, and the slacks of the definitions are the basic variables.
            r matches Ok(b) ==> b.perms() == Set::<RelV<Var>>::empty() && b.lit_rels() == Set::<(i32, RelV<Var>)>::empty(),
            r matches Ok(b) ==> b.defs().len() == basic_info@.len() && forall|k: int|
                0 <= k < b.defs().len() ==> (#[trigger] b.defs()[k]).0 == basic_info@[k].var,
    {
        let mut basic_vars: Vec<Var> = Vec::new();
        let mut i: usize = 0;
        while i < basic_info.len()
            invariant
                i <= basic_info@.len(),
                basic_vars@.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] basic_vars@[k] == basic_info@[k].var,
            decreases basic_info@.len() - i,
        {
            basic_vars.push(basic_info[i].var);
            i = i + 1;
        }
        let mut non_basic_vars: Vec<Var> = Vec::new();
        let mut i: usize = 0;
        while i < non_basic_info.len()
            invariant
                i <= non_basic_info@.len(),
                non_basic_vars@.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] non_basic_vars@[k] == non_basic_info@[k].var,
            decreases non_basic_info@.len() - i,
        {
            non_basic_vars.push(non_basic_info[i].var);
            i = i + 1;
        }
        let ghost bi = basic_info@;
        let ghost nbi = non_basic_info@;
        let mut variables = non_basic_info;
        let mut basic_info = basic_info;
        variables.append(&mut basic_info);
        proof {
            assert(variables@ == nbi + bi);
            assert forall|k: int| 0 <= k < variables@.len() implies (#[trigger] variables@[k]).var == (non_basic_vars@ + basic_vars@)[k] by {
                if k < nbi.len() {
                    assert(variables@[k] == nbi[k]);
                } else {
                    assert(variables@[k] == bi[k - nbi.len()]);
                }
            }
        }
        let mut b = Self::from_vars(kind, &basic_vars, &non_basic_vars, equations, variables)?;
        if let TableauKind::Sparse = kind {
            b.recompute_basics();
        }
        Ok(b)
    }

    /// [`Self::from_eqs`] with the variables given separately from their records.
    fn from_vars(
        kind: TableauKind,
        basic_vars: &Vec<Var>,
        non_basic_vars: &Vec<Var>,
        equations: &Vec<Vec<RBig>>,
        variables: Vec<VarInfo<QDelta>>,
    ) -> (r: SolverResult<Basis>)
        requires
            variables@.len() == non_basic_vars@.len() + basic_vars@.len(),
            forall|k: int| 0 <= k < variables@.len() ==> (#[trigger] variables@[k]).var == (non_basic_vars@ + basic_vars@)[k],
        ensures
            r matches Ok(b) ==> (kind is Sparse ==> b.inv()) && b.nr() == basic_vars@.len() && b.nc() == non_basic_vars@.len()
                && b.nforms() == 0 && b.vars_s() == non_basic_vars@ + basic_vars@,
            r matches Ok(b) ==> b.perms() == Set::<RelV<Var>>::empty() && b.lit_rels() == Set::<(i32, RelV<Var>)>::empty(),
            r matches Ok(b) ==> b.defs().len() == basic_vars@.len() && forall|k: int|
                0 <= k < b.defs().len() ==> (#[trigger] b.defs()[k]).0 == basic_vars@[k],
    {
        let nrows = basic_vars.len();
        let ncols = non_basic_vars.len();
        if nrows == 0 || ncols == 0 || equations.len() != nrows || ncols > usize::MAX - nrows {
            return Err(solver_error("from_eqs: bad dimensions"));
        }
        // The variables, non-basic first; their ids must be distinct.
        let mut vars: Vec<Var> = Vec::new();
        let mut ids: FastDeterministicHashSet<usize> = FastDeterministicHashSet::default();
        let mut i: usize = 0;
        while i < ncols + nrows
            invariant
                ncols + nrows <= usize::MAX,
                i <= ncols + nrows,
                ncols == non_basic_vars@.len(),
                nrows == basic_vars@.len(),
                vars@ == (non_basic_vars@ + basic_vars@).subrange(0, i as int),
                forall|k: int| 0 <= k < i ==> #[trigger] ids@.contains(vars@[k].id),
                forall|x: usize| #[trigger] ids@.contains(x) ==> exists|k: int| 0 <= k < i && vars@[k].id == x,
                forall|k1: int, k2: int| 0 <= k1 < k2 < i ==> (#[trigger] vars@[k1]).id != (#[trigger] vars@[k2]).id,
            decreases ncols + nrows - i,
        {
            let v = if i < ncols {
                non_basic_vars[i]
            } else {
                basic_vars[i - ncols]
            };
            if ids.contains(&v.id) {
                return Err(solver_error("from_eqs: repeated variable"));
            }
            proof {
                assert((non_basic_vars@ + basic_vars@)[i as int] == v);
                assert forall|k: int| 0 <= k < i implies (#[trigger] vars@[k]).id != v.id by {
                    assert(ids@.contains(vars@[k].id));
                }
            }
            ids.insert(v.id);
            vars.push(v);
            proof {
                assert(vars@ =~= (non_basic_vars@ + basic_vars@).subrange(0, i + 1));
                assert forall|x: usize| #[trigger] ids@.contains(x) implies exists|k: int| 0 <= k < i + 1 && vars@[k].id == x by {
                    if x != v.id {
                        let k = choose|k: int| 0 <= k < i && vars@[k].id == x;
                        assert(vars@[k].id == x);
                    } else {
                        assert(vars@[i as int].id == x);
                    }
                }
            }
            i = i + 1;
        }
        proof {
            assert(vars@ =~= non_basic_vars@ + basic_vars@);
        }
        let mut basic: Vec<usize> = Vec::new();
        let mut r: usize = 0;
        while r < nrows
            invariant
                ncols + nrows <= usize::MAX,
                r <= nrows,
                ncols + nrows == vars@.len(),
                basic@.len() == r,
                forall|k: int| 0 <= k < r ==> #[trigger] basic@[k] == ncols + k,
            decreases nrows - r,
        {
            basic.push(ncols + r);
            r = r + 1;
        }
        let mut non_basic: Vec<usize> = Vec::new();
        let mut c: usize = 0;
        while c < ncols
            invariant
                c <= ncols,
                non_basic@.len() == c,
                forall|k: int| 0 <= k < c ==> #[trigger] non_basic@[k] == k,
            decreases ncols - c,
        {
            non_basic.push(c);
            c = c + 1;
        }
        // An integer basic variable's row must have integer coefficients over integer variables.
        if !eqs_int(basic_vars, non_basic_vars, equations) {
            return Err(solver_error("from_eqs: an integer variable's row is not integral"));
        }
        // The definitions: row r is `basic_vars[r] = Σ_c equations[r][c]·non_basic_vars[c]`.
        let ghost seed: Seq<Def> = Seq::new(
            nrows as nat,
            |r: int| (basic_vars@[r], Seq::new(equations@[r]@.len(), |c: int| (non_basic_vars@[c], rbig_view(equations@[r]@[c])))),
        );
        let nv = variables.len();
        let tableau = match kind {
            TableauKind::Dense => {
                let t = dense_from_eqs(nrows, ncols, equations)?;
                return Ok(
                    Basis {
                        tableau: t,
                        basic,
                        non_basic,
                        vars,
                        seen: ids,
                        forms: Vec::new(),
                        seed: Ghost(seed),
                        variables,
                        vals_fresh: false,
                        br: Branching::empty(),
                        rs: Reasons { lower: untracked(nv), upper: untracked(nv), trail: Vec::new(), perms: Ghost(Set::empty()), lits: Ghost(Set::empty()), last: None },
                    },
                );
            },
            TableauKind::Sparse => {
                let mut m = match Matrix::new(nrows, ncols) {
                    Ok(m) => m,
                    Err(_) => return Err(solver_error("from_eqs: bad dimensions")),
                };
                let mut r: usize = 0;
                while r < nrows
                    invariant
                        r <= nrows,
                        nrows == equations@.len(),
                        m.wf(),
                        m.nr() == nrows,
                        m.nc() == ncols,
                        forall|r2: int, c2: int| r <= r2 ==> #[trigger] m.at(r2, c2) == 0real,
                        forall|r2: int, c2: int|
                            0 <= r2 < r ==> #[trigger] m.at(r2, c2) == if 0 <= c2 < equations@[r2]@.len() {
                                rbv(equations@[r2]@[c2])
                            } else {
                                0real
                            },
                        forall|r2: int| 0 <= r2 < r ==> (#[trigger] equations@[r2]@.len()) <= ncols,
                    decreases nrows - r,
                {
                    let row = &equations[r];
                    let mut c: usize = 0;
                    while c < row.len()
                        invariant
                            c <= row@.len(),
                            r < nrows,
                            row@ == equations@[r as int]@,
                            nrows == equations@.len(),
                            m.wf(),
                            m.nr() == nrows,
                            m.nc() == ncols,
                            c <= ncols,
                            forall|r2: int, c2: int| r < r2 ==> #[trigger] m.at(r2, c2) == 0real,
                            forall|r2: int, c2: int|
                                0 <= r2 < r ==> #[trigger] m.at(r2, c2) == if 0 <= c2 < equations@[r2]@.len() {
                                    rbv(equations@[r2]@[c2])
                                } else {
                                    0real
                                },
                            forall|c2: int|
                                #![trigger m.at(r as int, c2)]
                                m.at(r as int, c2) == if 0 <= c2 < c {
                                    rbv(row@[c2])
                                } else {
                                    0real
                                },
                            forall|r2: int| 0 <= r2 < r ==> (#[trigger] equations@[r2]@.len()) <= ncols,
                        decreases row@.len() - c,
                    {
                        if c >= ncols {
                            return Err(solver_error("from_eqs: row longer than the number of columns"));
                        }
                        if !rbig_is_zero(&row[c]) {
                            let _res = m.update_or_insert(r, c, rbig_clone(&row[c]));
                            proof {
                                assert(_res is Ok);
                            }
                        } else {
                            proof {
                                lemma_rbv_ops(row@[c as int], row@[c as int], row@[c as int]);
                            }
                        }
                        c = c + 1;
                    }
                    r = r + 1;
                }
                TableauImpl::Sparse(TableauSparse { matrix: m })
            },
        };
        let b = Basis {
            tableau,
            basic,
            non_basic,
            vars,
            seen: ids,
            forms: Vec::new(),
            seed: Ghost(seed),
            variables,
            vals_fresh: false,
            br: Branching::empty(),
            rs: Reasons { lower: untracked(nv), upper: untracked(nv), trail: Vec::new(), perms: Ghost(Set::empty()), lits: Ghost(Set::empty()), last: None },
        };
        proof {
            reveal(Basis::rs_ok);
            assert(b.root_bnds() == bnds(b.vinfo()));
            let m = b.tab();
            assert(b.defs() =~= seed);
            assert(owners_distinct(b.basic_s(), b.nb_s()));
            assert(shape_ok(m, b.basic_s(), b.nb_s(), b.vars_s()));
            assert forall|k1: int, k2: int| 0 <= k1 < k2 < seed.len() implies (#[trigger] seed[k1]).0 != (#[trigger] seed[k2]).0 by {
                assert(vars@[ncols + k1] == seed[k1].0);
                assert(vars@[ncols + k2] == seed[k2].0);
            }
            assert forall|k1: int, k2: int, i: int|
                0 <= k1 <= k2 < seed.len() && 0 <= i < seed[k1].1.len() implies (#[trigger] seed[k1].1[i]).0 != (#[trigger] seed[k2]).0 by {
                assert(vars@[i] == seed[k1].1[i].0);
                assert(vars@[ncols + k2] == seed[k2].0);
            }
            assert forall|k: int, i: int| 0 <= k < seed.len() && 0 <= i < seed[k].1.len() implies ids@.contains((#[trigger] seed[k].1[i]).0.id) by {
                assert(vars@[i] == seed[k].1[i].0);
            }
            assert forall|k: int| 0 <= k < seed.len() implies ids@.contains((#[trigger] seed[k]).0.id) by {
                assert(vars@[ncols + k] == seed[k].0);
            }
            assert forall|k: int| 0 <= k < seed.len() implies terms_wf((#[trigger] seed[k]).1) by {
                assert forall|i: int| 0 <= i < seed[k].1.len() implies (#[trigger] seed[k].1[i]).1.wf() by {}
            }
            assert(defs_wf(b.defs(), b.vars_s(), b.seen_s()));
            assert(defs_int(b.defs())) by {
                assert forall|k: int| 0 <= k < seed.len() implies #[trigger] def_int(seed[k]) by {
                    assert(def_int(eq_def(basic_vars@, non_basic_vars@, equations@, k)));
                }
            }
            assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(b.defs(), val) implies forall|r: int|
                0 <= r < m.nr() ==> #[trigger] row_holds(m, b.basic_s(), b.nb_s(), b.vars_s(), val, r) by {
                assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds(m, b.basic_s(), b.nb_s(), b.vars_s(), val, r) by {
                    let ts = seed[r].1;
                    let len = ts.len() as int;
                    assert(len <= ncols);
                    assert(req(val(seed[r].0), lsum(val, ts)));
                    assert(terms_wf(ts));
                    lemma_lsum_wf(val, ts);
                    lemma_rv_req(val(seed[r].0), lsum(val, ts));
                    lemma_lsum_rv(val, ts);
                    let f = row_terms(row_coefs(m, r), col_vals(b.nb_s(), b.vars_s(), val));
                    assert forall|c: int| 0 <= c < len implies #[trigger] f(c) == lsum_terms(val, ts)(c) by {
                        assert(b.nb_s()[c] == c);
                        assert(vars@[c] == non_basic_vars@[c]);
                    }
                    lemma_sumr_ext(f, lsum_terms(val, ts), len);
                    assert forall|c: int| len <= c < ncols implies #[trigger] f(c) == 0real by {
                        let x = col_vals(b.nb_s(), b.vars_s(), val)(c);
                        assert(0real * x == 0real) by (nonlinear_arith);
                    }
                    lemma_sumr_zero_tail(f, len, ncols as int);
                    assert(b.basic_s()[r] == ncols + r);
                    assert(vars@[ncols + r] == basic_vars@[r]);
                }
            }
            Self::lemma_br_empty(&b);
            assert forall|i: int, j: int| 0 <= i < vars@.len() && 0 <= j < vars@.len() && i != j implies (#[trigger] vars@[i]).id
                != (#[trigger] vars@[j]).id by {
                if i < j {
                    assert(vars@[i].id != vars@[j].id);
                } else {
                    assert(vars@[j].id != vars@[i].id);
                }
            }
        }
        Ok(b)
    }

    /// Add `v` as a new non-basic variable with an empty column; returns its index (the next
    /// variable index).
    pub fn add_col(&mut self, v: Var) -> (r: SolverResult<usize>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).nforms() == old(self).nforms(),
            r matches Ok(idx) ==> idx == old(self).vars_s().len() && final(self).vars_s() == old(self).vars_s().push(v)
                && final(self).nr() == old(self).nr(),
            r is Err ==> *final(self) == *old(self),
            old(self).vars_s().is_prefix_of(final(self).vars_s()),
    {
        if self.br.nodes.len() > 0 {
            return Err(solver_error("add_col: a branch-and-bound search is open"));
        }
        if self.seen.contains(&v.id) {
            return Err(solver_error("add_col: the variable's id is not fresh"));
        }
        let ghost b0 = *self;
        let new_idx = self.vars.len();
        match &mut self.tableau {
            TableauImpl::Sparse(t) => {
                if t.matrix.ncols() == usize::MAX {
                    return Err(solver_error("add_col: too many columns"));
                }
                t.matrix.add_col();
            },
            TableauImpl::Dense(_) => {
                return Err(solver_error("failed to grow tableau column: add_col is not supported by the dense tableau backend"));
            },
        }
        let new_col = self.non_basic.len();
        self.non_basic.push(new_idx);
        self.vars.push(v);
        self.seen.insert(v.id);
        let zero = QDelta::zero_value();
        let ghost z = zero;
        self.variables.push(VarInfo { var: v, val: zero, bounds: Bounds { lower: None, upper: None }, owner: Owner::NonBasic(new_col) });
        self.rs.lower.push(Reason { why: Why::Untracked, rel: Ghost(arbitrary()) });
        self.rs.upper.push(Reason { why: Why::Untracked, rel: Ghost(arbitrary()) });
        self.rs.last = None;
        proof {
            assert(self.defs() =~= b0.defs());
            assert forall|i: int| 0 <= i < b0.vinfo().len() implies (#[trigger] self.vinfo()[i]).bounds == b0.vinfo()[i].bounds by {
                assert(self.vinfo()[i] == b0.vinfo()[i]);
            }
            reveal(Basis::rs_ok);
            Self::lemma_rs_grow(&b0, self);
            let m0 = b0.tab();
            let m = self.tab();
            assert(b0.vars_s().is_prefix_of(self.vars_s()));
            assert(self.defs() =~= b0.defs());
            let n0 = b0.vars@.len() as int;
            assert forall|i: int| 0 <= i < self.vinfo().len() implies (#[trigger] self.vinfo()[i]).var == self.vars_s()[i] by {
                if i < n0 {
                    assert(self.vinfo()[i] == b0.vinfo()[i]);
                }
            }
            assert(owners_distinct(self.basic_s(), self.nb_s())) by {
                assert forall|c: int| 0 <= c < b0.nb_s().len() implies (#[trigger] b0.nb_s()[c]) < n0 by {}
                assert forall|r: int| 0 <= r < b0.basic_s().len() implies (#[trigger] b0.basic_s()[r]) < n0 by {}
                assert forall|c: int| 0 <= c < b0.nb_s().len() implies self.nb_s()[c] == #[trigger] b0.nb_s()[c] by {}
            }
            if self.vals_fresh {
                assert forall|i: int| 0 <= i < n0 implies #[trigger] b0.xr()(i) == self.xr()(i) && b0.xi()(i) == self.xi()(i) by {
                    assert(self.vinfo()[i] == b0.vinfo()[i]);
                }
                lemma_add_col_x(m0, m, self.basic_s(), b0.nb_s(), self.nb_s(), n0, b0.xr(), self.xr());
                lemma_add_col_x(m0, m, self.basic_s(), b0.nb_s(), self.nb_s(), n0, b0.xi(), self.xi());
            }
            assert forall|c: int| 0 <= c < self.non_basic@.len() implies (#[trigger] self.non_basic@[c]) < self.vars@.len() by {
                if c < b0.non_basic@.len() {
                    assert(self.non_basic@[c] == b0.non_basic@[c]);
                }
            }
            assert forall|r: int| 0 <= r < self.basic@.len() implies (#[trigger] self.basic@[r]) < self.vars@.len() by {}
            assert forall|i: int| 0 <= i < self.vars@.len() implies self.seen@.contains((#[trigger] self.vars@[i]).id) by {
                if i < b0.vars@.len() {
                    assert(self.vars@[i] == b0.vars@[i]);
                }
            }
            assert(shape_ok(m, self.basic_s(), self.nb_s(), self.vars_s()));
            assert(defs_wf(self.defs(), self.vars_s(), self.seen_s()));
            assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(self.defs(), val) implies forall|r: int|
                0 <= r < m.nr() ==> #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                    assert(row_holds(m0, b0.basic_s(), b0.nb_s(), b0.vars_s(), val, r));
                    let f0 = row_terms(row_coefs(m0, r), col_vals(b0.nb_s(), b0.vars_s(), val));
                    let f = row_terms(row_coefs(m, r), col_vals(self.nb_s(), self.vars_s(), val));
                    let n0 = m0.nc();
                    assert forall|c: int| 0 <= c < n0 implies #[trigger] f(c) == f0(c) by {
                        assert(self.non_basic@[c] == b0.non_basic@[c]);
                        assert(self.vars@[b0.non_basic@[c] as int] == b0.vars@[b0.non_basic@[c] as int]);
                    }
                    lemma_sumr_ext(f, f0, n0);
                    m0.lemma_at_out(r, n0);
                    let x = col_vals(self.nb_s(), self.vars_s(), val)(n0);
                    assert(0real * x == 0real) by (nonlinear_arith);
                    lemma_sumr_zero_last(f, n0);
                    assert(self.basic@[r] == b0.basic@[r]);
                    assert(self.vars@[b0.basic@[r] as int] == b0.vars@[b0.basic@[r] as int]);
                }
            }
            Self::lemma_br_empty(self);
            assert forall|i: int, j: int| 0 <= i < self.vars@.len() && 0 <= j < self.vars@.len() && i != j implies (
            #[trigger] self.vars@[i]).id != (#[trigger] self.vars@[j]).id by {
                if i < n0 && j < n0 {
                    assert(self.vars@[i] == b0.vars@[i] && self.vars@[j] == b0.vars@[j]);
                } else if i < n0 {
                    assert(self.vars@[i] == b0.vars@[i]);
                    assert(b0.seen@.contains(b0.vars@[i].id));
                } else if j < n0 {
                    assert(self.vars@[j] == b0.vars@[j]);
                    assert(b0.seen@.contains(b0.vars@[j].id));
                }
            }
        }
        Ok(new_idx)
    }

    /// Add the definition `slack = Σ terms` and its row, with `slack` basic. `hints[i]` is the
    /// variable index and the owner of `terms[i]`'s variable; they are checked. `slack` must be
    /// fresh (its id not seen before). Returns the new row over the current columns.
    pub fn add_row(&mut self, terms: &Vec<Mon<RBig>>, slack: Var, hints: &Vec<(usize, Owner)>) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            r is Ok ==> final(self).defs() == old(self).defs().push((slack, mons_view(terms@)))
                && final(self).nforms() == old(self).nforms() + 1
                && final(self).vars_s() == old(self).vars_s().push(slack)
                && final(self).nr() == old(self).nr() + 1
                && final(self).nc() == old(self).nc(),
            r is Err ==> *final(self) == *old(self),
            old(self).vars_s().is_prefix_of(final(self).vars_s()),
    {
        if self.br.nodes.len() > 0 {
            return Err(solver_error("add_relation: a branch-and-bound search is open"));
        }
        if self.seen.contains(&slack.id) {
            return Err(solver_error("add_relation: the slack variable is not fresh"));
        }
        if hints.len() != terms.len() {
            return Err(solver_error("add_relation: wrong number of hints"));
        }
        // An integer slack's definition must have integer coefficients over integer variables, or
        // branch-and-bound would wrongly require the slack to be an integer.
        if !mons_int(&slack, terms) {
            return Err(solver_error("add_relation: an integer slack's definition is not integral"));
        }
        let ghost b0 = *self;
        let ghost ts = mons_view(terms@);
        let ncols = self.non_basic.len();
        // Build the new row over the current non-basic columns, substituting out any basic
        // variables. Accumulate with `+=` so duplicate/uncombined terms are handled.
        let mut row: Vec<RBig> = Vec::new();
        let mut c: usize = 0;
        while c < ncols
            invariant
                c <= ncols,
                row@.len() == c,
                forall|k: int| 0 <= k < c ==> #[trigger] rbv(row@[k]) == 0real,
            decreases ncols - c,
        {
            let z = rbig_zero();
            proof {
                lemma_rbv_ops(z, z, z);
            }
            row.push(z);
            c = c + 1;
        }
        proof {
            assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(b0.defs(), val) implies sumr(
                row_terms(|c: int| rbv(row@[c]), col_vals(b0.nb_s(), b0.vars_s(), val)),
                ncols as int,
            ) == rv(rsum(val, ts, 0)) by {
                let f = row_terms(|c: int| rbv(row@[c]), col_vals(b0.nb_s(), b0.vars_s(), val));
                assert forall|c: int| 0 <= c < ncols implies #[trigger] f(c) == 0real by {
                    let x = col_vals(b0.nb_s(), b0.vars_s(), val)(c);
                    assert(0real * x == 0real) by (nonlinear_arith);
                }
                lemma_sumr_zeros(f, ncols as int);
                lemma_rv_int(0);
            }
        }
        let mut k: usize = 0;
        while k < terms.len()
            invariant
                k <= terms@.len(),
                hints@.len() == terms@.len(),
                *self == b0,
                b0.inv(),
                ts == mons_view(terms@),
                ncols == b0.nc(),
                row@.len() == ncols,
                forall|i: int| 0 <= i < k ==> b0.seen_s().contains((#[trigger] ts[i]).0.id),
                forall|val: spec_fn(Var) -> Rat|
                    #![trigger defs_hold(b0.defs(), val)]
                    val_wf(val) && defs_hold(b0.defs(), val) ==> sumr(
                        row_terms(|c: int| rbv(row@[c]), col_vals(b0.nb_s(), b0.vars_s(), val)),
                        ncols as int,
                    ) == rv(rsum(val, ts, k as int)),
            decreases terms@.len() - k,
        {
            let x = terms[k].var;
            let a = &terms[k].coeff;
            let idx = hints[k].0;
            if idx >= self.vars.len() || !var_eq(self.vars[idx], x) {
                return Err(solver_error("add_relation: bad variable index hint"));
            }
            let ghost row0 = row@;
            proof {
                assert(ts[k as int].0 == x);
                assert(b0.vars_s()[idx as int] == x);
            }
            match hints[k].1 {
                Owner::NonBasic(c) => {
                    if c >= self.non_basic.len() || self.non_basic[c] != idx {
                        return Err(solver_error("add_relation: bad owner hint"));
                    }
                    let cur = rbig_add(&row[c], a);
                    row.set(c, cur);
                    proof {
                        lemma_rbv_ops(cur, row0[c as int], *a);
                        assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(b0.defs(), val) implies sumr(
                            row_terms(|c2: int| rbv(row@[c2]), col_vals(b0.nb_s(), b0.vars_s(), val)),
                            ncols as int,
                        ) == rv(rsum(val, ts, k + 1)) by {
                            let v = col_vals(b0.nb_s(), b0.vars_s(), val);
                            let f0 = row_terms(|c2: int| rbv(row0[c2]), v);
                            let f1 = row_terms(|c2: int| rbv(row@[c2]), v);
                            assert forall|c2: int| 0 <= c2 < ncols && c2 != c implies #[trigger] f0(c2) == f1(c2) by {
                                assert(row@[c2] == row0[c2]);
                            }
                            lemma_sumr_update(f0, f1, c as int, ncols as int);
                            let (r0, aa, vx) = (rbv(row0[c as int]), rbv(*a), v(c as int));
                            assert((r0 + aa) * vx == r0 * vx + aa * vx) by (nonlinear_arith);
                            self.lemma_rsum_step(val, ts, k as int);
                            assert(ts[k as int] == (x, rbig_view(*a)));
                            assert(b0.vars_s()[b0.nb_s()[c as int] as int] == x);
                        }
                    }
                },
                Owner::Basic(r) => {
                    if r >= self.basic.len() || self.basic[r] != idx {
                        return Err(solver_error("add_relation: bad owner hint"));
                    }
                    match &self.tableau {
                        TableauImpl::Sparse(t) => {
                            t.matrix.accumulate_row(r, a, &mut row);
                        },
                        TableauImpl::Dense(_) => {
                            return Err(solver_error("add_relation: the dense tableau cannot grow"));
                        },
                    }
                    proof {
                        assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(b0.defs(), val) implies sumr(
                            row_terms(|c2: int| rbv(row@[c2]), col_vals(b0.nb_s(), b0.vars_s(), val)),
                            ncols as int,
                        ) == rv(rsum(val, ts, k + 1)) by {
                            let m = b0.tab();
                            let v = col_vals(b0.nb_s(), b0.vars_s(), val);
                            let f0 = row_terms(|c2: int| rbv(row0[c2]), v);
                            let f1 = row_terms(|c2: int| rbv(row@[c2]), v);
                            let g = row_terms(row_coefs(m, r as int), v);
                            let aa = rbv(*a);
                            assert forall|c2: int| 0 <= c2 < ncols implies #[trigger] f1(c2) == f0(c2) - (-aa) * g(c2) by {
                                let (r0, t, vx) = (rbv(row0[c2]), m.at(r as int, c2), v(c2));
                                assert((r0 + aa * t) * vx == r0 * vx - (-aa) * (t * vx)) by (nonlinear_arith);
                            }
                            lemma_sumr_lin(f0, g, f1, -aa, ncols as int);
                            assert(row_holds(m, b0.basic_s(), b0.nb_s(), b0.vars_s(), val, r as int));
                            assert(b0.vars_s()[b0.basic_s()[r as int] as int] == x);
                            self.lemma_rsum_step(val, ts, k as int);
                            assert(ts[k as int] == (x, rbig_view(*a)));
                            let (s0, sg) = (sumr(f0, ncols as int), sumr(g, ncols as int));
                            assert(s0 - (-aa) * sg == s0 + aa * sg) by (nonlinear_arith);
                        }
                    }
                },
            }
            k = k + 1;
        }
        // Grow the tableau by one row and write the non-zero coefficients.
        let new_row = match &mut self.tableau {
            TableauImpl::Sparse(t) => t.matrix.add_row(),
            TableauImpl::Dense(_) => {
                return Err(solver_error("add_relation: the dense tableau cannot grow"));
            },
        };
        proof {
            assert forall|j: int| #[trigger] self.tab().at(new_row as int, j) == 0real by {
                b0.tab().lemma_at_out(new_row as int, j);
            }
        }
        let mut c: usize = 0;
        while c < ncols
            invariant
                c <= ncols,
                row@.len() == ncols,
                ncols == b0.nc(),
                self.is_sparse(),
                self.basic == b0.basic,
                self.non_basic == b0.non_basic,
                self.vars == b0.vars,
                self.seen == b0.seen,
                self.forms == b0.forms,
                self.seed == b0.seed,
                self.rs == b0.rs,
                self.variables == b0.variables,
                self.vals_fresh == b0.vals_fresh,
                new_row == b0.nr(),
                self.tab().wf(),
                self.tab().nr() == b0.nr() + 1,
                self.tab().nc() == b0.nc(),
                forall|i: int, j: int| 0 <= i < b0.nr() ==> #[trigger] self.tab().at(i, j) == b0.tab().at(i, j),
                forall|j: int|
                    #![trigger self.tab().at(new_row as int, j)]
                    self.tab().at(new_row as int, j) == if 0 <= j < c {
                        rbv(row@[j])
                    } else {
                        0real
                    },
            decreases ncols - c,
        {
            if !rbig_is_zero(&row[c]) {
                match &mut self.tableau {
                    TableauImpl::Sparse(t) => {
                        let _res = t.matrix.update_or_insert(new_row, c, rbig_clone(&row[c]));
                        proof {
                            assert(_res is Ok);
                        }
                    },
                    TableauImpl::Dense(_) => {},
                }
            } else {
                proof {
                    lemma_rbv_ops(row@[c as int], row@[c as int], row@[c as int]);
                }
            }
            c = c + 1;
        }
        // The slack's value: the new row under the current assignment, so the row holds.
        let beta = dot_row(&row, &self.non_basic, &self.variables);
        // Register the slack as a new basic variable owning `new_row`.
        let new_idx = self.vars.len();
        self.basic.push(new_idx);
        self.vars.push(slack);
        self.seen.insert(slack.id);
        let form = copy_terms(terms);
        self.forms.push((slack, form));
        self.variables.push(VarInfo { var: slack, val: beta, bounds: Bounds { lower: None, upper: None }, owner: Owner::Basic(new_row) });
        self.rs.lower.push(Reason { why: Why::Untracked, rel: Ghost(arbitrary()) });
        self.rs.upper.push(Reason { why: Why::Untracked, rel: Ghost(arbitrary()) });
        self.rs.last = None;
        proof {
            assert(b0.defs().is_prefix_of(self.defs())) by {
                assert(self.defs() =~= b0.defs().push((slack, mons_view(terms@))));
            }
            assert forall|i: int| 0 <= i < b0.vinfo().len() implies (#[trigger] self.vinfo()[i]).bounds == b0.vinfo()[i].bounds by {
                assert(self.vinfo()[i] == b0.vinfo()[i]);
            }
            reveal(Basis::rs_ok);
            Self::lemma_rs_grow(&b0, self);
            let n0 = b0.vars@.len() as int;
            assert forall|i: int| 0 <= i < self.vinfo().len() implies (#[trigger] self.vinfo()[i]).var == self.vars_s()[i] by {
                if i < n0 {
                    assert(self.vinfo()[i] == b0.vinfo()[i]);
                }
            }
            assert forall|c: int| 0 <= c < b0.nb_s().len() implies (#[trigger] b0.nb_s()[c]) < n0 by {}
            assert forall|r: int| 0 <= r < b0.basic_s().len() implies (#[trigger] b0.basic_s()[r]) < n0 by {}
            assert(self.basic_s() == b0.basic_s().push(n0 as usize));
            assert(owners_distinct(self.basic_s(), self.nb_s()));
            if self.vals_fresh {
                assert forall|i: int| 0 <= i < n0 implies #[trigger] b0.xr()(i) == self.xr()(i) && b0.xi()(i) == self.xi()(i) by {
                    assert(self.vinfo()[i] == b0.vinfo()[i]);
                }
                assert(self.vinfo()[n0].val == beta);
                assert forall|j: int| 0 <= j < b0.nc() implies #[trigger] self.tab().at(b0.nr(), j) == rbvs(row@)(j) by {}
                lemma_add_row_x(b0.tab(), self.tab(), b0.basic_s(), self.basic_s(), self.nb_s(), n0, b0.xr(), self.xr(), rbvs(row@));
                lemma_add_row_x(b0.tab(), self.tab(), b0.basic_s(), self.basic_s(), self.nb_s(), n0, b0.xi(), self.xi(), rbvs(row@));
            }
        }
        proof {
            let m0 = b0.tab();
            let m = self.tab();
            let d0 = b0.defs();
            assert(self.defs() =~= d0.push((slack, ts)));
            assert(b0.vars_s().is_prefix_of(self.vars_s()));
            assert forall|i: int| 0 <= i < self.vars@.len() implies self.seen@.contains((#[trigger] self.vars@[i]).id) by {
                if i < b0.vars@.len() {
                    assert(self.vars@[i] == b0.vars@[i]);
                }
            }
            assert forall|r: int| 0 <= r < self.basic@.len() implies (#[trigger] self.basic@[r]) < self.vars@.len() by {
                if r < b0.basic@.len() {
                    assert(self.basic@[r] == b0.basic@[r]);
                }
            }
            assert(shape_ok(m, self.basic_s(), self.nb_s(), self.vars_s()));
            // The terms are registered variables (their ids have been seen), and the slack's id
            // had not been seen.
            let d = self.defs();
            let kn = d0.len() as int;
            assert(d[kn] == (slack, ts));
            assert forall|k: int| 0 <= k < d.len() implies terms_wf((#[trigger] d[k]).1) by {
                if k < kn {
                    assert(d[k] == d0[k]);
                } else {
                    assert forall|i: int| 0 <= i < ts.len() implies (#[trigger] ts[i]).1.wf() by {
                        assert(ts[i].1 == rbig_view(terms@[i].coeff));
                    }
                }
            }
            assert forall|k: int| 0 <= k < d.len() implies self.seen@.contains((#[trigger] d[k]).0.id) by {
                if k < kn {
                    assert(d[k] == d0[k]);
                }
            }
            assert forall|k: int, i: int| 0 <= k < d.len() && 0 <= i < d[k].1.len() implies b0.seen@.contains((#[trigger] d[k].1[i]).0.id) by {
                if k < kn {
                    assert(d[k] == d0[k]);
                }
            }
            assert forall|k1: int, k2: int| 0 <= k1 < k2 < d.len() implies (#[trigger] d[k1]).0 != (#[trigger] d[k2]).0 by {
                assert(d[k1] == d0[k1]);
                if k2 < kn {
                    assert(d[k2] == d0[k2]);
                }
            }
            assert forall|k1: int, k2: int, i: int|
                0 <= k1 <= k2 < d.len() && 0 <= i < d[k1].1.len() implies (#[trigger] d[k1].1[i]).0 != (#[trigger] d[k2]).0 by {
                if k2 < kn {
                    assert(d[k1] == d0[k1]);
                    assert(d[k2] == d0[k2]);
                }
            }
            assert(defs_wf(d, self.vars_s(), self.seen_s()));
            lemma_defs_int_push(d0, (slack, ts));
            assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(d, val) implies forall|r: int|
                0 <= r < m.nr() ==> #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                assert(defs_hold(d0, val)) by {
                    assert forall|k: int| 0 <= k < d0.len() implies req(val((#[trigger] d0[k]).0), lsum(val, d0[k].1)) by {
                        assert(d[k] == d0[k]);
                    }
                }
                let v0 = col_vals(b0.nb_s(), b0.vars_s(), val);
                let v = col_vals(self.nb_s(), self.vars_s(), val);
                assert forall|c: int| 0 <= c < ncols implies #[trigger] v(c) == v0(c) by {
                    assert(self.vars@[b0.non_basic@[c] as int] == b0.vars@[b0.non_basic@[c] as int]);
                }
                assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                    let f = row_terms(row_coefs(m, r), v);
                    if r < b0.nr() {
                        assert(row_holds(m0, b0.basic_s(), b0.nb_s(), b0.vars_s(), val, r));
                        let f0 = row_terms(row_coefs(m0, r), v0);
                        assert forall|c: int| 0 <= c < ncols implies #[trigger] f(c) == f0(c) by {}
                        lemma_sumr_ext(f, f0, ncols as int);
                        assert(self.basic@[r] == b0.basic@[r]);
                        assert(self.vars@[b0.basic@[r] as int] == b0.vars@[b0.basic@[r] as int]);
                    } else {
                        assert(r == new_row);
                        let f1 = row_terms(|c: int| rbv(row@[c]), v0);
                        assert forall|c: int| 0 <= c < ncols implies #[trigger] f(c) == f1(c) by {}
                        lemma_sumr_ext(f, f1, ncols as int);
                        assert(req(val(slack), lsum(val, ts))) by {
                            assert(d[kn] == (slack, ts));
                        }
                        lemma_lsum_wf(val, ts);
                        lemma_rv_req(val(slack), lsum(val, ts));
                        assert(self.basic@[r] == new_idx);
                        assert(self.vars@[new_idx as int] == slack);
                    }
                }
            }
            Self::lemma_br_empty(self);
            assert forall|i: int, j: int| 0 <= i < self.vars@.len() && 0 <= j < self.vars@.len() && i != j implies (
            #[trigger] self.vars@[i]).id != (#[trigger] self.vars@[j]).id by {
                let n0 = b0.vars@.len() as int;
                if i < n0 && j < n0 {
                    assert(self.vars@[i] == b0.vars@[i] && self.vars@[j] == b0.vars@[j]);
                } else if i < n0 {
                    assert(self.vars@[i] == b0.vars@[i]);
                    assert(b0.seen@.contains(b0.vars@[i].id));
                } else if j < n0 {
                    assert(self.vars@[j] == b0.vars@[j]);
                    assert(b0.seen@.contains(b0.vars@[j].id));
                }
            }
        }
        Ok(())
    }

    /// Pivot on `(row, col)`: the tableau is pivoted (`Matrix::pivot`) and the basic variable of
    /// `row` and the non-basic variable of `col` change places.
    pub fn pivot(&mut self, row: usize, col: usize) -> (r: TableauResult<()>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).nforms() == old(self).nforms(),
            final(self).nr() == old(self).nr(),
            final(self).nc() == old(self).nc(),
            final(self).fresh() == old(self).fresh(),
            r is Ok ==> row < old(self).nr() && col < old(self).nc() && final(self).basic_s() == old(self).basic_s().update(
                row as int,
                old(self).nb_s()[col as int],
            ) && final(self).nb_s() == old(self).nb_s().update(col as int, old(self).basic_s()[row as int]),
            r is Err ==> final(self).basic_s() == old(self).basic_s() && final(self).nb_s() == old(self).nb_s(),
    {
        let ghost b0 = *self;
        match &mut self.tableau {
            TableauImpl::Sparse(t) => {
                if let Err(e) = t.matrix.pivot(row, col) {
                    proof {
                        assert(self.tab().same(&b0.tab()));
                        let m = self.tab();
                        let m0 = b0.tab();
                        if self.vals_fresh {
                            lemma_rows_same_tab(m0, m, self.basic_s(), self.nb_s(), self.xr());
                            lemma_rows_same_tab(m0, m, self.basic_s(), self.nb_s(), self.xi());
                        }
                        assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(self.defs(), val) implies forall|r: int|
                            0 <= r < m.nr() ==> #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                            assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                                assert(row_holds(m0, b0.basic_s(), b0.nb_s(), b0.vars_s(), val, r));
                                let v = col_vals(self.nb_s(), self.vars_s(), val);
                                lemma_sumr_ext(row_terms(row_coefs(m, r), v), row_terms(row_coefs(m0, r), v), m.nc());
                            }
                        }
                        Self::lemma_br_keep(&b0, self);
                    }
                    return Err(tableau_error(e));
                }
            },
            TableauImpl::Dense(t) => {
                dense_pivot(t, row, col)?;
            },
        }
        if row >= self.basic.len() || col >= self.non_basic.len() {
            return Err(dense_error("pivot: position out of bounds"));
        }
        // swap variable row/col ownership
        let b = self.basic[row];
        let nb = self.non_basic[col];
        self.basic.set(row, nb);
        self.non_basic.set(col, b);
        // record the new row/col owners
        self.variables[nb].owner = Owner::Basic(row);
        self.variables[b].owner = Owner::NonBasic(col);
        proof {
            let nv = self.vinfo().len() as int;
            assert forall|i: int| 0 <= i < nv implies (#[trigger] self.vinfo()[i]).var == self.vars_s()[i] && self.vinfo()[i].val
                == b0.vinfo()[i].val by {
                assert(self.vinfo()[i].var == b0.vinfo()[i].var);
            }
            let (bs0, nbs0) = (b0.basic_s(), b0.nb_s());
            let (bs, nbs) = (self.basic_s(), self.nb_s());
            let (r0, c0) = (row as int, col as int);
            assert(bs == bs0.update(r0, nbs0[c0]));
            assert(nbs == nbs0.update(c0, bs0[r0]));
            assert forall|r1: int, r2: int| 0 <= r1 < bs.len() && 0 <= r2 < bs.len() && r1 != r2 implies #[trigger] bs[r1] != #[trigger] bs[r2] by {
                if r1 == r0 {
                    assert(bs0[r2] != nbs0[c0]);
                } else if r2 == r0 {
                    assert(bs0[r1] != nbs0[c0]);
                } else {
                    assert(bs0[r1] != bs0[r2]);
                }
            }
            assert forall|c1: int, c2: int| 0 <= c1 < nbs.len() && 0 <= c2 < nbs.len() && c1 != c2 implies #[trigger] nbs[c1] != #[trigger] nbs[c2] by {
                if c1 == c0 {
                    assert(bs0[r0] != nbs0[c2]);
                } else if c2 == c0 {
                    assert(bs0[r0] != nbs0[c1]);
                } else {
                    assert(nbs0[c1] != nbs0[c2]);
                }
            }
            assert forall|r: int, c: int| 0 <= r < bs.len() && 0 <= c < nbs.len() implies #[trigger] bs[r] != #[trigger] nbs[c] by {
                if r == r0 && c == c0 {
                    assert(bs0[r0] != nbs0[c0]);
                } else if r == r0 {
                    assert(nbs0[c0] != nbs0[c]);
                } else if c == c0 {
                    assert(bs0[r] != bs0[r0]);
                } else {
                    assert(bs0[r] != nbs0[c]);
                }
            }
            if self.vals_fresh {
                let m0 = b0.tab();
                assert(m0.at(r0, c0) != 0real);
                lemma_pivot_x(m0, self.tab(), bs0, nbs0, bs, nbs, r0, c0, b0.xr());
                lemma_pivot_x(m0, self.tab(), bs0, nbs0, bs, nbs, r0, c0, b0.xi());
                assert forall|i: int| 0 <= i < nv implies #[trigger] b0.xr()(i) == self.xr()(i) && b0.xi()(i) == self.xi()(i) by {
                    assert(self.vinfo()[i].val == b0.vinfo()[i].val);
                }
                assert forall|r: int| 0 <= r < bs.len() implies (#[trigger] bs[r]) < nv by {}
                assert forall|c: int| 0 <= c < nbs.len() implies (#[trigger] nbs[c]) < nv by {}
                lemma_rows_hold_ext(self.tab(), bs, nbs, nv, b0.xr(), self.xr());
                lemma_rows_hold_ext(self.tab(), bs, nbs, nv, b0.xi(), self.xi());
            }
        }
        proof {
            let m0 = b0.tab();
            let m = self.tab();
            let a = m0.ats();
            let (r0, c0) = (row as int, col as int);
            let n = m0.nc();
            let ia = 1real / a(r0, c0);
            let ac = a(r0, c0);
            assert(ia * ac == 1real) by (nonlinear_arith)
                requires
                    ac != 0real,
                    ia == 1real / ac,
            ;
            assert forall|r: int| 0 <= r < self.basic@.len() implies (#[trigger] self.basic@[r]) < self.vars@.len() by {
                if r != r0 {
                    assert(self.basic@[r] == b0.basic@[r]);
                }
            }
            assert forall|c: int| 0 <= c < self.non_basic@.len() implies (#[trigger] self.non_basic@[c]) < self.vars@.len() by {
                if c != c0 {
                    assert(self.non_basic@[c] == b0.non_basic@[c]);
                }
            }
            assert(shape_ok(m, self.basic_s(), self.nb_s(), self.vars_s()));
            assert(self.basic_s() == b0.basic_s().update(r0, b0.nb_s()[c0]));
            assert(self.nb_s() == b0.nb_s().update(c0, b0.basic_s()[r0]));
            assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(self.defs(), val) implies forall|r: int|
                0 <= r < m.nr() ==> #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                let x = vx(self.vars_s(), val);
                assert forall|r: int| 0 <= r < m0.nr() implies #[trigger] row_holds_x(m0, b0.basic_s(), b0.nb_s(), x, r) by {
                    assert(row_holds(m0, b0.basic_s(), b0.nb_s(), b0.vars_s(), val, r));
                }
                lemma_pivot_x(m0, m, b0.basic_s(), b0.nb_s(), self.basic_s(), self.nb_s(), r0, c0, x);
                assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                    assert(row_holds_x(m, self.basic_s(), self.nb_s(), x, r));
                }
            }
            assert forall|i: int| 0 <= i < self.vinfo().len() implies (#[trigger] self.vinfo()[i]).bounds == b0.vinfo()[i].bounds by {
                assert(self.vinfo()[i].var == b0.vinfo()[i].var);
            }
            Self::lemma_br_keep(&b0, self);
        }
        Ok(())
    }

    /// A copy of the rows and their owners, to [`Self::restore`] later.
    pub fn snapshot(&self) -> (s: Snapshot)
        requires
            self.inv(),
        ensures
            s.valid(),
            s.vars_g() == self.vars_s(),
            s.defs_g() == self.defs(),
    {
        let tableau = match &self.tableau {
            TableauImpl::Sparse(t) => TableauImpl::Sparse(TableauSparse { matrix: t.matrix.duplicate() }),
            TableauImpl::Dense(t) => TableauImpl::Dense(dense_clone(t)),
        };
        let basic = self.basic.clone();
        let non_basic = self.non_basic.clone();
        let mut owners: Vec<Owner> = Vec::new();
        let mut i: usize = 0;
        while i < self.variables.len()
            invariant
                i <= self.variables@.len(),
            decreases self.variables@.len() - i,
        {
            owners.push(owner_copy(&self.variables[i].owner));
            i = i + 1;
        }
        let s = Snapshot { tableau, basic, non_basic, owners, vars: Ghost(self.vars@), defs: Ghost(self.defs()) };
        proof {
            assert(s.basic@ =~= self.basic@);
            assert(s.non_basic@ =~= self.non_basic@);
            let m = s.tab();
            let m0 = self.tab();
            assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(s.defs@, val) implies forall|r: int|
                0 <= r < m.nr() ==> #[trigger] row_holds(m, s.basic@, s.non_basic@, s.vars@, val, r) by {
                assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds(m, s.basic@, s.non_basic@, s.vars@, val, r) by {
                    assert(row_holds(m0, self.basic_s(), self.nb_s(), self.vars_s(), val, r));
                    let v = col_vals(s.non_basic@, s.vars@, val);
                    lemma_sumr_ext(row_terms(row_coefs(m, r), v), row_terms(row_coefs(m0, r), v), m.nc());
                }
            }
        }
        s
    }

    /// Put back the rows and owners of a snapshot of this basis, taken when its variables and
    /// definitions were a prefix of the current ones (shim obligation S9: no row or column was
    /// added in between). The assignment is not changed, so it no longer counts as satisfying the
    /// rows until [`Self::set_non_basic_values`] recomputes it.
    pub fn restore(&mut self, s: Snapshot)
        requires
            old(self).inv(),
            s.valid(),
            s.vars_g().is_prefix_of(old(self).vars_s()),
            s.defs_g().is_prefix_of(old(self).defs()),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).nforms() == old(self).nforms(),
    {
        let ghost b0 = *self;
        let ghost s0 = s;
        self.tableau = s.tableau;
        self.basic = s.basic;
        self.non_basic = s.non_basic;
        self.vals_fresh = false;
        let owners = s.owners;
        let mut i: usize = 0;
        while i < owners.len() && i < self.variables.len()
            invariant
                i <= self.variables@.len(),
                self.variables@.len() == b0.variables@.len(),
                forall|k: int| 0 <= k < self.variables@.len() ==> (#[trigger] self.variables@[k]).var == b0.variables@[k].var
                    && self.variables@[k].bounds == b0.variables@[k].bounds,
                self.br == b0.br,
                self.tableau == s0.tableau,
                self.basic == s0.basic,
                self.non_basic == s0.non_basic,
                self.vars == b0.vars,
                self.seen == b0.seen,
                self.forms == b0.forms,
                self.seed == b0.seed,
                self.rs == b0.rs,
                !self.vals_fresh,
            decreases self.variables@.len() - i,
        {
            self.variables[i].owner = owner_copy(&owners[i]);
            i = i + 1;
        }
        proof {
            let m = self.tab();
            let sv = s0.vars@;
            assert forall|r: int| 0 <= r < self.basic@.len() implies (#[trigger] self.basic@[r]) < self.vars@.len() by {
                assert(s0.basic@[r] < sv.len());
            }
            assert forall|c: int| 0 <= c < self.non_basic@.len() implies (#[trigger] self.non_basic@[c]) < self.vars@.len() by {
                assert(s0.non_basic@[c] < sv.len());
            }
            assert(shape_ok(m, self.basic_s(), self.nb_s(), self.vars_s()));
            assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(self.defs(), val) implies forall|r: int|
                0 <= r < m.nr() ==> #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                assert(defs_hold(s0.defs@, val)) by {
                    assert forall|k: int| 0 <= k < s0.defs@.len() implies req(val((#[trigger] s0.defs@[k]).0), lsum(val, s0.defs@[k].1)) by {
                        assert(self.defs()[k] == s0.defs@[k]);
                    }
                }
                assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                    assert(row_holds(m, s0.basic@, s0.non_basic@, sv, val, r));
                    let v = col_vals(self.nb_s(), self.vars_s(), val);
                    let v0 = col_vals(s0.non_basic@, sv, val);
                    assert forall|c: int| 0 <= c < m.nc() implies #[trigger] v(c) == v0(c) by {
                        assert(self.vars@[s0.non_basic@[c] as int] == sv[s0.non_basic@[c] as int]);
                    }
                    lemma_sumr_ext(row_terms(row_coefs(m, r), v), row_terms(row_coefs(m, r), v0), m.nc());
                    assert(self.vars@[s0.basic@[r] as int] == sv[s0.basic@[r] as int]);
                }
            }
            assert(self.defs() =~= b0.defs());
            Self::lemma_br_keep(&b0, self);
        }
    }

    /// The slack of the `k`-th definition added by [`Self::add_row`], if that definition is
    /// `terms` (the same variables, in order, and coefficients of equal value).
    pub fn def_matches(&self, k: usize, terms: &[Mon<RBig>]) -> (r: Option<Var>)
        ensures
            r matches Some(s) ==> exists|kk: int|
                0 <= kk < self.defs().len() && (#[trigger] self.defs()[kk]).0 == s && terms_req(self.defs()[kk].1, mons_view(terms@)),
    {
        if k >= self.forms.len() {
            return None;
        }
        let form = &self.forms[k].1;
        if form.len() != terms.len() {
            return None;
        }
        let mut i: usize = 0;
        while i < form.len()
            invariant
                i <= form@.len(),
                form@.len() == terms@.len(),
                form@ == self.forms@[k as int].1@,
                forall|q: int| 0 <= q < i ==> (#[trigger] form@[q]).var == terms@[q].var && req(rbig_view(form@[q].coeff), rbig_view(terms@[q].coeff)),
            decreases form@.len() - i,
        {
            if !var_eq(form[i].var, terms[i].var) || !rbig_eq(&form[i].coeff, &terms[i].coeff) {
                return None;
            }
            i = i + 1;
        }
        proof {
            let kk = self.seed@.len() + k;
            assert(self.defs()[kk] == (self.forms@[k as int].0, mons_view(form@)));
        }
        Some(self.forms[k].0)
    }

    /// `rsum` over one more term adds the term's value, as reals.
    proof fn lemma_rsum_step(&self, val: spec_fn(Var) -> Rat, ts: Seq<(Var, Rat)>, k: int)
        requires
            val_wf(val),
            terms_wf(ts),
            0 <= k < ts.len(),
        ensures
            rv(rsum(val, ts, k + 1)) == rv(rsum(val, ts, k)) + rv(ts[k].1) * rv(val(ts[k].0)),
    {
        lemma_rsum_wf(val, ts, k);
        assert(ts[k].1.wf());
        lemma_tval_wf(val, ts[k]);
        lemma_rv_ops(rsum(val, ts, k), tval(val, ts[k]));
        lemma_rv_ops(ts[k].1, val(ts[k].0));
    }
}

// ---------------------------------------------------------------------------
// Branch-and-bound
// ---------------------------------------------------------------------------

impl Basis {
    /// **The bounds `c` are an integer conflict**: no integer valuation that satisfies the
    /// definitions satisfies every bound in `c` (`int_inf` of the current bounds).
    pub open spec fn int_infeasible(&self, c: Seq<BoundRef>) -> bool {
        int_inf(self.defs(), self.vars_s(), bnds(self.vinfo()), c)
    }

    /// The search state is consistent: every open node is (`node_ok`), each node but the top
    /// one has its current child open as the next node, the pending conflict is one of the top
    /// node's current child, and (unless a bound was changed from outside) the bounds of the
    /// records are the top node's (its current child's, if the branch bound is installed).
    #[verifier::opaque]
    pub closed spec fn br_ok(&self) -> bool {
        let ns = self.br.nodes@;
        let n = ns.len();
        &&& forall|i: int| 0 <= i < n ==> node_ok(#[trigger] ns[i], self.vars_s(), self.defs())
        &&& forall|i: int|
            0 <= i < n - 1 ==> (#[trigger] ns[i]).cur && (ns[i].installed || !ns[i].owned) && ns[i + 1].node@ == ns[i].child@
        &&& n > 0 && self.br.pending is Some ==> ns[n - 1].cur && int_inf(
            self.defs(),
            self.vars_s(),
            ns[n - 1].child@,
            self.br.pending->Some_0@,
        )
        &&& n > 0 ==> bnds(self.vinfo()) == (if ns[n - 1].installed {
            ns[n - 1].child@
        } else {
            ns[n - 1].node@
        })
    }

    /// The search state does not depend on the values, owners and rows.
    proof fn lemma_br_keep(b0: &Basis, b1: &Basis)
        requires
            b0.br_ok(),
            b0.rs_ok(),
            b0.vinfo().len() == b0.vars_s().len(),
            b1.rs == b0.rs,
            b1.br == b0.br,
            b1.vars_s() == b0.vars_s(),
            b1.defs() == b0.defs(),
            b1.vinfo().len() == b0.vinfo().len(),
            forall|i: int| 0 <= i < b1.vinfo().len() ==> (#[trigger] b1.vinfo()[i]).bounds == b0.vinfo()[i].bounds,
        ensures
            b1.br_ok(),
            b1.rs_ok(),
    {
        reveal(Basis::br_ok);
        assert(bnds(b1.vinfo()) =~= bnds(b0.vinfo()));
        Self::lemma_rs_keep(b0, b1);
    }

    /// No search is open: the search invariant holds.
    proof fn lemma_br_empty(b: &Basis)
        requires
            b.br.nodes@.len() == 0,
        ensures
            b.br_ok(),
    {
        reveal(Basis::br_ok);
    }

    /// A conflict over the rationals is an integer conflict.
    pub proof fn lemma_infeasible_int(&self, c: Seq<BoundRef>)
        requires
            self.inv(),
            self.infeasible(c),
        ensures
            self.int_infeasible(c),
    {
        let st = bnds(self.vinfo());
        let vars = self.vars_s();
        assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && #[trigger] defs_hold(self.defs(), y) implies exists|k: int|
            0 <= k < c.len() && !sat_in(st, vars, y, #[trigger] c[k]) by {
            let k = choose|k: int| 0 <= k < c.len() && !self.cited_sat(y, #[trigger] c[k]);
            if sat_in(st, vars, y, c[k]) {
                assert forall|j: int| 0 <= j < self.vinfo().len() && (#[trigger] self.vinfo()[j]).var == c[k].var implies bound_sat(
                    self.vinfo()[j].bounds,
                    c[k].side,
                    qof(y(c[k].var)),
                ) by {
                    assert(st[j] == self.vinfo()[j].bounds);
                }
            }
        }
    }

    /// Citing more bounds keeps an integer conflict (the incremental front end cites both bounds
    /// of every variable in a conflict).
    pub proof fn lemma_int_infeasible_superset(&self, c: Seq<BoundRef>, c2: Seq<BoundRef>)
        requires
            self.int_infeasible(c),
            forall|k: int| 0 <= k < c.len() ==> c2.contains(#[trigger] c[k]),
        ensures
            self.int_infeasible(c2),
    {
        lemma_int_inf_superset(self.defs(), self.vars_s(), bnds(self.vinfo()), c, c2);
    }

    /// The number of open branch-and-bound nodes.
    pub fn branch_depth(&self) -> (r: usize)
        ensures
            r == self.depth(),
    {
        self.br.nodes.len()
    }

    /// Open a branch-and-bound node on the integer variable of record `idx`, with floor bound
    /// `k`: at the current bounds when no search is open, otherwise as the current child of the
    /// top node (which must be open, with no conflict yet). No child is current yet
    /// ([`Self::branch_install`]).
    pub fn branch_push(&mut self, idx: usize, k: IBig) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
    {
        let ghost bin = *self;
        if idx >= self.vars.len() {
            return Err(solver_error("branch: no such variable"));
        }
        match self.vars[idx].typ {
            VarType::Int => {},
            VarType::Real => {
                return Err(solver_error("branch: not an integer variable"));
            },
        }
        let n = self.br.nodes.len();
        if n == 0 {
            self.br.pending = None;
            self.rs.last = None;
        } else {
            let top = &self.br.nodes[n - 1];
            if !top.cur || (top.owned && !top.installed) || self.br.pending.is_some() {
                return Err(solver_error("branch: the top node has no open child"));
            }
        }
        let ghost b0 = *self;
        let ghost st = if n == 0 {
            bnds(self.vinfo())
        } else {
            self.br.nodes@[n - 1].child@
        };
        let node = BranchNode {
            idx,
            k,
            ceil: false,
            cur: false,
            owned: false,
            installed: false,
            saved: None,
            floor_conflict: Vec::new(),
            node: Ghost(st),
            child: Ghost(st),
            floor: Ghost(st),
        };
        self.br.nodes.push(node);
        proof {
            reveal(Basis::br_ok);
            let ns = self.br.nodes@;
            assert(ns == b0.br.nodes@.push(node));
            assert(self.defs() =~= b0.defs());
            if n > 0 {
                assert(node_ok(b0.br.nodes@[n - 1], self.vars_s(), self.defs()));
            }
            assert forall|i: int| 0 <= i < ns.len() implies node_ok(#[trigger] ns[i], self.vars_s(), self.defs()) by {
                if i < n {
                    assert(ns[i] == b0.br.nodes@[i]);
                }
            }
            assert forall|i: int| 0 <= i < ns.len() - 1 implies (#[trigger] ns[i]).cur && (ns[i].installed || !ns[i].owned) && ns[i
                + 1].node@ == ns[i].child@ by {
                assert(ns[i] == b0.br.nodes@[i]);
                if i + 1 < n {
                    assert(ns[i + 1] == b0.br.nodes@[i + 1]);
                }
            }
            reveal(Basis::rs_ok);
            assert(self.root_bnds() == bin.root_bnds()) by {
                if n > 0 {
                    assert(ns[0] == bin.br.nodes@[0]);
                }
            }
            assert(self.defs() =~= bin.defs());
            Self::lemma_rs_frame(&bin, self);
        }
        Ok(())
    }

    /// Decide the bound of the top node's next child (its floor child, then its ceil child) and
    /// make it current. `false`: the branch bound crosses the opposite bound of the variable,
    /// so the child is pruned at once, with the conflict `{L(x), U(x)}`. `true`: the bound is
    /// asserted (unless the existing one is already as tight) and the child's relaxation must be
    /// solved; a non-basic variable outside the new bound is moved onto it.
    pub fn branch_install(&mut self) -> (r: SolverResult<bool>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
    {
        let n = self.br.nodes.len();
        if n == 0 || self.br.pending.is_some() {
            return Err(solver_error("branch: no node to explore"));
        }
        if self.br.nodes[n - 1].cur {
            return Err(solver_error("branch: the top node already has a current child"));
        }
        let ghost b0 = *self;
        let ghost nd = b0.br.nodes@[n - 1];
        proof {
            reveal(Basis::br_ok);
            assert(node_ok(nd, self.vars_s(), self.defs()));
            assert(bnds(self.vinfo()) == nd.node@);
        }
        let idx = self.br.nodes[n - 1].idx;
        let ceil = self.br.nodes[n - 1].ceil;
        let q = if ceil {
            QDelta::of_ibig(ibig_add(&self.br.nodes[n - 1].k, &ibig_one()))
        } else {
            QDelta::of_ibig(ibig_clone(&self.br.nodes[n - 1].k))
        };
        let ghost gq = q;
        proof {
            assert(qeq(q@, branch_val(ibig_val(nd.k), ceil)));
            assert(self.vinfo()[idx as int].bounds == nd.node@[idx as int]);
        }
        let x = self.vars[idx];
        let crossed = if ceil {
            crosses_upper(&self.variables[idx].bounds, &q)
        } else {
            crosses_lower(&self.variables[idx].bounds, &q)
        };
        if crossed {
            let ghost ch = set_side(nd.node@, idx as int, ceil, Some(gq));
            proof {
                lemma_crossed(self.defs(), self.vars_s(), nd.node@, idx as int, ceil, gq);
            }
            let mut c: Vec<BoundRef> = Vec::new();
            c.push(BoundRef { var: x, side: BoundSide::Lower });
            c.push(BoundRef { var: x, side: BoundSide::Upper });
            proof {
                assert(c@ =~= seq![BoundRef { var: x, side: BoundSide::Lower }, BoundRef { var: x, side: BoundSide::Upper }]);
            }
            self.br.nodes[n - 1].cur = true;
            self.br.nodes[n - 1].owned = true;
            self.br.nodes[n - 1].child = Ghost(ch);
            self.br.pending = Some(c);
            proof {
                assert(ch[idx as int] == (if ceil {
                    Bounds { lower: Some(gq), upper: nd.node@[idx as int].upper }
                } else {
                    Bounds { lower: nd.node@[idx as int].lower, upper: Some(gq) }
                }));
                assert(set_side(nd.node@, idx as int, ceil, side_of(ch[idx as int], ceil)) == ch);
                assert(self.br.nodes@[n - 1].child@ == ch);
                assert(node_ok(self.br.nodes@[n - 1], self.vars_s(), self.defs()));
                self.lemma_top_changed(&b0);
            }
            return Ok(false);
        }
        let tighter = if ceil {
            match &self.variables[idx].bounds.lower {
                None => true,
                Some(l) => matches!(l.compare(&q), std::cmp::Ordering::Less),
            }
        } else {
            match &self.variables[idx].bounds.upper {
                None => true,
                Some(u) => matches!(q.compare(u), std::cmp::Ordering::Less),
            }
        };
        if !tighter {
            // The existing bound is at least as tight: the child's bounds are the node's.
            self.br.nodes[n - 1].cur = true;
            self.br.nodes[n - 1].owned = false;
            self.br.nodes[n - 1].child = Ghost(nd.node@);
            proof {
                assert(node_ok(self.br.nodes@[n - 1], self.vars_s(), self.defs()));
                self.lemma_top_changed(&b0);
            }
            return Ok(true);
        }
        let target = q.duplicate();
        let mut slot = Some(q);
        if ceil {
            core::mem::swap(&mut self.variables[idx].bounds.lower, &mut slot);
        } else {
            core::mem::swap(&mut self.variables[idx].bounds.upper, &mut slot);
        }
        let ghost ch = set_side(nd.node@, idx as int, ceil, Some(gq));
        self.br.nodes[n - 1].saved = slot;
        self.br.nodes[n - 1].cur = true;
        self.br.nodes[n - 1].owned = true;
        self.br.nodes[n - 1].installed = true;
        self.br.nodes[n - 1].child = Ghost(ch);
        proof {
            assert(bnds(self.vinfo()) =~= ch);
            assert(set_side(nd.node@, idx as int, ceil, side_of(ch[idx as int], ceil)) == ch);
            assert(node_ok(self.br.nodes@[n - 1], self.vars_s(), self.defs()));
            self.lemma_top_changed(&b0);
        }
        // Keep a non-basic variable within its bounds: move it onto the new bound.
        let out = if ceil {
            matches!(self.variables[idx].val.compare(&target), std::cmp::Ordering::Less)
        } else {
            matches!(self.variables[idx].val.compare(&target), std::cmp::Ordering::Greater)
        };
        if out {
            if let Owner::NonBasic(col) = self.variables[idx].owner {
                self.update(col, &target)?;
            }
        }
        Ok(true)
    }

    /// The top node changed only in its own fields, and the result satisfies the search
    /// invariant: the frame lemma for the branch methods.
    proof fn lemma_top_changed(&self, b0: &Basis)
        requires
            b0.inv(),
            self.tableau == b0.tableau,
            self.basic == b0.basic,
            self.non_basic == b0.non_basic,
            self.vars == b0.vars,
            self.seen == b0.seen,
            self.forms == b0.forms,
            self.seed == b0.seed,
            self.vals_fresh == b0.vals_fresh,
            self.variables@.len() == b0.variables@.len(),
            forall|i: int|
                0 <= i < self.variables@.len() ==> (#[trigger] self.variables@[i]).val == b0.variables@[i].val
                    && self.variables@[i].var == b0.variables@[i].var && self.variables@[i].owner == b0.variables@[i].owner,
            self.br.nodes@.len() == b0.br.nodes@.len(),
            self.br.nodes@.len() > 0,
            self.rs == b0.rs,
            forall|i: int| 0 <= i < self.br.nodes@.len() - 1 ==> #[trigger] self.br.nodes@[i] == b0.br.nodes@[i],
            node_ok(self.br.nodes@[self.br.nodes@.len() - 1], self.vars_s(), self.defs()),
            self.br.nodes@[self.br.nodes@.len() - 1].node@ == b0.br.nodes@[self.br.nodes@.len() - 1].node@,
            self.br.pending is Some ==> self.br.nodes@[self.br.nodes@.len() - 1].cur && int_inf(
                self.defs(),
                self.vars_s(),
                self.br.nodes@[self.br.nodes@.len() - 1].child@,
                self.br.pending->Some_0@,
            ),
            bnds(self.vinfo()) == (if self.br.nodes@[self.br.nodes@.len() - 1].installed {
                self.br.nodes@[self.br.nodes@.len() - 1].child@
            } else {
                self.br.nodes@[self.br.nodes@.len() - 1].node@
            }),
        ensures
            self.inv(),
    {
        reveal(Basis::br_ok);
        assert(self.defs() =~= b0.defs());
        let n = self.br.nodes@.len();
        let ns = self.br.nodes@;
        let ns0 = b0.br.nodes@;
        assert forall|i: int| 0 <= i < n implies node_ok(#[trigger] ns[i], self.vars_s(), self.defs()) by {
            if i < n - 1 {
                assert(ns[i] == ns0[i]);
                assert(node_ok(ns0[i], b0.vars_s(), b0.defs()));
            }
        }
        assert forall|i: int| 0 <= i < n - 1 implies (#[trigger] ns[i]).cur && (ns[i].installed || !ns[i].owned) && ns[i + 1].node@
            == ns[i].child@ by {
            assert(ns[i] == ns0[i]);
            assert(ns0[i].cur && (ns0[i].installed || !ns0[i].owned) && ns0[i + 1].node@ == ns0[i].child@);
            if i + 1 < n - 1 {
                assert(ns[i + 1] == ns0[i + 1]);
            }
        }
        if self.vals_fresh {
            assert forall|i: int| 0 <= i < self.vinfo().len() implies #[trigger] b0.xr()(i) == self.xr()(i) && b0.xi()(i)
                == self.xi()(i) by {
                assert(self.variables@[i].val == b0.variables@[i].val);
            }
            lemma_rows_hold_ext(b0.tab(), b0.basic_s(), b0.nb_s(), self.vinfo().len() as int, b0.xr(), self.xr());
            lemma_rows_hold_ext(b0.tab(), b0.basic_s(), b0.nb_s(), self.vinfo().len() as int, b0.xi(), self.xi());
        }
        assert forall|i: int| 0 <= i < self.vinfo().len() implies (#[trigger] self.vinfo()[i]).var == self.vars_s()[i] by {
            assert(self.variables@[i].var == b0.variables@[i].var);
        }
        assert(self.root_bnds() == b0.root_bnds()) by {
            if n > 1 {
                assert(ns[0] == ns0[0]);
            }
        }
        Self::lemma_rs_keep(b0, self);
    }

    /// The top node's current child's relaxation is infeasible, with `row` the row of a basic
    /// variable that cannot be brought within its bounds: its conflict ([`Self::conflict`]) is
    /// the child's.
    pub fn branch_leaf(&mut self, row: usize) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
    {
        let n = self.br.nodes.len();
        if n == 0 || self.br.pending.is_some() {
            return Err(solver_error("branch: no open child"));
        }
        let top = &self.br.nodes[n - 1];
        if !top.cur || (top.owned && !top.installed) {
            return Err(solver_error("branch: no open child"));
        }
        let c = self.conflict(row)?;
        let ghost b0 = *self;
        proof {
            reveal(Basis::br_ok);
            self.lemma_infeasible_int(c@);
            let nd = self.br.nodes@[n - 1];
            assert(node_ok(nd, self.vars_s(), self.defs()));
            assert(bnds(self.vinfo()) == nd.child@);
        }
        self.br.pending = Some(c);
        proof {
            self.lemma_top_changed(&b0);
        }
        Ok(())
    }

    /// Put back the bound the top node's branch bound replaced.
    fn restore_top(&mut self)
        requires
            old(self).inv(),
            old(self).br.nodes@.len() > 0,
            old(self).br.pending is Some ==> old(self).br.nodes@[old(self).br.nodes@.len() - 1].cur,
        ensures
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).br.nodes@.len() == old(self).br.nodes@.len(),
            final(self).br.pending == old(self).br.pending,
            final(self).rs == old(self).rs,
            final(self).forms == old(self).forms,
            !final(self).br.nodes@[final(self).br.nodes@.len() - 1].installed,
            forall|i: int| 0 <= i < final(self).br.nodes@.len() - 1 ==> #[trigger] final(self).br.nodes@[i] == old(self).br.nodes@[i],
            final(self).br.nodes@[final(self).br.nodes@.len() - 1].node@ == old(self).br.nodes@[old(self).br.nodes@.len() - 1].node@,
            final(self).br.nodes@[final(self).br.nodes@.len() - 1].child@ == old(self).br.nodes@[old(self).br.nodes@.len()
                - 1].child@,
            final(self).br.nodes@[final(self).br.nodes@.len() - 1].cur == old(self).br.nodes@[old(self).br.nodes@.len() - 1].cur,
            final(self).br.nodes@[final(self).br.nodes@.len() - 1].owned == old(self).br.nodes@[old(self).br.nodes@.len()
                - 1].owned,
            final(self).br.nodes@[final(self).br.nodes@.len() - 1].ceil == old(self).br.nodes@[old(self).br.nodes@.len() - 1].ceil,
            final(self).br.nodes@[final(self).br.nodes@.len() - 1].idx == old(self).br.nodes@[old(self).br.nodes@.len() - 1].idx,
            final(self).br.nodes@[final(self).br.nodes@.len() - 1].k == old(self).br.nodes@[old(self).br.nodes@.len() - 1].k,
            final(self).br.nodes@[final(self).br.nodes@.len() - 1].floor == old(self).br.nodes@[old(self).br.nodes@.len() - 1].floor,
            final(self).br.nodes@[final(self).br.nodes@.len() - 1].floor_conflict == old(self).br.nodes@[old(self).br.nodes@.len()
                - 1].floor_conflict,
    {
        let n = self.br.nodes.len();
        if !self.br.nodes[n - 1].installed {
            return ;
        }
        let ghost b0 = *self;
        let ghost nd = b0.br.nodes@[n - 1];
        proof {
            reveal(Basis::br_ok);
            assert(node_ok(nd, self.vars_s(), self.defs()));
        }
        let idx = self.br.nodes[n - 1].idx;
        let ceil = self.br.nodes[n - 1].ceil;
        let mut slot: Option<QDelta> = None;
        core::mem::swap(&mut self.br.nodes[n - 1].saved, &mut slot);
        if ceil {
            core::mem::swap(&mut self.variables[idx].bounds.lower, &mut slot);
        } else {
            core::mem::swap(&mut self.variables[idx].bounds.upper, &mut slot);
        }
        self.br.nodes[n - 1].installed = false;
        proof {
            reveal(Basis::br_ok);
            let i = idx as int;
            assert(nd.child@ == set_side(nd.node@, i, ceil, side_of(nd.child@[i], ceil)));
            assert(self.vinfo()[i].bounds == (if ceil {
                Bounds { lower: nd.saved, upper: b0.vinfo()[i].bounds.upper }
            } else {
                Bounds { lower: b0.vinfo()[i].bounds.lower, upper: nd.saved }
            }));
            assert(bnds(b0.vinfo()) == nd.child@);
            assert forall|j: int| 0 <= j < bnds(self.vinfo()).len() implies #[trigger] bnds(self.vinfo())[j] == nd.node@[j] by {
                assert(bnds(b0.vinfo())[j] == nd.child@[j]);
                if j != i {
                    assert(self.vinfo()[j] == b0.vinfo()[j]);
                }
            }
            assert(bnds(self.vinfo()) =~= nd.node@);
            assert(node_ok(self.br.nodes@[n - 1], self.vars_s(), self.defs()));
            self.lemma_top_changed(&b0);
        }
    }

    /// The top node's current child is done (pruned with its conflict): put back the bound its
    /// branch bound replaced, if it was installed.
    pub fn branch_restore(&mut self) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
    {
        let n = self.br.nodes.len();
        if n == 0 || self.br.pending.is_none() {
            return Err(solver_error("branch: no finished child"));
        }
        proof {
            reveal(Basis::br_ok);
        }
        self.restore_top();
        Ok(())
    }

    /// Combine the conflict of the top node's current child (already restored) into the node:
    /// * a child whose bounds are the node's, or whose conflict does not cite its branch bound,
    ///   prunes the node with that conflict (`lemma_drop_branch`);
    /// * a floor child whose conflict cites `U(x)` is kept, and the ceil child is next
    ///   ([`BranchNext::Ceil`]);
    /// * a ceil child whose conflict cites `L(x)` prunes the node with the floor conflict without
    ///   `U(x)` and the ceil conflict without `L(x)` (`lemma_resolve`).
    ///
    /// A pruned node is closed, and its conflict becomes its parent's current child's
    /// ([`BranchNext::Up`]) or, for the root, is returned ([`BranchNext::Root`]). Verified: the
    /// root's conflict is an integer conflict of the bounds the search started from, which are
    /// the current bounds again.
    pub fn branch_combine(&mut self) -> (r: SolverResult<BranchNext>)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            r matches Ok(BranchNext::Root(c)) ==> final(self).int_infeasible(c@) && final(self).depth() == 0,
    {
        let n = self.br.nodes.len();
        if n == 0 || self.br.pending.is_none() {
            return Err(solver_error("branch: no conflict to combine"));
        }
        if !self.br.nodes[n - 1].cur || self.br.nodes[n - 1].installed {
            return Err(solver_error("branch: the child is not finished"));
        }
        let ghost b0 = *self;
        let ghost nd = b0.br.nodes@[n - 1];
        let ghost pc = b0.br.pending->Some_0;
        proof {
            reveal(Basis::br_ok);
            assert(node_ok(nd, self.vars_s(), self.defs()));
        }
        let mut p: Option<Vec<BoundRef>> = None;
        core::mem::swap(&mut self.br.pending, &mut p);
        let c = match p {
            Some(c) => c,
            None => {
                return Err(solver_error("branch: no conflict to combine"));
            },
        };
        let idx = self.br.nodes[n - 1].idx;
        let ceil = self.br.nodes[n - 1].ceil;
        let owned = self.br.nodes[n - 1].owned;
        let x = self.vars[idx];
        let bref = BoundRef { var: x, side: if ceil { BoundSide::Lower } else { BoundSide::Upper } };
        proof {
            assert(bref == branch_ref(self.vars_s()[idx as int], ceil));
            assert(unique_at(self.vars_s(), idx as int)) by {
                assert forall|j: int| 0 <= j < self.vars_s().len() && j != idx implies #[trigger] self.vars_s()[j] != self.vars_s()[idx as int] by {
                    assert(self.vars_s()[j].id != self.vars_s()[idx as int].id);
                }
            }
        }
        let cites = owned && refs_contains(&c, bref);
        if cites && !ceil {
            let ghost ch = nd.child@;
            self.br.nodes[n - 1].floor_conflict = c;
            self.br.nodes[n - 1].floor = Ghost(ch);
            self.br.nodes[n - 1].ceil = true;
            self.br.nodes[n - 1].cur = false;
            self.br.nodes[n - 1].owned = false;
            proof {
                self.lemma_top_changed(&b0);
            }
            return Ok(BranchNext::Ceil);
        }
        let ghost defs = self.defs();
        let ghost vars = self.vars_s();
        let r = if cites {
            let lower_x = BoundRef { var: x, side: BoundSide::Lower };
            let upper_x = BoundRef { var: x, side: BoundSide::Upper };
            let r = union_except(&self.br.nodes[n - 1].floor_conflict, upper_x, &c, lower_x);
            proof {
                let i = idx as int;
                let qf = side_of(nd.floor@[i], false)->Some_0;
                let qc = side_of(nd.child@[i], true)->Some_0;
                assert(branch_ref(vars[i], false) == upper_x);
                assert(branch_ref(vars[i], true) == lower_x);
                lemma_resolve(defs, vars, nd.node@, i, ibig_val(nd.k), qf, qc, nd.floor_conflict@, c@, r@);
            }
            r
        } else {
            proof {
                if owned {
                    lemma_drop_branch(defs, vars, nd.node@, idx as int, ceil, side_of(nd.child@[idx as int], ceil), c@);
                }
            }
            c
        };
        // The node is pruned with `r`: close it.
        self.br.nodes.pop();
        proof {
            assert(int_inf(defs, vars, nd.node@, r@));
            assert(self.defs() =~= b0.defs());
            let ns = self.br.nodes@;
            assert(ns =~= b0.br.nodes@.drop_last());
            assert forall|i: int| 0 <= i < ns.len() implies node_ok(#[trigger] ns[i], self.vars_s(), self.defs()) by {
                assert(ns[i] == b0.br.nodes@[i]);
            }
            assert forall|i: int| 0 <= i < ns.len() - 1 implies (#[trigger] ns[i]).cur && (ns[i].installed || !ns[i].owned)
                && ns[i + 1].node@ == ns[i].child@ by {
                assert(ns[i] == b0.br.nodes@[i]);
                assert(ns[i + 1] == b0.br.nodes@[i + 1]);
            }
            if n > 1 {
                let pn = b0.br.nodes@[n - 2];
                assert(pn.cur && (pn.installed || !pn.owned) && nd.node@ == pn.child@);
                assert(node_ok(pn, vars, defs));
            }
        }
        if n == 1 {
            let copy = copy_refs(&r);
            self.rs.last = Some(copy);
            proof {
                assert(bnds(self.vinfo()) == nd.node@);
                assert(self.int_infeasible(r@));
                reveal(Basis::rs_ok);
                assert(b0.root_bnds() == nd.node@);
                assert(self.root_bnds() == nd.node@);
                assert(self.defs() =~= b0.defs());
                Self::lemma_rs_frame(&b0, self);
                Self::lemma_br_empty(self);
            }
            return Ok(BranchNext::Root(r));
        }
        self.br.pending = Some(r);
        proof {
            reveal(Basis::rs_ok);
            assert(self.root_bnds() == b0.root_bnds()) by {
                assert(self.br.nodes@[0] == b0.br.nodes@[0]);
            }
            assert(self.defs() =~= b0.defs());
            Self::lemma_rs_frame(&b0, self);
        }
        Ok(BranchNext::Up)
    }

    /// Close every open node, putting back the bounds their branch bounds replaced (the search
    /// found a solution, ran out of budget, or failed).
    pub fn branch_abort(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).claims_kept(old(self)),
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).depth() == 0,
            final(self).rs_s() == old(self).rs_s(),
            final(self).nforms() == old(self).nforms(),
    {
        let ghost b00 = *self;
        self.br.pending = None;
        proof {
            reveal(Basis::br_ok);
            Self::lemma_br_keep_pending(&b00, self);
        }
        while self.br.nodes.len() > 0
            invariant
                self.inv(),
                self.br.pending is None,
                self.defs() == b00.defs(),
                self.vars_s() == b00.vars_s(),
                self.rs == b00.rs,
                self.nforms() == b00.nforms(),
            decreases self.br.nodes@.len(),
        {
            self.restore_top();
            self.pop_top();
        }
    }

    /// Close the top node, whose branch bound is not installed, with no pending conflict.
    fn pop_top(&mut self)
        requires
            old(self).inv(),
            old(self).br.nodes@.len() > 0,
            old(self).br.pending is None,
            !old(self).br.nodes@[old(self).br.nodes@.len() - 1].installed,
        ensures
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).br.pending is None,
            final(self).br.nodes@.len() == old(self).br.nodes@.len() - 1,
            final(self).rs == old(self).rs,
            final(self).forms == old(self).forms,
    {
        let ghost b0 = *self;
        let ghost n = self.br.nodes@.len();
        self.br.nodes.pop();
        proof {
            reveal(Basis::br_ok);
            let ns = self.br.nodes@;
            let nd = b0.br.nodes@[n - 1];
            assert(ns =~= b0.br.nodes@.drop_last());
            assert(self.defs() =~= b0.defs());
            assert forall|i: int| 0 <= i < ns.len() implies node_ok(#[trigger] ns[i], self.vars_s(), self.defs()) by {
                assert(ns[i] == b0.br.nodes@[i]);
            }
            assert forall|i: int| 0 <= i < ns.len() - 1 implies (#[trigger] ns[i]).cur && (ns[i].installed || !ns[i].owned)
                && ns[i + 1].node@ == ns[i].child@ by {
                assert(ns[i] == b0.br.nodes@[i]);
                assert(ns[i + 1] == b0.br.nodes@[i + 1]);
            }
            if n > 1 {
                let pn = b0.br.nodes@[n - 2];
                assert(pn.cur && (pn.installed || !pn.owned) && nd.node@ == pn.child@);
                assert(node_ok(pn, self.vars_s(), self.defs()));
            }
            reveal(Basis::rs_ok);
            assert(self.root_bnds() == b0.root_bnds()) by {
                if n > 1 {
                    assert(ns[0] == b0.br.nodes@[0]);
                } else {
                    assert(bnds(b0.vinfo()) == nd.node@);
                }
            }
            Self::lemma_rs_frame(&b0, self);
        }
    }

    /// Dropping the pending conflict keeps the search invariant.
    proof fn lemma_br_keep_pending(b0: &Basis, b1: &Basis)
        requires
            b0.inv(),
            b1.tableau == b0.tableau,
            b1.basic == b0.basic,
            b1.non_basic == b0.non_basic,
            b1.vars == b0.vars,
            b1.seen == b0.seen,
            b1.forms == b0.forms,
            b1.seed == b0.seed,
            b1.vals_fresh == b0.vals_fresh,
            b1.variables == b0.variables,
            b1.br.nodes == b0.br.nodes,
            b1.br.pending is None,
            b1.rs == b0.rs,
        ensures
            b1.inv(),
    {
        reveal(Basis::br_ok);
        assert(b1.defs() =~= b0.defs());
        Self::lemma_rs_keep(b0, b1);
    }
}

} // verus!

impl std::fmt::Debug for Refutation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Refutation")
            .field("clause", &self.clause)
            .finish()
    }
}
