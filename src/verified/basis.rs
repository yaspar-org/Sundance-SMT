// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified basis of the simplex (`arithmetic/lia/lra_solver.rs`): the tableau, which
//! variable owns each row and column, and the definitions the rows were derived from.
//!
//! **The invariant.** Every slack variable the solver adds stands for a linear form: a
//! *definition* `s = Σ aᵢ·xᵢ` (the ghost `defs`, in the order they were added). A tableau row `r`
//! says `x_b = Σ_c T[r][c]·y_c`, where `x_b` is the row's basic variable and `y_c` the column's
//! non-basic one. `Basis::inv` says that every row is a **linear identity implied by the
//! definitions**: it holds under every valuation of the variables that satisfies them
//! (`rows_ok`). This is what the conflict explanation needs: a row with its variables at
//! their bounds is a linear combination of the definitions and the bounds.
//!
//! Every change to the rows keeps it:
//! * [`Basis::from_eqs`] starts from rows that *are* the definitions (`s_r = Σ_c E[r][c]·y_c`);
//! * [`Basis::add_col`] adds a non-basic variable with a zero column;
//! * [`Basis::add_row`] adds a definition `s = Σ aᵢ·xᵢ` and its row, with every basic `xᵢ`
//!   replaced by its own row (`Σ_c T[r][c]·y_c`), which is equal to it under the identities.
//!   Which row or column a variable owns comes from the solver's `var_to_idx` and
//!   `VarInfo::owner` (unverified); `add_row` checks each such hint against its own vectors;
//! * [`Basis::pivot`] is `Matrix::pivot` (specified entry by entry) followed by the exchange of
//!   the two variables, and every row stays an identity by `lemma_row_replace`;
//! * [`Basis::restore`] puts back a [`Snapshot`] taken earlier (the unit cube test undoes its
//!   pivots this way).
//!
//! The definitions are well founded: every slack is fresh when it is added (its id is not among
//! the ids seen so far, `seen`), so a slack's definition mentions only variables that are not
//! slacks of it or of any later definition (`defs_wf`). A valuation of the other variables
//! therefore extends to the slacks, in the order they were added, which is how the conflict
//! explanation will use the invariant.
//!
//! [`Basis::def_matches`] lets the slack cache of the incremental front end reuse a slack only
//! for the same linear form: it compares the form with an exec copy of the slack's definition.
//!
//! The fields are private, so the invariant is carried by encapsulation: every `&mut` method
//! keeps it. The only obligation on the (unverified) callers is that a [`Snapshot`] is restored
//! into the basis it was taken from, with no rows or columns added in between (shim obligation
//! S9, `VERIFICATION_PLAN.md`). Only the sparse tableau is verified; the dense one (used by the
//! from-scratch backend's tests) has no invariant.

use crate::arithmetic::lia::linear_system::Mon;
use crate::arithmetic::lia::solver_result::{SolverError, SolverResult};
use crate::arithmetic::lia::tableau::{TableauError, TableauImpl, TableauKind, TableauResult};
use crate::arithmetic::lia::tableau_dense::TableauDense;
use crate::arithmetic::lia::variables::{Owner, Var, VarType};
use crate::utils::FastDeterministicHashSet;
#[cfg(verus_only)]
use crate::verified::collections_spec::*;
use crate::verified::dashu_spec::*;
#[cfg(verus_only)]
use crate::verified::linear_rel::*;
use crate::verified::sparse::*;
use dashu::rational::RBig;
#[cfg(verus_only)]
use sundance_spec::rat::*;
#[cfg(verus_only)]
use sundance_spec::rel::*;
#[cfg(verus_only)]
use sundance_spec::tableau::*;
use vstd::prelude::*;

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

// ---------------------------------------------------------------------------
// The meaning of the rows
// ---------------------------------------------------------------------------

/// A definition `s = Σ aᵢ·xᵢ`: the slack and the terms.
pub type Def = (Var, Seq<(Var, sundance_spec::rat::Rat)>);

/// Every definition holds under `val`.
pub open spec fn defs_hold(defs: Seq<Def>, val: spec_fn(Var) -> Rat) -> bool {
    forall|k: int| 0 <= k < defs.len() ==> req(val((#[trigger] defs[k]).0), lsum(val, defs[k].1))
}

/// The value of column `c` under `val`: the value of its non-basic variable.
pub open spec fn col_vals(nb: Seq<usize>, vars: Seq<Var>, val: spec_fn(Var) -> Rat) -> spec_fn(int) -> real {
    |c: int| rv(val(vars[nb[c] as int]))
}

/// The coefficients of row `r`.
pub open spec fn row_coefs(m: Matrix, r: int) -> spec_fn(int) -> real {
    |c: int| m.at(r, c)
}

/// Row `r` holds under `val`: `val(x_b) = Σ_c T[r][c]·val(y_c)`.
pub open spec fn row_holds(m: Matrix, basic: Seq<usize>, nb: Seq<usize>, vars: Seq<Var>, val: spec_fn(Var) -> Rat, r: int) -> bool {
    rv(val(vars[basic[r] as int])) == sumr(row_terms(row_coefs(m, r), col_vals(nb, vars, val)), m.nc())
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

/// `a` and `b` have the same variables and coefficients of equal value.
pub open spec fn terms_req(a: Seq<(Var, Rat)>, b: Seq<(Var, Rat)>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).0 == b[i].0 && req(a[i].1, b[i].1)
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

#[verifier::external_body]
fn solver_error(msg: &str) -> SolverError {
    SolverError(msg.to_string())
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
fn copy_terms(terms: &Vec<Mon<RBig>>) -> (r: Vec<Mon<RBig>>)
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

// ---------------------------------------------------------------------------
// Snapshots
// ---------------------------------------------------------------------------

/// A copy of the rows of a [`Basis`] and their owners ([`Basis::snapshot`]), with the variables
/// and definitions they were valid for.
pub struct Snapshot {
    tableau: TableauImpl,
    basic: Vec<usize>,
    non_basic: Vec<usize>,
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

    /// Every row is a linear identity implied by the definitions.
    pub open spec fn inv(&self) -> bool {
        &&& self.is_sparse()
        &&& shape_ok(self.tab(), self.basic_s(), self.nb_s(), self.vars_s())
        &&& defs_wf(self.defs(), self.vars_s(), self.seen_s())
        &&& rows_ok(self.tab(), self.basic_s(), self.nb_s(), self.vars_s(), self.defs())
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

    /// Build the basis of the rows `basic_vars[r] = Σ_c equations[r][c]·non_basic_vars[c]`.
    /// The variables are numbered non-basic first. Every variable id must be distinct (and below
    /// `usize::MAX`); otherwise this is an error.
    pub fn from_eqs(
        kind: TableauKind,
        basic_vars: &Vec<Var>,
        non_basic_vars: &Vec<Var>,
        equations: &Vec<Vec<RBig>>,
    ) -> (r: SolverResult<Basis>)
        ensures
            r matches Ok(b) ==> (kind is Sparse ==> b.inv()) && b.nr() == basic_vars@.len() && b.nc() == non_basic_vars@.len()
                && b.nforms() == 0 && b.vars_s() == non_basic_vars@ + basic_vars@,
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
        // The definitions: row r is `basic_vars[r] = Σ_c equations[r][c]·non_basic_vars[c]`.
        let ghost seed: Seq<Def> = Seq::new(
            nrows as nat,
            |r: int| (basic_vars@[r], Seq::new(equations@[r]@.len(), |c: int| (non_basic_vars@[c], rbig_view(equations@[r]@[c])))),
        );
        let tableau = match kind {
            TableauKind::Dense => {
                let t = dense_from_eqs(nrows, ncols, equations)?;
                return Ok(Basis { tableau: t, basic, non_basic, vars, seen: ids, forms: Vec::new(), seed: Ghost(seed) });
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
        let b = Basis { tableau, basic, non_basic, vars, seen: ids, forms: Vec::new(), seed: Ghost(seed) };
        proof {
            let m = b.tab();
            assert(b.defs() =~= seed);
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
        }
        Ok(b)
    }

    /// Add `v` as a new non-basic variable with an empty column; returns its index (the next
    /// variable index).
    pub fn add_col(&mut self, v: Var) -> (r: SolverResult<usize>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).nforms() == old(self).nforms(),
            r matches Ok(idx) ==> idx == old(self).vars_s().len() && final(self).vars_s() == old(self).vars_s().push(v)
                && final(self).nr() == old(self).nr(),
            r is Err ==> *final(self) == *old(self),
            old(self).vars_s().is_prefix_of(final(self).vars_s()),
    {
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
        self.non_basic.push(new_idx);
        self.vars.push(v);
        self.seen.insert(v.id);
        proof {
            let m0 = b0.tab();
            let m = self.tab();
            assert(b0.vars_s().is_prefix_of(self.vars_s()));
            assert(self.defs() =~= b0.defs());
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
        }
        Ok(new_idx)
    }

    /// Add the definition `slack = Σ terms` and its row, with `slack` basic. `hints[i]` is the
    /// variable index and the owner of `terms[i]`'s variable; they are checked. `slack` must be
    /// fresh (its id not seen before). Returns the new row over the current columns.
    pub fn add_row(&mut self, terms: &Vec<Mon<RBig>>, slack: Var, hints: &Vec<(usize, Owner)>) -> (r: SolverResult<Vec<RBig>>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            r is Ok ==> final(self).defs() == old(self).defs().push((slack, mons_view(terms@)))
                && final(self).nforms() == old(self).nforms() + 1
                && final(self).vars_s() == old(self).vars_s().push(slack)
                && final(self).nr() == old(self).nr() + 1
                && final(self).nc() == old(self).nc(),
            r matches Ok(row) ==> row@.len() == old(self).nc(),
            r is Err ==> *final(self) == *old(self),
            old(self).vars_s().is_prefix_of(final(self).vars_s()),
    {
        if self.seen.contains(&slack.id) {
            return Err(solver_error("add_relation: the slack variable is not fresh"));
        }
        if hints.len() != terms.len() {
            return Err(solver_error("add_relation: wrong number of hints"));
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
        // Register the slack as a new basic variable owning `new_row`.
        let new_idx = self.vars.len();
        self.basic.push(new_idx);
        self.vars.push(slack);
        self.seen.insert(slack.id);
        let form = copy_terms(terms);
        self.forms.push((slack, form));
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
        }
        Ok(row)
    }

    /// Pivot on `(row, col)`: the tableau is pivoted (`Matrix::pivot`) and the basic variable of
    /// `row` and the non-basic variable of `col` change places.
    pub fn pivot(&mut self, row: usize, col: usize) -> (r: TableauResult<()>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).defs() == old(self).defs(),
            final(self).vars_s() == old(self).vars_s(),
            final(self).nforms() == old(self).nforms(),
            final(self).nr() == old(self).nr(),
            final(self).nc() == old(self).nc(),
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
                        assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(self.defs(), val) implies forall|r: int|
                            0 <= r < m.nr() ==> #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                            assert forall|r: int| 0 <= r < m.nr() implies #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                                assert(row_holds(m0, b0.basic_s(), b0.nb_s(), b0.vars_s(), val, r));
                                let v = col_vals(self.nb_s(), self.vars_s(), val);
                                lemma_sumr_ext(row_terms(row_coefs(m, r), v), row_terms(row_coefs(m0, r), v), m.nc());
                            }
                        }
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
            assert forall|val: spec_fn(Var) -> Rat| val_wf(val) && #[trigger] defs_hold(self.defs(), val) implies forall|r: int|
                0 <= r < m.nr() ==> #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, r) by {
                let v = col_vals(b0.nb_s(), b0.vars_s(), val);
                let v2 = col_vals(self.nb_s(), self.vars_s(), val);
                let ar = row_coefs(m0, r0);
                assert(row_holds(m0, b0.basic_s(), b0.nb_s(), b0.vars_s(), val, r0));
                let xr = rv(val(b0.bvar(r0)));
                assert(v2(c0) == xr);
                assert forall|c: int| 0 <= c < n && c != c0 implies #[trigger] v2(c) == v(c) by {
                    assert(self.non_basic@[c] == b0.non_basic@[c]);
                }
                assert forall|i: int| 0 <= i < m.nr() implies #[trigger] row_holds(m, self.basic_s(), self.nb_s(), self.vars_s(), val, i) by {
                    let d2 = row_coefs(m, i);
                    if i == r0 {
                        let e = unit(c0);
                        assert(d2(c0) == ia);
                        assert forall|c: int| 0 <= c < n && c != c0 implies #[trigger] d2(c) == e(c) - ar(c) * ia by {
                            assert(m.at(i, c) == pivot_at(a, r0, c0, i, c));
                        }
                        lemma_row_replace(ar, e, d2, v, v2, n, c0, xr, ia);
                        lemma_unit_row(v, c0, n);
                        assert(self.basic@[r0] == b0.non_basic@[c0]);
                    } else {
                        let d = row_coefs(m0, i);
                        let t = a(i, c0) * ia;
                        let ai = a(i, c0);
                        assert(t * ac == ai) by (nonlinear_arith)
                            requires
                                t == ai * ia,
                                ia * ac == 1real,
                        ;
                        assert(d2(c0) == t);
                        assert forall|c: int| 0 <= c < n && c != c0 implies #[trigger] d2(c) == d(c) - ar(c) * t by {
                            assert(m.at(i, c) == pivot_at(a, r0, c0, i, c));
                        }
                        lemma_row_replace(ar, d, d2, v, v2, n, c0, xr, t);
                        assert(row_holds(m0, b0.basic_s(), b0.nb_s(), b0.vars_s(), val, i));
                        assert(self.basic@[i] == b0.basic@[i]);
                    }
                }
            }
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
        let s = Snapshot { tableau, basic, non_basic, vars: Ghost(self.vars@), defs: Ghost(self.defs()) };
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
    /// added in between).
    pub fn restore(&mut self, s: Snapshot)
        requires
            old(self).inv(),
            s.valid(),
            s.vars_g().is_prefix_of(old(self).vars_s()),
            s.defs_g().is_prefix_of(old(self).defs()),
        ensures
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

} // verus!
