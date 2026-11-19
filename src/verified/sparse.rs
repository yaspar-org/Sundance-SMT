// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified sparse matrix of the simplex tableau (formerly `arithmetic/lia/sparse.rs`,
//! which re-exports it).
//!
//! Each entry `(i, j, v)` is stored twice, in `rows[i]` and in `cols[j]`, so a pivot can walk a
//! row or a column in time proportional to its non-zero entries (the layout of Yices2, Z3 and
//! cvc5). The fields are private, and every method keeps the invariant `wf`: the two copies
//! agree (the same keys, the same values) and every key is in range. The pivot reads the
//! pivot column from `cols`, so a missing mirror entry would leave a row unpivoted, which is why
//! the invariant matters for soundness.
//!
//! The view of the matrix is its entries as reals (`at(i, j)`, `0` for an absent entry), and
//! [`Matrix::pivot`] is specified entry by entry (`pivot_at`): it solves the pivot row for the
//! pivot column and substitutes it into every other row. `sundance_spec::tableau` shows that this
//! keeps every row a linear identity; the simplex's basis (`verified/basis.rs`) uses it.
//!
//! The matrix holds dashu rationals (T-D3); it used to be generic in the value type, but only
//! `Rational` was used outside the tests.

use crate::utils::FastDeterministicHashMap;
#[cfg(verus_only)]
use crate::verified::collections_spec::*;
use crate::verified::dashu_spec::*;
use dashu::rational::RBig;
use std::fmt;
#[cfg(verus_only)]
use sundance_spec::rat::*;
#[cfg(verus_only)]
use sundance_spec::tableau::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::iter::IteratorSpec;

/// One row or column of the matrix: index -> coefficient.
pub type Line = FastDeterministicHashMap<usize, RBig>;

verus! {

broadcast use {
    group_collections_axioms,
    vstd::std_specs::hash::group_hash_axioms,
    group_dashu_axioms,
};

/// Generic error type for sparse matrix operations
pub struct SparseError(pub String);

/// Generic result type for sparse matrix operations
pub type SparseResult<T> = Result<T, SparseError>;

/// `with_capacity_and_hasher` returns an empty map.
///
/// TRUSTED (T-L1): the FxHash map constructor with a capacity hint is empty, like `default`.
#[verifier::external_body]
#[inline(always)]
pub fn line_with_capacity(n: usize) -> (m: Line)
    ensures
        m@ == Map::<usize, RBig>::empty(),
{
    FastDeterministicHashMap::with_capacity_and_hasher(n, Default::default())
}

/// The value of a dashu rational, as a real.
pub open spec fn rbv(x: RBig) -> real {
    rv(rbig_view(x))
}

/// A result stated up to `req` has the value of the spec operation.
pub proof fn lemma_rbv(x: RBig, a: Rat)
    requires
        a.wf(),
        req(rbig_view(x), a),
    ensures
        rbv(x) == rv(a),
{
    lemma_rv_req(rbig_view(x), a);
}

/// The values of the results of the dashu operations (T-D3), as reals.
pub proof fn lemma_rbv_ops(r: RBig, x: RBig, y: RBig)
    ensures
        req(rbig_view(r), rmul(rbig_view(x), rbig_view(y))) ==> rbv(r) == rbv(x) * rbv(y),
        req(rbig_view(r), radd(rbig_view(x), rbig_view(y))) ==> rbv(r) == rbv(x) + rbv(y),
        req(rbig_view(r), rsub(rbig_view(x), rbig_view(y))) ==> rbv(r) == rbv(x) - rbv(y),
        req(rbig_view(r), rneg(rbig_view(x))) ==> rbv(r) == -rbv(x),
        req(rbig_view(r), rzero()) ==> rbv(r) == 0real,
        rbig_view(r).num == 0 <==> rbv(r) == 0real,
{
    let (xv, yv) = (rbig_view(x), rbig_view(y));
    lemma_rat_ops_wf(xv, yv);
    lemma_rv_ops(xv, yv);
    lemma_rv_req(rbig_view(r), rmul(xv, yv));
    lemma_rv_req(rbig_view(r), radd(xv, yv));
    lemma_rv_req(rbig_view(r), rsub(xv, yv));
    lemma_rv_req(rbig_view(r), rneg(xv));
    lemma_rv_req(rbig_view(r), rzero());
    lemma_rv_int(0);
}

/// The value of `ia = 1 / a`.
pub proof fn lemma_rbv_inv(ia: RBig, a: RBig, one: RBig)
    requires
        req(rbig_view(one), rone()),
        rbig_view(a).num != 0,
        req(rbig_view(ia), rdiv(rbig_view(one), rbig_view(a))),
    ensures
        rbv(a) != 0real,
        rbv(ia) == 1real / rbv(a),
{
    let (o, av) = (rbig_view(one), rbig_view(a));
    lemma_rdiv(o, av);
    lemma_rat_ops_wf(av, rdiv(o, av));
    lemma_rbv(ia, rdiv(o, av));
    lemma_rv_ops(av, rdiv(o, av));
    lemma_rv_req(rmul(av, rdiv(o, av)), o);
    lemma_rbv(one, rone());
    lemma_rv_int(1);
    lemma_rv_req(av, rzero());
    lemma_rv_int(0);
    let (x, y) = (rbv(a), rbv(ia));
    assert(x * y == 1real);
    assert(x != 0real) by (nonlinear_arith)
        requires
            x * y == 1real,
    ;
    assert(y == 1real / x) by (nonlinear_arith)
        requires
            x * y == 1real,
            x != 0real,
    ;
}

/// The entry `(i, j)` after pivoting the matrix `a` (entries as reals) on `(row, col)`, with
/// `ia = 1 / a(row, col)`: the pivot row is solved for the pivot column, and `t = a(i, col)·ia`
/// times it is subtracted from every other row.
pub open spec fn pivot_at(a: spec_fn(int, int) -> real, row: int, col: int, i: int, j: int) -> real {
    let ia = 1real / a(row, col);
    if i == row {
        if j == col {
            ia
        } else {
            -(a(row, j) * ia)
        }
    } else {
        let t = a(i, col) * ia;
        if j == col {
            t
        } else {
            a(i, j) - a(row, j) * t
        }
    }
}

/// Sparse matrix stored as row vectors with a mirrored column index.
///
/// Both `rows[i]` and `cols[j]` store the same coefficient for entry (i, j),
/// enabling O(1) access by either row or column during pivot operations.
pub struct Matrix {
    rows: Vec<Line>,  // rows[i]: col -> coefficient
    cols: Vec<Line>,  // cols[j]: row -> coefficient
    zero: RBig,
}

/// [TableauSparse] wraps a sparse matrix over the rationals and implements the `Tableau`
/// interface (`arithmetic/lia/tableau_sparse.rs`, which re-exports it).
pub struct TableauSparse {
    pub matrix: Matrix,
}

impl Matrix {
    pub closed spec fn nr(&self) -> int {
        self.rows@.len() as int
    }

    pub closed spec fn nc(&self) -> int {
        self.cols@.len() as int
    }

    /// `rows[i]` has an entry at `j`.
    pub closed spec fn rk(&self, i: int, j: int) -> bool {
        0 <= i < self.rows@.len() && 0 <= j <= usize::MAX && self.rows@[i]@.contains_key(j as usize)
    }

    /// `cols[j]` has an entry at `i`.
    pub closed spec fn ck(&self, j: int, i: int) -> bool {
        0 <= j < self.cols@.len() && 0 <= i <= usize::MAX && self.cols@[j]@.contains_key(i as usize)
    }

    pub closed spec fn rval(&self, i: int, j: int) -> RBig {
        self.rows@[i]@[j as usize]
    }

    pub closed spec fn cval(&self, j: int, i: int) -> RBig {
        self.cols@[j]@[i as usize]
    }

    /// The entry `(i, j)`, as a real (`0` if absent).
    pub closed spec fn at(&self, i: int, j: int) -> real {
        if self.rk(i, j) {
            rbv(self.rval(i, j))
        } else {
            0real
        }
    }

    /// The entries as a function.
    pub open spec fn ats(&self) -> spec_fn(int, int) -> real {
        |i: int, j: int| self.at(i, j)
    }

    /// The two copies of every entry agree, and every key is in range.
    pub closed spec fn wf(&self) -> bool {
        &&& req(rbig_view(self.zero), rzero())
        &&& forall|i: int, j: int|
            #[trigger] self.rk(i, j) ==> 0 <= j < self.nc() && self.ck(j, i) && rbig_view(self.cval(j, i))
                == rbig_view(self.rval(i, j))
        &&& forall|j: int, i: int| #[trigger] self.ck(j, i) ==> 0 <= i < self.nr() && self.rk(i, j)
    }

    /// Entries out of range are zero.
    pub proof fn lemma_at_out(&self, i: int, j: int)
        requires
            self.wf(),
            !(0 <= i < self.nr() && 0 <= j < self.nc()),
        ensures
            self.at(i, j) == 0real,
    {
    }

    /// The same shape and entries.
    pub open spec fn same(&self, other: &Matrix) -> bool {
        &&& self.nr() == other.nr()
        &&& self.nc() == other.nc()
        &&& forall|i: int, j: int| #[trigger] self.at(i, j) == other.at(i, j)
    }

    /// Create a new sparse zero matrix of nrows x ncols.
    pub fn new(nrows: usize, ncols: usize) -> (r: SparseResult<Self>)
        ensures
            r matches Ok(m) ==> m.wf() && m.nr() == nrows && m.nc() == ncols && forall|i: int, j: int|
                #[trigger] m.at(i, j) == 0real,
    {
        if nrows == 0 || ncols == 0 {
            return Err(dims_error());
        }
        let mut rows: Vec<Line> = Vec::new();
        let mut cols: Vec<Line> = Vec::new();
        let mut i: usize = 0;
        while i < nrows
            invariant
                i <= nrows,
                rows@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] rows@[k])@ == Map::<usize, RBig>::empty(),
            decreases nrows - i,
        {
            rows.push(Line::default());
            i = i + 1;
        }
        let mut j: usize = 0;
        while j < ncols
            invariant
                j <= ncols,
                cols@.len() == j,
                forall|k: int| 0 <= k < j ==> (#[trigger] cols@[k])@ == Map::<usize, RBig>::empty(),
            decreases ncols - j,
        {
            cols.push(Line::default());
            j = j + 1;
        }
        let m = Self { rows, cols, zero: rbig_zero() };
        assert forall|i: int, j: int| !m.rk(i, j) && !m.ck(j, i) by {
            if 0 <= i < m.rows@.len() {
                assert(m.rows@[i]@ == Map::<usize, RBig>::empty());
            }
            if 0 <= j < m.cols@.len() {
                assert(m.cols@[j]@ == Map::<usize, RBig>::empty());
            }
        }
        Ok(m)
    }

    /// Create a new sparse matrix from a vector of tuples (row, col, value).
    ///
    /// Returns an error if any tuple contains row or col indices out of bounds.
    /// Zero values are not inserted.
    pub fn from_tuples(nrows: usize, ncols: usize, t: Vec<(usize, usize, RBig)>) -> (r: SparseResult<Self>)
        ensures
            r matches Ok(m) ==> m.wf() && m.nr() == nrows && m.nc() == ncols,
    {
        let mut matrix = Self::new(nrows, ncols)?;
        let mut k: usize = 0;
        while k < t.len()
            invariant
                matrix.wf(),
                matrix.nr() == nrows,
                matrix.nc() == ncols,
            decreases t.len() - k,
        {
            let e = &t[k];
            let (row, col, value) = (e.0, e.1, &e.2);
            if !rbig_is_zero(value) {
                matrix.update_or_insert(row, col, rbig_clone(value))?;
            }
            k = k + 1;
        }
        Ok(matrix)
    }

    /// Return the number of rows in the matrix.
    pub fn nrows(&self) -> (r: usize)
        ensures
            r == self.nr(),
    {
        self.rows.len()
    }

    /// Return the number of columns in the matrix.
    pub fn ncols(&self) -> (r: usize)
        ensures
            r == self.nc(),
    {
        self.cols.len()
    }

    /// The entries of `row`: column -> coefficient. Every key is a column, and a column that is
    /// not a key has a zero entry.
    pub fn row_line(&self, row: usize) -> (l: &Line)
        requires
            self.wf(),
            row < self.nr(),
        ensures
            forall|j: usize| #[trigger] l@.contains_key(j) ==> (j as int) < self.nc() && self.at(row as int, j as int) == rbv(l@[j]),
            forall|j: int| 0 <= j < self.nc() && !l@.contains_key(j as usize) ==> self.at(row as int, j) == 0real,
    {
        proof {
            assert forall|j: usize| #[trigger] self.rows@[row as int]@.contains_key(j) implies (j as int) < self.nc() && self.at(row as int, j as int)
                == rbv(self.rows@[row as int]@[j]) by {
                assert(self.rk(row as int, j as int));
            }
        }
        &self.rows[row]
    }

    /// The entries of `col`: row -> coefficient. Every key is a row, and a row that is not a key
    /// has a zero entry.
    pub fn col_line(&self, col: usize) -> (l: &Line)
        requires
            self.wf(),
            col < self.nc(),
        ensures
            forall|i: usize| #[trigger] l@.contains_key(i) ==> (i as int) < self.nr() && self.at(i as int, col as int) == rbv(l@[i]),
            forall|i: int| 0 <= i < self.nr() && !l@.contains_key(i as usize) ==> self.at(i, col as int) == 0real,
    {
        proof {
            assert forall|i: usize| #[trigger] self.cols@[col as int]@.contains_key(i) implies (i as int) < self.nr() && self.at(i as int, col as int)
                == rbv(self.cols@[col as int]@[i]) by {
                assert(self.ck(col as int, i as int));
                assert(self.rk(i as int, col as int));
                lemma_rv_req(rbig_view(self.cval(col as int, i as int)), rbig_view(self.rval(i as int, col as int)));
            }
            assert forall|i: int| 0 <= i < self.nr() && !self.cols@[col as int]@.contains_key(i as usize) implies self.at(i, col as int) == 0real by {
                if self.rk(i, col as int) {
                    assert(self.ck(col as int, i));
                }
            }
        }
        &self.cols[col]
    }

    /// Get the value of an element in the matrix.
    ///
    /// Returns `Some(&zero)` if the element coordinates are in-bounds but no
    /// entry exists. Returns `None` if the indices are out of bounds.
    pub fn get(&self, row: usize, col: usize) -> (r: Option<&RBig>)
        requires
            self.wf(),
        ensures
            r is Some == (row < self.nr() && col < self.nc()),
            r matches Some(v) ==> rbv(*v) == self.at(row as int, col as int),
    {
        if row >= self.rows.len() || col >= self.cols.len() {
            return None;
        }
        match self.rows[row].get(&col) {
            Some(v) => Some(v),
            None => {
                proof {
                    lemma_rbv(self.zero, rzero());
                    lemma_rv_int(0);
                }
                Some(&self.zero)
            },
        }
    }

    /// Insert or update an entry in the matrix.
    ///
    /// If `val` is zero, the entry is removed (maintaining sparsity).
    /// Returns `Ok(true)` if an existing entry was updated, `Ok(false)` if a
    /// new entry was inserted. Returns `Err` if indices are out of bounds.
    ///
    /// This is an O(1) operation.
    pub fn update_or_insert(&mut self, row: usize, col: usize, val: RBig) -> (r: SparseResult<bool>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).nr() == old(self).nr(),
            final(self).nc() == old(self).nc(),
            r is Ok == (row < old(self).nr() && col < old(self).nc()),
            forall|i: int, j: int|
                #[trigger] final(self).at(i, j) == if r is Ok && i == row && j == col {
                    rbv(val)
                } else {
                    old(self).at(i, j)
                },
    {
        if row >= self.rows.len() || col >= self.cols.len() {
            return Err(bounds_error(row, col, self.rows.len(), self.cols.len()));
        }
        let existed = self.rows[row].contains_key(&col);
        self.set_entry(row, col, val);
        Ok(existed)
    }

    /// Set the entry `(row, col)` in both copies, removing it if `val` is zero.
    fn set_entry(&mut self, row: usize, col: usize, val: RBig)
        requires
            old(self).wf(),
            row < old(self).nr(),
            col < old(self).nc(),
        ensures
            final(self).wf(),
            final(self).nr() == old(self).nr(),
            final(self).nc() == old(self).nc(),
            forall|i: int, j: int|
                #[trigger] final(self).at(i, j) == if i == row && j == col {
                    rbv(val)
                } else {
                    old(self).at(i, j)
                },
    {
        let ghost m0 = *self;
        if rbig_is_zero(&val) {
            self.rows[row].remove(&col);
            self.cols[col].remove(&row);
            proof {
                assert forall|i: int| 0 <= i < self.rows@.len() && i != row implies #[trigger] self.rows@[i] == m0.rows@[i] by {}
                assert forall|j: int| 0 <= j < self.cols@.len() && j != col implies #[trigger] self.cols@[j] == m0.cols@[j] by {}
                lemma_rv_int(0);
                lemma_rv_req(rbig_view(val), rzero());
                assert forall|i: int, j: int| #[trigger] self.rk(i, j) == (m0.rk(i, j) && !(i == row && j == col))
                    by {
                    if i == row && 0 <= i < self.rows@.len() {
                        assert(self.rows@[i]@ == m0.rows@[i]@.remove(col));
                    }
                }
                assert forall|j: int, i: int| #[trigger] self.ck(j, i) == (m0.ck(j, i) && !(i == row && j == col))
                    by {
                    if j == col && 0 <= j < self.cols@.len() {
                        assert(self.cols@[j]@ == m0.cols@[j]@.remove(row));
                    }
                }
                assert forall|i: int, j: int| self.rk(i, j) implies #[trigger] self.rval(i, j) == m0.rval(i, j) by {
                    if i == row {
                        assert(self.rows@[i]@ == m0.rows@[i]@.remove(col));
                    }
                }
                assert forall|j: int, i: int| self.ck(j, i) implies #[trigger] self.cval(j, i) == m0.cval(j, i) by {
                    if j == col {
                        assert(self.cols@[j]@ == m0.cols@[j]@.remove(row));
                    }
                }
                assert forall|i: int, j: int|
                    #[trigger] self.at(i, j) == if i == row && j == col {
                        rbv(val)
                    } else {
                        m0.at(i, j)
                    } by {
                    if !(i == row && j == col) && self.rk(i, j) {
                        assert(self.rval(i, j) == m0.rval(i, j));
                    }
                }
            }
            return;
        }
        self.rows[row].insert(col, rbig_clone(&val));
        self.cols[col].insert(row, val);
        proof {
            assert forall|i: int| 0 <= i < self.rows@.len() && i != row implies #[trigger] self.rows@[i] == m0.rows@[i] by {}
            assert forall|j: int| 0 <= j < self.cols@.len() && j != col implies #[trigger] self.cols@[j] == m0.cols@[j] by {}
            assert forall|i: int, j: int| #[trigger] self.rk(i, j) == (m0.rk(i, j) || (i == row && j == col)) by {
                if i == row && 0 <= i < self.rows@.len() {
                    assert(self.rows@[i]@.dom() == m0.rows@[i]@.dom().insert(col));
                }
            }
            assert forall|j: int, i: int| #[trigger] self.ck(j, i) == (m0.ck(j, i) || (i == row && j == col)) by {
                if j == col && 0 <= j < self.cols@.len() {
                    assert(self.cols@[j]@.dom() == m0.cols@[j]@.dom().insert(row));
                }
            }
            assert forall|i: int, j: int| self.rk(i, j) implies #[trigger] rbig_view(self.rval(i, j)) == if i == row
                && j == col {
                rbig_view(val)
            } else {
                rbig_view(m0.rval(i, j))
            } by {}
            assert forall|j: int, i: int| self.ck(j, i) implies #[trigger] rbig_view(self.cval(j, i)) == if i == row
                && j == col {
                rbig_view(val)
            } else {
                rbig_view(m0.cval(j, i))
            } by {}
            assert forall|i: int, j: int|
                #[trigger] self.at(i, j) == if i == row && j == col {
                    rbv(val)
                } else {
                    m0.at(i, j)
                } by {
                if self.rk(i, j) {
                    assert(rbig_view(self.rval(i, j)) == if i == row && j == col {
                        rbig_view(val)
                    } else {
                        rbig_view(m0.rval(i, j))
                    });
                }
            }
            assert forall|i: int, j: int| #[trigger] self.rk(i, j) implies 0 <= j < self.nc() && self.ck(j, i)
                && rbig_view(self.cval(j, i)) == rbig_view(self.rval(i, j)) by {
                assert(rbig_view(self.rval(i, j)) == if i == row && j == col {
                    rbig_view(val)
                } else {
                    rbig_view(m0.rval(i, j))
                });
                assert(rbig_view(self.cval(j, i)) == if i == row && j == col {
                    rbig_view(val)
                } else {
                    rbig_view(m0.cval(j, i))
                });
            }
        }
    }


    /// Append an empty row to the matrix, returning its index (= the old `nrows`).
    ///
    /// Used to grow the tableau incrementally when a new relation (slack row) is added
    /// to a live simplex solver. Insert entries afterwards with [`Self::update_or_insert`].
    pub fn add_row(&mut self) -> (r: usize)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r == old(self).nr(),
            final(self).nr() == old(self).nr() + 1,
            final(self).nc() == old(self).nc(),
            forall|i: int, j: int| #[trigger] final(self).at(i, j) == old(self).at(i, j),
    {
        let ghost m0 = *self;
        self.rows.push(Line::default());
        proof {
            assert forall|i: int, j: int| #[trigger] self.rk(i, j) == m0.rk(i, j) by {
                if 0 <= i < m0.rows@.len() {
                    assert(self.rows@[i] == m0.rows@[i]);
                }
                if i == m0.rows@.len() {
                    assert(self.rows@[i]@ == Map::<usize, RBig>::empty());
                }
            }
            assert forall|i: int, j: int| self.rk(i, j) implies #[trigger] self.rval(i, j) == m0.rval(i, j) by {
                assert(self.rows@[i] == m0.rows@[i]);
            }
            assert(self.cols == m0.cols);
            assert forall|j: int, i: int| #[trigger] self.ck(j, i) == m0.ck(j, i) by {}
            assert forall|j: int, i: int| self.ck(j, i) implies #[trigger] self.cval(j, i) == m0.cval(j, i) by {}
            assert forall|i: int, j: int| #[trigger] self.at(i, j) == m0.at(i, j) by {
                if self.rk(i, j) {
                    assert(self.rval(i, j) == m0.rval(i, j));
                }
            }
        }
        self.rows.len() - 1
    }

    /// Append an empty column to the matrix, returning its index (= the old `ncols`).
    ///
    /// Used to grow the tableau incrementally when a relation introduces a variable the
    /// solver has not seen before. Insert entries afterwards with [`Self::update_or_insert`].
    pub fn add_col(&mut self) -> (r: usize)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r == old(self).nc(),
            final(self).nr() == old(self).nr(),
            final(self).nc() == old(self).nc() + 1,
            forall|i: int, j: int| #[trigger] final(self).at(i, j) == old(self).at(i, j),
    {
        let ghost m0 = *self;
        self.cols.push(Line::default());
        proof {
            assert forall|j: int, i: int| #[trigger] self.ck(j, i) == m0.ck(j, i) by {
                if 0 <= j < m0.cols@.len() {
                    assert(self.cols@[j] == m0.cols@[j]);
                }
                if j == m0.cols@.len() {
                    assert(self.cols@[j]@ == Map::<usize, RBig>::empty());
                }
            }
            assert forall|j: int, i: int| self.ck(j, i) implies #[trigger] self.cval(j, i) == m0.cval(j, i) by {
                assert(self.cols@[j] == m0.cols@[j]);
            }
            assert forall|i: int, j: int| #[trigger] self.rk(i, j) == m0.rk(i, j) by {}
        }
        self.cols.len() - 1
    }

    /// `acc[c] += a·self[row][c]` for every column `c`.
    pub fn accumulate_row(&self, row: usize, a: &RBig, acc: &mut Vec<RBig>)
        requires
            self.wf(),
            row < self.nr(),
            old(acc)@.len() == self.nc(),
        ensures
            final(acc)@.len() == old(acc)@.len(),
            forall|c: int| 0 <= c < self.nc() ==> #[trigger] rbv(final(acc)@[c]) == rbv(old(acc)@[c]) + rbv(*a) * self.at(row as int, c),
    {
        let ghost acc0 = acc@;
        let ghost m = self.rows@[row as int]@;
        let mut it = self.rows[row].iter();
        let ghost all = it.remaining();
        let ghost mut n: int = 0;
        loop
            invariant
                0 <= n <= all.len(),
                it.remaining() == all.skip(n),
                it.obeys_prophetic_iter_laws(),
                all.len() == m.dom().len(),
                forall|q: int| 0 <= q < all.len() ==> m.contains_key(*(#[trigger] all[q]).0) && m[*all[q].0] == *all[q].1,
                forall|k: usize| #[trigger] m.contains_key(k) ==> all.contains((&k, &m[k])),
                all.no_duplicates(),
                m == self.rows@[row as int]@,
                self.wf(),
                row < self.nr(),
                acc0.len() == self.nc(),
                acc@.len() == acc0.len(),
                forall|c: int|
                    0 <= c < acc0.len() ==> #[trigger] rbv(acc@[c]) == rbv(acc0[c]) + if exists|q: int|
                        0 <= q < n && *all[q].0 == c {
                        rbv(*a) * rbv(m[c as usize])
                    } else {
                        0real
                    },
            ensures
                n == all.len(),
            decreases m.dom().len() - n,
        {
            match it.next() {
                Some((c, t)) => {
                    let ghost cq = *c;
                    proof {
                        assert(all.skip(n)[0] == all[n]);
                        assert(all[n] == (c, t));
                        assert(m.contains_key(cq));
                        assert(self.rows@[row as int]@.contains_key(cq));
                        assert((cq as int) as usize == cq);
                        assert(0 <= cq as int <= usize::MAX);
                        assert(self.rk(row as int, cq as int));
                        assert(cq < acc@.len());
                    }
                    let prod = rbig_mul(a, t);
                    let ghost before = acc@;
                    let cur = rbig_add(&acc[*c], &prod);
                    acc.set(*c, cur);
                    proof {
                        lemma_rbv_ops(prod, *a, *t);
                        lemma_rbv_ops(cur, before[cq as int], prod);
                        assert forall|c2: int|
                            0 <= c2 < acc0.len() implies #[trigger] rbv(acc@[c2]) == rbv(acc0[c2]) + if exists|q: int|
                                0 <= q < n + 1 && *all[q].0 == c2 {
                                rbv(*a) * rbv(m[c2 as usize])
                            } else {
                                0real
                            } by {
                            if c2 == cq {
                                assert(!exists|q: int| 0 <= q < n && *all[q].0 == c2) by {
                                    if exists|q: int| 0 <= q < n && *all[q].0 == c2 {
                                        let q = choose|q: int| 0 <= q < n && *all[q].0 == c2;
                                        assert(all[q] == all[n]);
                                    }
                                }
                                assert(*all[n].0 == c2);
                            } else {
                                assert(acc@[c2] == before[c2]);
                                assert((exists|q: int| 0 <= q < n + 1 && *all[q].0 == c2) == (exists|q: int|
                                    0 <= q < n && *all[q].0 == c2));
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
            assert forall|c: int| 0 <= c < self.nc() implies #[trigger] rbv(acc@[c]) == rbv(acc0[c]) + rbv(*a) * self.at(
                row as int,
                c,
            ) by {
                if self.rk(row as int, c) {
                    let k = c as usize;
                    assert(all.contains((&k, &m[k])));
                    let q = choose|q: int| 0 <= q < all.len() && all[q] == (&k, &m[k]);
                    assert(*all[q].0 == c);
                } else {
                    assert(!exists|q: int| 0 <= q < n && *all[q].0 == c);
                    assert(rbv(*a) * 0real == 0real) by (nonlinear_arith);
                }
            }
        }
    }

    /// Perform a pivot operation on the NxM matrix at the specified row and column.
    ///
    /// The pivot transforms matrix elements according to:
    ///
    /// - Pivot element: a -> 1/a
    /// - Pivot row (non-pivot col): b -> -b/a
    /// - Pivot column (non-pivot row): c -> c/a
    /// - Other elements: d -> d - b*c/a (where b is from the original pivot row, c from pivot col)
    ///
    /// Entries that become zero are removed from the sparse representation.
    pub fn pivot(&mut self, row: usize, col: usize) -> (r: SparseResult<()>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).nr() == old(self).nr(),
            final(self).nc() == old(self).nc(),
            r is Ok ==> row < old(self).nr() && col < old(self).nc() && old(self).at(row as int, col as int) != 0real
                && forall|i: int, j: int|
                0 <= i < old(self).nr() && 0 <= j < old(self).nc() ==> #[trigger] final(self).at(i, j) == pivot_at(
                    old(self).ats(),
                    row as int,
                    col as int,
                    i,
                    j,
                ),
            r is Err ==> final(self).same(old(self)),
    {
        if row >= self.rows.len() || col >= self.cols.len() {
            return Err(bounds_error(row, col, self.rows.len(), self.cols.len()));
        }
        let pivot_value = match self.rows[row].get(&col) {
            Some(v) => rbig_clone(v),
            None => return Err(zero_pivot_error()),
        };
        if rbig_is_zero(&pivot_value) {
            return Err(zero_pivot_error());
        }
        let one = rbig_one();
        let inv_pivot = rbig_div(&one, &pivot_value);
        let ghost m0 = *self;
        let ghost a = m0.ats();
        let ghost (r0, c0) = (row as int, col as int);
        let ghost ia = 1real / a(r0, c0);
        proof {
            assert(m0.nc() <= usize::MAX && m0.nr() <= usize::MAX);
            lemma_rbv_inv(inv_pivot, pivot_value, one);
            assert(m0.rk(r0, c0));
            assert(rbv(pivot_value) == a(r0, c0));
        }
        // Step 1: take the original pivot row out (worst case O(M)).
        let len = self.rows[row].len();
        let mut snap = line_with_capacity(len);
        std::mem::swap(&mut self.rows[row], &mut snap);
        let ghost sm = snap@;
        proof {
            assert(sm == m0.rows@[r0]@);
        }
        // Step 2: write the new pivot row into both copies (worst case O(M)).
        let mut it2 = snap.iter();
        let ghost all2 = it2.remaining();
        let ghost mut n2: int = 0;
        let ghost mut done: Set<usize> = Set::empty();
        loop
            invariant
                0 <= n2 <= all2.len(),
                it2.remaining() == all2.skip(n2),
                it2.obeys_prophetic_iter_laws(),
                all2.len() == sm.dom().len(),
                forall|q: int| 0 <= q < all2.len() ==> sm.contains_key(*(#[trigger] all2[q]).0) && sm[*all2[q].0] == *all2[q].1,
                forall|k: usize| #[trigger] sm.contains_key(k) ==> all2.contains((&k, &sm[k])),
                all2.no_duplicates(),
                sm == snap@,
                sm == m0.rows@[r0]@,
                m0.wf(),
                r0 == row && c0 == col && r0 < m0.nr() && c0 < m0.nc(),
                a == m0.ats(),
                ia == 1real / a(r0, c0),
                rbv(inv_pivot) == ia,
                self.rows@.len() == m0.rows@.len(),
                self.cols@.len() == m0.cols@.len(),
                forall|i: int| 0 <= i < self.rows@.len() && i != r0 ==> #[trigger] self.rows@[i] == m0.rows@[i],
                forall|q: int| 0 <= q < n2 ==> #[trigger] done.contains(*all2[q].0),
                forall|k: usize| #[trigger] done.contains(k) ==> sm.contains_key(k),
                forall|k: usize| #[trigger] done.contains(k) ==> exists|q: int| 0 <= q < n2 && *all2[q].0 == k,
                forall|k: usize| #[trigger] self.rows@[r0]@.contains_key(k) == done.contains(k),
                forall|k: usize|
                    #[trigger] done.contains(k) ==> rbv(self.rows@[r0]@[k]) == pivot_at(a, r0, c0, r0, k as int),
                forall|j: int|
                    0 <= j < self.cols@.len() ==> (#[trigger] self.cols@[j])@.dom() == m0.cols@[j]@.dom(),
                forall|j: int, i: usize|
                    0 <= j < self.cols@.len() && i != row && #[trigger] self.cols@[j]@.contains_key(i) ==> self.cols@[j]@[i]
                        == m0.cols@[j]@[i],
                forall|k: usize|
                    #[trigger] done.contains(k) ==> rbig_view(self.cols@[k as int]@[row]) == rbig_view(self.rows@[r0]@[k]),
            ensures
                n2 == all2.len(),
            decreases sm.dom().len() - n2,
        {
            match it2.next() {
                Some((j, b)) => {
                    let ghost jj = *j;
                    proof {
                        assert(all2.skip(n2)[0] == all2[n2]);
                        assert(sm.contains_key(jj) && sm[jj] == *b);
                        assert(m0.rk(r0, jj as int));
                        assert(!done.contains(jj)) by {
                            if done.contains(jj) {
                                let q = choose|q: int| 0 <= q < n2 && *all2[q].0 == jj;
                                assert(all2[q] == all2[n2]);
                            }
                        }
                    }
                    let v = if *j == col {
                        rbig_clone(&inv_pivot)
                    } else {
                        let p = rbig_mul(b, &inv_pivot);
                        let v = rbig_neg(&p);
                        proof {
                            lemma_rbv_ops(p, *b, inv_pivot);
                            lemma_rbv_ops(v, p, p);
                            assert(rbv(*b) == a(r0, jj as int));
                        }
                        v
                    };
                    proof {
                        assert(rbv(v) == pivot_at(a, r0, c0, r0, jj as int));
                    }
                    let ghost pre = *self;
                    let ghost vv = rbig_view(v);
                    self.rows[row].insert(*j, rbig_clone(&v));
                    self.cols[*j].insert(row, v);
                    proof {
                        assert(m0.ck(jj as int, r0));
                        assert forall|i: int| 0 <= i < self.rows@.len() && i != r0 implies #[trigger] self.rows@[i] == pre.rows@[i] by {}
                        assert forall|i: int| 0 <= i < self.cols@.len() && i != jj implies #[trigger] self.cols@[i] == pre.cols@[i] by {}
                        assert(self.rows@[r0]@ == pre.rows@[r0]@.insert(jj, self.rows@[r0]@[jj]));
                        assert(rbig_view(self.rows@[r0]@[jj]) == vv);
                        assert(self.cols@[jj as int]@ == pre.cols@[jj as int]@.insert(row, self.cols@[jj as int]@[row]));
                        assert(rbig_view(self.cols@[jj as int]@[row]) == vv);
                        assert(pre.cols@[jj as int]@.dom().contains(row));
                        done = done.insert(jj);
                        n2 = n2 + 1;
                        assert forall|j2: int|
                            0 <= j2 < self.cols@.len() implies (#[trigger] self.cols@[j2])@.dom() == m0.cols@[j2]@.dom() by {
                            if j2 == jj {
                                assert(self.cols@[j2]@.dom() == pre.cols@[j2]@.dom().insert(row));
                            }
                        }
                        assert forall|k: usize| #[trigger] done.contains(k) implies exists|q: int| 0 <= q < n2 && *all2[q].0 == k by {
                            if k != jj {
                                let q = choose|q: int| 0 <= q < n2 - 1 && *all2[q].0 == k;
                                assert(0 <= q < n2 && *all2[q].0 == k);
                            } else {
                                assert(*all2[n2 - 1].0 == k);
                            }
                        }
                        assert forall|k: usize|
                            #[trigger] done.contains(k) implies rbig_view(self.cols@[k as int]@[row]) == rbig_view(self.rows@[r0]@[k]) by {
                            if k != jj {
                                assert(self.cols@[k as int] == pre.cols@[k as int]);
                            }
                        }
                    }
                },
                None => {
                    proof {
                        assert(all2.skip(n2).len() == 0);
                    }
                    break ;
                },
            }
        }
        proof {
            assert forall|k: usize| #[trigger] sm.contains_key(k) implies done.contains(k) by {
                assert(all2.contains((&k, &sm[k])));
                let q = choose|q: int| 0 <= q < all2.len() && all2[q] == (&k, &sm[k]);
                assert(*all2[q].0 == k);
            }
            assert forall|i: int, j: int| #[trigger] self.rk(i, j) == m0.rk(i, j) by {
                if i == r0 && 0 <= j <= usize::MAX {
                    assert(self.rows@[r0]@.contains_key(j as usize) == done.contains(j as usize));
                }
            }
            assert forall|j: int, i: int| #[trigger] self.ck(j, i) == m0.ck(j, i) by {
                if 0 <= j < self.cols@.len() {
                    assert(self.cols@[j]@.dom() == m0.cols@[j]@.dom());
                }
            }
            assert forall|i: int, j: int| self.rk(i, j) implies #[trigger] rbig_view(self.cval(j, i)) == rbig_view(self.rval(i, j)) by {
                assert(m0.rk(i, j));
                if i == r0 {
                    assert(done.contains(j as usize));
                } else {
                    assert(self.rows@[i] == m0.rows@[i]);
                    assert(m0.ck(j, i));
                    assert(self.cols@[j]@.contains_key(i as usize));
                }
            }
            assert(self.wf());
            assert forall|i: int, j: int| 0 <= i < m0.nr() && i != r0 implies #[trigger] self.at(i, j) == a(i, j) by {
                assert(self.rows@[i] == m0.rows@[i]);
            }
            assert forall|j: int| 0 <= j < m0.nc() implies #[trigger] self.at(r0, j) == pivot_at(a, r0, c0, r0, j) by {
                if !self.rk(r0, j) {
                    assert(!m0.rk(r0, j));
                    assert(a(r0, j) == 0real);
                    assert(j != c0);
                    assert(0real * ia == 0real) by (nonlinear_arith);
                } else {
                    assert(done.contains(j as usize));
                }
            }
        }
        // Step 3: snapshot the pivot column (the rows with a non-zero entry in column `col`, other
        // than the pivot row). Worst case O(N).
        let pivot_col_rows = self.col_except(col, row);
        let ghost pcr = pivot_col_rows@;
        proof {
            assert forall|i: int| 0 <= i < m0.nr() && i != r0 implies #[trigger] self.at(i, c0) == a(i, c0) by {}
            assert forall|i: int| 0 <= i < m0.nr() && i != r0 && #[trigger] a(i, c0) != 0real implies exists|q: int|
                0 <= q < pcr.len() && pcr[q].0 == i by {
                assert(self.at(i, c0) == a(i, c0));
            }
            assert forall|q: int| 0 <= q < pcr.len() implies rbv((#[trigger] pcr[q]).1) == a(pcr[q].0 as int, c0) by {
                assert(self.at(pcr[q].0 as int, c0) == a(pcr[q].0 as int, c0));
            }
        }
        // Step 4: update the other rows (for each, the pivot row's columns). Rows with no entry in
        // the pivot column are unaffected (d -> d - b*0 = d), so nothing to do.
        let mut p: usize = 0;
        while p < pivot_col_rows.len()
            invariant
                p <= pivot_col_rows@.len(),
                pivot_col_rows@ == pcr,
                forall|q: int| 0 <= q < pcr.len() ==> {
                    &&& (#[trigger] pcr[q]).0 != row
                    &&& 0 <= pcr[q].0 < m0.nr()
                    &&& rbv(pcr[q].1) == a(pcr[q].0 as int, c0)
                },
                forall|q1: int, q2: int| 0 <= q1 < q2 < pcr.len() ==> (#[trigger] pcr[q1]).0 != (#[trigger] pcr[q2]).0,
                forall|i: int| 0 <= i < m0.nr() && i != r0 && #[trigger] a(i, c0) != 0real ==> exists|q: int|
                    0 <= q < pcr.len() && pcr[q].0 == i,
                sm == snap@,
                sm == m0.rows@[r0]@,
                m0.wf(),
                m0.nc() <= usize::MAX,
                r0 == row && c0 == col && r0 < m0.nr() && c0 < m0.nc(),
                m0.rk(r0, c0),
                a == m0.ats(),
                ia == 1real / a(r0, c0),
                rbv(inv_pivot) == ia,
                self.wf(),
                self.nr() == m0.nr(),
                self.nc() == m0.nc(),
                forall|j: int| 0 <= j < m0.nc() ==> #[trigger] self.at(r0, j) == pivot_at(a, r0, c0, r0, j),
                forall|q: int, j: int|
                    0 <= q < p && 0 <= j < m0.nc() ==> #[trigger] self.at(pcr[q].0 as int, j) == pivot_at(
                        a,
                        r0,
                        c0,
                        pcr[q].0 as int,
                        j,
                    ),
                forall|i: int, j: int|
                    0 <= i < m0.nr() && i != r0 && (forall|q: int| 0 <= q < p ==> (#[trigger] pcr[q]).0 != i) ==> #[trigger] self.at(i, j)
                        == a(i, j),
            decreases pcr.len() - p,
        {
            let i = pivot_col_rows[p].0;
            let ghost ii = i as int;
            // Hoist c/a: same for every column j in this row
            let c_over_a = rbig_mul(&pivot_col_rows[p].1, &inv_pivot);
            let ghost t = a(ii, c0) * ia;
            let ghost pre = *self;
            proof {
                lemma_rbv_ops(c_over_a, pivot_col_rows@[p as int].1, inv_pivot);
                assert(rbv(c_over_a) == t);
                assert forall|q: int| 0 <= q < p implies (#[trigger] pcr[q]).0 != i by {}
                assert forall|k: usize| #[trigger] snap@.contains_key(k) implies (k as int) < self.nc() by {
                    assert(m0.rk(r0, k as int));
                }
            }
            self.eliminate(i, col, &c_over_a, &snap);
            proof {
                assert forall|j: int| 0 <= j < m0.nc() implies #[trigger] self.at(ii, j) == pivot_at(a, r0, c0, ii, j) by {
                    assert(pre.at(ii, j) == a(ii, j));
                    if sm.contains_key(j as usize) {
                        assert(m0.rk(r0, j));
                        assert(rbv(sm[j as usize]) == a(r0, j));
                    } else {
                        assert(!m0.rk(r0, j));
                        assert(a(r0, j) == 0real);
                        assert(j != c0);
                        assert(0real * t == 0real) by (nonlinear_arith);
                    }
                }
                assert forall|q: int, j: int|
                    0 <= q < p + 1 && 0 <= j < m0.nc() implies #[trigger] self.at(pcr[q].0 as int, j) == pivot_at(
                        a,
                        r0,
                        c0,
                        pcr[q].0 as int,
                        j,
                    ) by {
                    if q == p {
                        assert(pcr[q].0 as int == ii);
                    } else {
                        assert(pcr[q].0 != pcr[p as int].0);
                        assert(pre.at(pcr[q].0 as int, j) == pivot_at(a, r0, c0, pcr[q].0 as int, j));
                    }
                }
                assert forall|i2: int, j: int|
                    0 <= i2 < m0.nr() && i2 != r0 && (forall|q: int| 0 <= q < p + 1 ==> (#[trigger] pcr[q]).0 != i2) implies #[trigger] self.at(i2, j)
                        == a(i2, j) by {
                    assert(pcr[p as int].0 != i2);
                    assert(forall|q: int| 0 <= q < p ==> (#[trigger] pcr[q]).0 != i2);
                    assert(pre.at(i2, j) == a(i2, j));
                }
                assert forall|j: int| 0 <= j < m0.nc() implies #[trigger] self.at(r0, j) == pivot_at(a, r0, c0, r0, j) by {
                    assert(pre.at(r0, j) == pivot_at(a, r0, c0, r0, j));
                }
            }
            p = p + 1;
        }
        proof {
            assert forall|i: int, j: int| 0 <= i < m0.nr() && 0 <= j < m0.nc() implies #[trigger] self.at(i, j) == pivot_at(
                a,
                r0,
                c0,
                i,
                j,
            ) by {
                if i != r0 && !exists|q: int| 0 <= q < pcr.len() && pcr[q].0 == i {
                    assert(forall|q: int| 0 <= q < pcr.len() ==> (#[trigger] pcr[q]).0 != i);
                    assert(a(i, c0) == 0real);
                    assert(0real * ia == 0real) by (nonlinear_arith);
                    let ar = a(r0, j);
                    assert(ar * 0real == 0real) by (nonlinear_arith);
                } else if i != r0 {
                    let q = choose|q: int| 0 <= q < pcr.len() && pcr[q].0 == i;
                    assert(self.at(pcr[q].0 as int, j) == pivot_at(a, r0, c0, pcr[q].0 as int, j));
                }
            }
        }
        Ok(())
    }

    /// The entries `(i, v)` of column `col` other than row `row`.
    fn col_except(&self, col: usize, row: usize) -> (r: Vec<(usize, RBig)>)
        requires
            self.wf(),
            col < self.nc(),
            row < self.nr(),
        ensures
            forall|q: int| 0 <= q < r@.len() ==> {
                &&& (#[trigger] r@[q]).0 != row
                &&& 0 <= r@[q].0 < self.nr()
                &&& rbv(r@[q].1) == self.at(r@[q].0 as int, col as int)
            },
            forall|q1: int, q2: int| 0 <= q1 < q2 < r@.len() ==> (#[trigger] r@[q1]).0 != (#[trigger] r@[q2]).0,
            forall|i: int| 0 <= i < self.nr() && i != row && #[trigger] self.at(i, col as int) != 0real ==> exists|q: int|
                0 <= q < r@.len() && r@[q].0 == i,
    {
        let mut out: Vec<(usize, RBig)> = Vec::new();
        let mut it = self.cols[col].iter();
        let ghost cm = self.cols@[col as int]@;
        let ghost all = it.remaining();
        let ghost mut n: int = 0;
        loop
            invariant
                0 <= n <= all.len(),
                it.remaining() == all.skip(n),
                it.obeys_prophetic_iter_laws(),
                all.len() == cm.dom().len(),
                forall|q: int| 0 <= q < all.len() ==> cm.contains_key(*(#[trigger] all[q]).0) && cm[*all[q].0] == *all[q].1,
                forall|k: usize| #[trigger] cm.contains_key(k) ==> all.contains((&k, &cm[k])),
                all.no_duplicates(),
                cm == self.cols@[col as int]@,
                self.wf(),
                col < self.nc(),
                forall|q: int| 0 <= q < out@.len() ==> {
                    &&& (#[trigger] out@[q]).0 != row
                    &&& cm.contains_key(out@[q].0)
                    &&& rbig_view(out@[q].1) == rbig_view(cm[out@[q].0])
                    &&& exists|q2: int| 0 <= q2 < n && *all[q2].0 == out@[q].0
                },
                forall|q: int| 0 <= q < n && *(#[trigger] all[q]).0 != row ==> exists|p: int|
                    0 <= p < out@.len() && out@[p].0 == *all[q].0,
                forall|p1: int, p2: int|
                    0 <= p1 < p2 < out@.len() ==> (#[trigger] out@[p1]).0 != (#[trigger] out@[p2]).0,
            ensures
                n == all.len(),
            decreases cm.dom().len() - n,
        {
            match it.next() {
                Some((i, c)) => {
                    let ghost ii = *i;
                    proof {
                        assert(all.skip(n)[0] == all[n]);
                        assert(cm.contains_key(ii) && cm[ii] == *c);
                    }
                    let ghost out0 = out@;
                    if *i != row {
                        proof {
                            assert forall|p: int| 0 <= p < out@.len() implies (#[trigger] out@[p]).0 != ii by {
                                let q2 = choose|q2: int| 0 <= q2 < n && *all[q2].0 == out@[p].0;
                                if out@[p].0 == ii {
                                    assert(all[q2] == all[n]);
                                }
                            }
                        }
                        out.push((*i, rbig_clone(c)));
                    }
                    proof {
                        assert forall|q: int| 0 <= q < n + 1 && *(#[trigger] all[q]).0 != row implies exists|p: int|
                            0 <= p < out@.len() && out@[p].0 == *all[q].0 by {
                            if q < n {
                                let p = choose|p: int| 0 <= p < out0.len() && out0[p].0 == *all[q].0;
                                assert(out@[p] == out0[p]);
                            } else {
                                assert(out@[out@.len() - 1].0 == ii);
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
            assert forall|q: int| 0 <= q < out@.len() implies {
                &&& (#[trigger] out@[q]).0 != row
                &&& 0 <= out@[q].0 < self.nr()
                &&& rbv(out@[q].1) == self.at(out@[q].0 as int, col as int)
            } by {
                let i = out@[q].0 as int;
                assert(self.ck(col as int, i));
                assert(self.rk(i, col as int));
                assert(rbig_view(self.cval(col as int, i)) == rbig_view(self.rval(i, col as int)));
            }
            assert forall|i: int| 0 <= i < self.nr() && i != row && #[trigger] self.at(i, col as int) != 0real implies exists|q: int|
                0 <= q < out@.len() && out@[q].0 == i by {
                assert(self.rk(i, col as int));
                assert(self.ck(col as int, i));
                let k = i as usize;
                assert(cm.contains_key(k));
                assert(all.contains((&k, &cm[k])));
                let q3 = choose|q3: int| 0 <= q3 < all.len() && all[q3] == (&k, &cm[k]);
                assert(*all[q3].0 == k);
            }
        }
        out
    }

    /// Row `i` minus `t` times the old pivot row `snap`, except that the pivot column becomes `t`.
    fn eliminate(&mut self, i: usize, col: usize, t: &RBig, snap: &Line)
        requires
            old(self).wf(),
            i < old(self).nr(),
            col < old(self).nc(),
            old(self).nc() <= usize::MAX,
            forall|k: usize| #[trigger] snap@.contains_key(k) ==> (k as int) < old(self).nc(),
        ensures
            final(self).wf(),
            final(self).nr() == old(self).nr(),
            final(self).nc() == old(self).nc(),
            forall|i2: int, j: int| i2 != i ==> #[trigger] final(self).at(i2, j) == old(self).at(i2, j),
            forall|j: int|
                0 <= j < old(self).nc() ==> #[trigger] final(self).at(i as int, j) == if snap@.contains_key(j as usize) {
                    if j == col {
                        rbv(*t)
                    } else {
                        old(self).at(i as int, j) - rbv(snap@[j as usize]) * rbv(*t)
                    }
                } else {
                    old(self).at(i as int, j)
                },
    {
        let ghost m0 = *self;
        let ghost sm = snap@;
        let ghost ii = i as int;
        let mut it = snap.iter();
        let ghost all = it.remaining();
        let ghost mut n: int = 0;
        let ghost mut done: Set<usize> = Set::empty();
        loop
            invariant
                0 <= n <= all.len(),
                it.remaining() == all.skip(n),
                it.obeys_prophetic_iter_laws(),
                all.len() == sm.dom().len(),
                forall|q: int| 0 <= q < all.len() ==> sm.contains_key(*(#[trigger] all[q]).0) && sm[*all[q].0] == *all[q].1,
                forall|k: usize| #[trigger] sm.contains_key(k) ==> all.contains((&k, &sm[k])),
                all.no_duplicates(),
                sm == snap@,
                forall|k: usize| #[trigger] sm.contains_key(k) ==> (k as int) < m0.nc(),
                forall|q: int| 0 <= q < n ==> #[trigger] done.contains(*all[q].0),
                forall|k: usize| #[trigger] done.contains(k) ==> exists|q: int| 0 <= q < n && *all[q].0 == k,
                ii == i,
                i < m0.nr(),
                col < m0.nc(),
                m0.nc() <= usize::MAX,
                self.wf(),
                self.nr() == m0.nr(),
                self.nc() == m0.nc(),
                forall|i2: int, j: int| i2 != ii ==> #[trigger] self.at(i2, j) == m0.at(i2, j),
                forall|j: int|
                    #![trigger self.at(ii, j)]
                    0 <= j <= usize::MAX ==> self.at(ii, j) == if done.contains(j as usize) {
                        if j == col {
                            rbv(*t)
                        } else {
                            m0.at(ii, j) - rbv(sm[j as usize]) * rbv(*t)
                        }
                    } else {
                        m0.at(ii, j)
                    },
            ensures
                n == all.len(),
            decreases sm.dom().len() - n,
        {
            match it.next() {
                Some((j, b)) => {
                    let ghost jj = *j as int;
                    proof {
                        assert(all.skip(n)[0] == all[n]);
                        assert(sm.contains_key(*j) && sm[*j] == *b);
                        assert(!done.contains(*j)) by {
                            if done.contains(*j) {
                                let q = choose|q: int| 0 <= q < n && *all[q].0 == *j;
                                assert(all[q] == all[n]);
                            }
                        }
                        assert(self.at(ii, jj) == m0.at(ii, jj));
                    }
                    let ghost pre = *self;
                    if *j == col {
                        // Pivot column entry: c -> c/a
                        self.set_entry(i, *j, rbig_clone(t));
                    } else {
                        // General case: d -> d - b*c/a
                        let prod = rbig_mul(b, t);
                        let new_val = match self.rows[i].get(j) {
                            Some(d) => {
                                let nv = rbig_sub(d, &prod);
                                proof {
                                    assert(self.rk(ii, jj));
                                    lemma_rbv_ops(nv, *d, prod);
                                }
                                nv
                            },
                            None => {
                                let nv = rbig_neg(&prod);
                                proof {
                                    assert(!self.rk(ii, jj));
                                    lemma_rbv_ops(nv, prod, prod);
                                }
                                nv
                            },
                        };
                        proof {
                            lemma_rbv_ops(prod, *b, *t);
                        }
                        self.set_entry(i, *j, new_val);
                    }
                    proof {
                        done = done.insert(*j);
                        n = n + 1;
                        assert forall|k: usize| #[trigger] done.contains(k) implies exists|q: int| 0 <= q < n && *all[q].0 == k by {
                            if k != *j {
                                let q = choose|q: int| 0 <= q < n - 1 && *all[q].0 == k;
                                assert(0 <= q < n && *all[q].0 == k);
                            } else {
                                assert(*all[n - 1].0 == k);
                            }
                        }
                        assert forall|j2: int|
                            #![trigger self.at(ii, j2)]
                            0 <= j2 <= usize::MAX implies self.at(ii, j2) == if done.contains(j2 as usize) {
                                if j2 == col {
                                    rbv(*t)
                                } else {
                                    m0.at(ii, j2) - rbv(sm[j2 as usize]) * rbv(*t)
                                }
                            } else {
                                m0.at(ii, j2)
                            } by {
                            if j2 != jj {
                                assert(self.at(ii, j2) == pre.at(ii, j2));
                            }
                        }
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
            assert forall|j: int| 0 <= j < m0.nc() implies (#[trigger] sm.contains_key(j as usize) == done.contains(j as usize)) by {
                let k = j as usize;
                if sm.contains_key(k) {
                    assert(all.contains((&k, &sm[k])));
                    let q = choose|q: int| 0 <= q < all.len() && all[q] == (&k, &sm[k]);
                    assert(*all[q].0 == k);
                }
                if done.contains(k) {
                    let q = choose|q: int| 0 <= q < n && *all[q].0 == k;
                }
            }
            assert forall|j: int| 0 <= j < m0.nc() implies #[trigger] self.at(ii, j) == if sm.contains_key(j as usize) {
                if j == col {
                    rbv(*t)
                } else {
                    m0.at(ii, j) - rbv(sm[j as usize]) * rbv(*t)
                }
            } else {
                m0.at(ii, j)
            } by {
                assert(sm.contains_key(j as usize) == done.contains(j as usize));
            }
        }
    }

    /// A copy with the same entries (used to snapshot the tableau).
    pub fn duplicate(&self) -> (r: Matrix)
        requires
            self.wf(),
        ensures
            r.wf(),
            r.same(self),
    {
        let rows = self.rows.clone();
        let cols = self.cols.clone();
        let r = Matrix { rows, cols, zero: rbig_clone(&self.zero) };
        proof {
            assert forall|i: int| 0 <= i < r.rows@.len() implies #[trigger] r.rows@[i]@.dom() == self.rows@[i]@.dom()
                && forall|j: usize| #[trigger] r.rows@[i]@.contains_key(j) ==> rbig_view(r.rows@[i]@[j]) == rbig_view(self.rows@[i]@[j]) by {
                assert(cloned(self.rows@[i], r.rows@[i]));
            }
            assert forall|j: int| 0 <= j < r.cols@.len() implies #[trigger] r.cols@[j]@.dom() == self.cols@[j]@.dom()
                && forall|i: usize| #[trigger] r.cols@[j]@.contains_key(i) ==> rbig_view(r.cols@[j]@[i]) == rbig_view(self.cols@[j]@[i]) by {
                assert(cloned(self.cols@[j], r.cols@[j]));
            }
            assert forall|i: int, j: int| #[trigger] r.rk(i, j) == self.rk(i, j) by {
                if 0 <= i < r.rows@.len() {
                    assert(r.rows@[i]@.dom() == self.rows@[i]@.dom());
                }
            }
            assert forall|j: int, i: int| #[trigger] r.ck(j, i) == self.ck(j, i) by {
                if 0 <= j < r.cols@.len() {
                    assert(r.cols@[j]@.dom() == self.cols@[j]@.dom());
                }
            }
            assert forall|i: int, j: int| r.rk(i, j) implies #[trigger] rbig_view(r.rval(i, j)) == rbig_view(self.rval(i, j)) by {
                assert(r.rows@[i]@.contains_key(j as usize));
            }
            assert forall|j: int, i: int| r.ck(j, i) implies #[trigger] rbig_view(r.cval(j, i)) == rbig_view(self.cval(j, i)) by {
                assert(r.cols@[j]@.contains_key(i as usize));
            }
            assert forall|i: int, j: int| #[trigger] r.at(i, j) == self.at(i, j) by {
                if r.rk(i, j) {
                    assert(rbig_view(r.rval(i, j)) == rbig_view(self.rval(i, j)));
                }
            }
            assert forall|i: int, j: int| #[trigger] r.rk(i, j) implies 0 <= j < r.nc() && r.ck(j, i) && rbig_view(r.cval(j, i))
                == rbig_view(r.rval(i, j)) by {
                assert(rbig_view(r.rval(i, j)) == rbig_view(self.rval(i, j)));
                assert(rbig_view(r.cval(j, i)) == rbig_view(self.cval(j, i)));
            }
        }
        r
    }
}

#[verifier::external_body]
fn zero_pivot_error() -> SparseError {
    SparseError("pivot element is zero".to_string())
}

#[verifier::external_body]
fn dims_error() -> SparseError {
    SparseError("nrows and ncols must be > 0".to_string())
}

#[verifier::external_body]
fn bounds_error(row: usize, col: usize, nrows: usize, ncols: usize) -> SparseError {
    SparseError(format!(
        "position ({}, {}) is out of bounds for matrix with dimensions {} x {}",
        row, col, nrows, ncols
    ))
}

} // verus!

impl fmt::Debug for SparseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SparseError").field(&self.0).finish()
    }
}

impl PartialEq for SparseError {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for SparseError {}

impl fmt::Display for SparseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl std::error::Error for SparseError {}

impl Clone for TableauSparse {
    fn clone(&self) -> Self {
        TableauSparse {
            matrix: self.matrix.duplicate(),
        }
    }
}

impl fmt::Debug for TableauSparse {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TableauSparse")
            .field("matrix", &self.matrix)
            .finish()
    }
}

impl Clone for Matrix {
    fn clone(&self) -> Self {
        self.duplicate()
    }
}

impl fmt::Debug for Matrix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> Result<(), std::fmt::Error> {
        writeln!(f, "Matrix {}x{}:", self.nrows(), self.ncols())?;
        for (i, row) in self.rows.iter().enumerate() {
            write!(f, "  row {i}: ")?;
            let mut entries: Vec<_> = row.iter().collect();
            entries.sort_by_key(|(col, _)| *col);
            for (col, val) in entries {
                write!(f, "({col}, {val:?}) ")?;
            }
            writeln!(f)?;
        }
        Ok(())
    }
}

impl Matrix {
    /// Iterate the non-zero entries `(col, value)` of `row`, in unspecified order.
    pub fn row_iter(&self, row: usize) -> impl Iterator<Item = (usize, &RBig)> {
        self.rows[row].iter().map(|(c, v)| (*c, v))
    }

    /// Iterate the non-zero entries `(row, value)` of `col`, in unspecified order.
    pub fn col_iter(&self, col: usize) -> impl Iterator<Item = (usize, &RBig)> {
        self.cols[col].iter().map(|(r, v)| (*r, v))
    }

    /// Return the number of non-zero entries in the given column.
    pub fn col_nnz(&self, col: usize) -> usize {
        self.cols.get(col).map_or(0, |c| c.len())
    }
}
