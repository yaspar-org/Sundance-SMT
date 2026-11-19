// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Sparse matrix implementation using mirrored row/column FxHashMaps.
//!
//! Each entry (i, j, v) is stored in both `rows[i]` and `cols[j]`, enabling
//! O(1) access by either row or column. This is the pattern used by most SMT
//! simplex implementations (Yices2, Z3, CVC5).
//!
//! The matrix is verified: it lives in `crate::verified::sparse`, and this module re-exports it.

pub use crate::verified::sparse::{Matrix, SparseError, SparseResult};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arithmetic::lia::types::{Rational, rbig};

    #[test]
    fn new_sparse_matrix() {
        let sp = Matrix::new(2, 2);
        assert!(sp.is_ok());
    }

    #[test]
    fn test_update_or_insert() {
        let mut sp = Matrix::new(2, 2).expect("failed to create new sparse matrix");
        assert_eq!(sp.update_or_insert(0, 0, rbig!(1)), Ok(false)); // element did not exist previously
        assert_eq!(sp.update_or_insert(0, 0, rbig!(2)), Ok(true)); // element **did** exist previously
        assert!(sp.update_or_insert(2, 0, rbig!(3)).is_err()); // element out of bounds
    }

    #[test]
    fn test_multiple_update_or_insert() {
        let mut sp = Matrix::new(2, 2).expect("failed to create new sparse matrix");
        assert_eq!(sp.update_or_insert(0, 0, rbig!(1)), Ok(false));
        assert_eq!(sp.update_or_insert(1, 1, rbig!(2)), Ok(false));
    }

    #[test]
    fn test_2x2_single_insert_get() {
        let mut sp = Matrix::new(2, 2).expect("failed to create new sparse matrix");
        assert!(sp.update_or_insert(0, 0, rbig!(1)).is_ok());
        assert_eq!(sp.get(0, 0), Some(&rbig!(1)));
        assert_eq!(sp.get(0, 1), Some(&rbig!(0)));
        assert_eq!(sp.get(1, 0), Some(&rbig!(0)));
        assert_eq!(sp.get(1, 1), Some(&rbig!(0)));
        assert_eq!(sp.get(2, 2), None);
    }

    #[test]
    fn from_tuples_3x3() {
        let m = Matrix::from_tuples(
            3,
            3,
            vec![(2, 0, rbig!(-1)), (1, 1, rbig!(0)), (0, 2, rbig!(1))],
        )
        .expect("failed to create matrix from tuples");
        assert_eq!(m.get(2, 0), Some(&rbig!(-1)));
        assert_eq!(m.get(1, 1), Some(&rbig!(0)));
        assert_eq!(m.get(0, 2), Some(&rbig!(1)));
        // out of bounds
        assert_eq!(m.get(4, 2), None);
        // test skipping over a non-existent node
        assert_eq!(m.get(0, 1), Some(&rbig!(0)));
        assert_eq!(m.get(1, 0), Some(&rbig!(0)));
        assert_eq!(m.get(2, 2), Some(&rbig!(0)));
    }

    #[test]
    fn test_pivot_validation() {
        let mut m = Matrix::from_tuples(2, 2, vec![(0, 0, rbig!(2)), (0, 1, rbig!(4))])
            .expect("failed to create matrix");

        // Valid pivot should not error on validation
        assert!(m.pivot(0, 0).is_ok());

        // Out of bounds
        assert!(m.pivot(2, 0).is_err());
        assert!(m.pivot(0, 2).is_err());

        // Zero pivot element
        let mut m2 = Matrix::new(2, 2).expect("failed to create matrix");
        assert!(m2.pivot(0, 0).is_err());
    }

    #[test]
    fn test_delete_node() {
        // [ 1   2   0 ]
        // [ 0   3   0 ]
        // [ 0   0   0 ]
        let mut m = Matrix::from_tuples(
            3,
            3,
            vec![(0, 0, rbig!(1)), (0, 1, rbig!(2)), (1, 1, rbig!(3))],
        )
        .expect("failed to create matrix");

        // Delete existing node by inserting zero
        assert_eq!(m.update_or_insert(0, 1, rbig!(0)), Ok(true));
        assert_eq!(m.get(0, 1), Some(&rbig!(0)));

        // Delete non-existent node
        assert_eq!(m.update_or_insert(2, 2, rbig!(0)), Ok(false));

        // Verify other nodes still exist
        assert_eq!(m.get(0, 0), Some(&rbig!(1)));
        assert_eq!(m.get(1, 1), Some(&rbig!(3)));
    }

    #[test]
    fn test_delete_node_skipping() {
        // [ 1   2   0 ]
        // [ 0   3   0 ]
        // [ 4   0   0 ]
        let mut m = Matrix::from_tuples(
            3,
            3,
            vec![
                (0, 0, rbig!(1)),
                (0, 1, rbig!(2)),
                (1, 1, rbig!(3)),
                (2, 0, rbig!(4)),
            ],
        )
        .expect("failed to create matrix");

        // Delete existing node
        assert_eq!(m.update_or_insert(0, 0, rbig!(0)), Ok(true));
        assert_eq!(m.get(0, 0), Some(&rbig!(0)));
        // Verify other nodes still exist
        assert_eq!(m.get(0, 1), Some(&rbig!(2)));
        assert_eq!(m.get(2, 0), Some(&rbig!(4)));
    }

    #[test]
    fn test_pivot_3x3() {
        // Starting matrix:
        // [ 2   4   6 ]
        // [ 1   3   5 ]
        // [ 3   6   9 ]
        let mut m = Matrix::from_tuples(
            3,
            3,
            vec![
                (0, 0, rbig!(2)),
                (0, 1, rbig!(4)),
                (0, 2, rbig!(6)),
                (1, 0, rbig!(1)),
                (1, 1, rbig!(3)),
                (1, 2, rbig!(5)),
                (2, 0, rbig!(3)),
                (2, 1, rbig!(6)),
                (2, 2, rbig!(9)),
            ],
        )
        .expect("failed to create matrix");

        // Pivot on (0, 0) with value 2
        assert!(m.pivot(0, 0).is_ok());

        // Expected result:
        // [ 1/2  -2   -3 ]
        // [ 1/2   1    2 ]
        // [ 3/2   0    0 ]

        // Check pivot element: 2 -> 1/2
        assert_eq!(m.get(0, 0), Some(&rbig!(1 / 2)));

        // Check rest of the pivot row: b -> -b/a
        assert_eq!(m.get(0, 1), Some(&rbig!(-2)));
        assert_eq!(m.get(0, 2), Some(&rbig!(-3)));

        // Check pivot column: c -> c/a
        assert_eq!(m.get(1, 0), Some(&rbig!(1 / 2)));
        assert_eq!(m.get(2, 0), Some(&rbig!(3 / 2)));

        // Check other elements: d - b*c/a
        // (1,1): 3 - 4*1/2 = 1
        assert_eq!(m.get(1, 1), Some(&rbig!(1)));
        // (1,2): 5 - 6*1/2 = 2
        assert_eq!(m.get(1, 2), Some(&rbig!(2)));
        // (2,1): 6 - 4*3/2 = 0 (should be deleted)
        assert_eq!(m.get(2, 1), Some(&rbig!(0)));
        // (2,2): 9 - 6*3/2 = 0 (should be deleted)
        assert_eq!(m.get(2, 2), Some(&rbig!(0)));
    }

    #[test]
    fn test_pivot_sparse_matrix() {
        // Sparse matrix with many zeros
        // [ 5   0   0 ]
        // [ 0   2   0 ]
        // [ 0   0   1 ]
        let mut m = Matrix::from_tuples(
            3,
            3,
            vec![(0, 0, rbig!(5)), (1, 1, rbig!(2)), (2, 2, rbig!(1))],
        )
        .expect("failed to create matrix");

        // Pivot on (0, 0)
        assert!(m.pivot(0, 0).is_ok());

        // Expected:
        // [ 1/5  0   0 ]
        // [ 0    2   0 ]
        // [ 0    0   1 ]
        assert_eq!(m.get(0, 0), Some(&rbig!(1 / 5)));
        assert_eq!(m.get(1, 1), Some(&rbig!(2)));
        assert_eq!(m.get(2, 2), Some(&rbig!(1)));
    }

    #[test]
    fn test_pivot_creates_zeros() {
        // Matrix where pivot creates zeros
        // [ 2   4 ]
        // [ 1   2 ]
        let mut m = Matrix::from_tuples(
            2,
            2,
            vec![
                (0, 0, rbig!(2)),
                (0, 1, rbig!(4)),
                (1, 0, rbig!(1)),
                (1, 1, rbig!(2)),
            ],
        )
        .expect("failed to create matrix");

        // Pivot on (0, 0)
        assert!(m.pivot(0, 0).is_ok());

        // Expected:
        // [ 1/2  -2 ]
        // [ 1/2   0 ]
        assert_eq!(m.get(0, 0), Some(&rbig!(1 / 2)));
        assert_eq!(m.get(0, 1), Some(&rbig!(-2)));
        assert_eq!(m.get(1, 0), Some(&rbig!(1 / 2)));
        assert_eq!(m.get(1, 1), Some(&rbig!(0)));
    }

    #[test]
    fn test_multiple_pivots() {
        // Test sequential pivots
        let mut m = Matrix::from_tuples(
            2,
            2,
            vec![
                (0, 0, rbig!(3)),
                (0, 1, rbig!(6)),
                (1, 0, rbig!(2)),
                (1, 1, rbig!(5)),
            ],
        )
        .expect("failed to create matrix");

        // First pivot on (0, 0)
        assert!(m.pivot(0, 0).is_ok());

        // After first pivot:
        // [ 1/3  -2 ]
        // [ 2/3   1 ]
        assert_eq!(m.get(0, 0), Some(&rbig!(1 / 3)));
        assert_eq!(m.get(0, 1), Some(&rbig!(-2)));
        assert_eq!(m.get(1, 0), Some(&rbig!(2 / 3)));
        assert_eq!(m.get(1, 1), Some(&rbig!(1)));

        // Second pivot on (1, 1)
        assert!(m.pivot(1, 1).is_ok());

        // After second pivot:
        // [ 5/3  -2 ]
        // [-2/3   1 ]
        assert_eq!(m.get(0, 0), Some(&rbig!(5 / 3)));
        assert_eq!(m.get(0, 1), Some(&rbig!(-2)));
        assert_eq!(m.get(1, 0), Some(&rbig!(-2 / 3)));
        assert_eq!(m.get(1, 1), Some(&rbig!(1)));
    }

    #[test]
    fn test_pivot_zero_to_nonzero() {
        let mut m = Matrix::from_tuples(
            2,
            2,
            vec![
                (0, 0, rbig!(2)),
                (0, 1, rbig!(1)),
                (1, 0, rbig!(1)),
                (1, 1, rbig!(0)),
            ],
        )
        .expect("failed to create matrix");
        // Before pivot:
        // [ 2  1 ]
        // [ 1  0 ]
        assert!(m.pivot(0, 0).is_ok());

        // After pivot:
        // [ 1/2  -1/2 ]
        // [ 1/2  -1/2 ]
        assert_eq!(m.get(0, 0), Some(&rbig!(1 / 2)));
        assert_eq!(m.get(0, 1), Some(&rbig!(-1 / 2)));
        assert_eq!(m.get(1, 0), Some(&rbig!(1 / 2)));
        assert_eq!(m.get(1, 1), Some(&rbig!(-1 / 2)));
    }

    #[test]
    fn test_pivot_0_0_diag_plus_row() {
        let tuples = vec![(0, 0, rbig!(2)), (1, 1, rbig!(3)), (0, 1, rbig!(4))];
        let mut m = Matrix::from_tuples(2, 2, tuples).expect("Failed to create matrix");
        m.pivot(0, 0).expect("first pivot failed");
        assert_eq!(m.get(0, 0), Some(&rbig!(1 / 2)));
        m.pivot(0, 0).expect("second pivot failed");
        assert_eq!(m.get(0, 0), Some(&rbig!(2)));
    }

    #[test]
    fn test_pivot_0_0_20diag_plus_row() {
        // Generate 20 tuples with values > 1
        let mut tuples: Vec<(usize, usize, Rational)> = (0..20)
            .map(|i| {
                let row = i;
                let col = i;
                let value = Rational::from(i as i64 + 2); // values >= 2
                (row, col, value)
            })
            .collect();
        // add a non-zero row
        tuples.extend(
            (0..20)
                .map(|i| {
                    let row = 0;
                    let col = i;
                    let value = Rational::from(i as i64 + 3);
                    (row, col, value)
                })
                .collect::<Vec<_>>(),
        );
        let mut m = Matrix::from_tuples(20, 20, tuples).expect("Failed to create matrix");
        m.pivot(0, 0).expect("first pivot failed");
        assert_eq!(m.get(0, 0), Some(&rbig!(1 / 3)));
        m.pivot(0, 0).expect("second pivot failed");
        assert_eq!(m.get(0, 0), Some(&rbig!(3)));
    }

    #[test]
    fn test_pivot_0_0_20diag_plus_row_plus_col() {
        let mut tuples: Vec<(usize, usize, Rational)> = (0..20)
            .map(|i| {
                let row = i;
                let col = i;
                let value = Rational::from(i as i64 + 2); // values >= 2
                (row, col, value)
            })
            .collect();
        // add 5 non-zero entries to the pivot row
        tuples.extend(
            (0..5)
                .map(|i| {
                    let row = 0;
                    let col = (4 * i + 2) % 20;
                    let value = Rational::from(10 * i as i64 + 2);
                    (row, col, value)
                })
                .collect::<Vec<_>>(),
        );
        // add 5 non-zero entries to the pivot col
        tuples.extend(
            (0..5)
                .map(|i| {
                    let row = (4 * i + 3) % 20;
                    let col = 0;
                    let value = Rational::from(100 * i as i64 + 2);
                    (row, col, value)
                })
                .collect::<Vec<_>>(),
        );
        let mut m = Matrix::from_tuples(20, 20, tuples).expect("Failed to create matrix");

        m.pivot(0, 0).expect("first pivot failed");
        assert_eq!(m.get(0, 0), Some(&rbig!(1 / 2)));
        m.pivot(0, 0).expect("second pivot failed");
        assert_eq!(m.get(0, 0), Some(&rbig!(2)));
    }
}
