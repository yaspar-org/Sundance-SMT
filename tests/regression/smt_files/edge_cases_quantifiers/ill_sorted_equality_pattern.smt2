; The pattern `(= x y)` over `U` also matches equations between `Int`s. Instances built
; from such matches are ill-sorted (they equate `i` and `k` with the `U` constant `c`), and
; made this satisfiable input `unsat`. Such matches must be skipped. (Satisfiable: `U` has
; the one element `c`, `i = j = 0`, `k = m = 1`.)
(set-logic ALL)
(declare-sort U 0)
(declare-const c U)
(declare-const i Int)
(declare-const j Int)
(declare-const k Int)
(declare-const m Int)
(assert (forall ((x U) (y U)) (! (=> (= x y) (= x c)) :pattern ((= x y)))))
(assert (= i j))
(assert (= k m))
(assert (distinct i k))
(check-sat)
