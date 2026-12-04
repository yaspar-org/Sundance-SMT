; Recursive definitions are not inlined, so `f` would be an uninterpreted function: this
; unsatisfiable input (`(f 3)` is 0) used to be answered `sat`. It must be rejected.
(set-logic ALL)
(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (f (- x 1))))
(assert (= (f 3) 1))
(check-sat)
