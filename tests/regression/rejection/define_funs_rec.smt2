; Mutually recursive definitions are not inlined either: this unsatisfiable input (3 is odd)
; would be solved with `ev` and `od` uninterpreted. It must be rejected.
(set-logic ALL)
(define-funs-rec ((ev ((n Int)) Bool) (od ((n Int)) Bool))
  ((ite (<= n 0) true (od (- n 1)))
   (ite (<= n 0) false (ev (- n 1)))))
(assert (ev 3))
(check-sat)
