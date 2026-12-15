; A bitvector term inside a `define-fun` body: the theory check must see the inlined body.
; This satisfiable input (`#b0001` and `#x1` are equal) used to be answered `unsat`.
(set-logic ALL)
(define-fun r () Bool (= #b0001 #x1))
(assert r)
(check-sat)
