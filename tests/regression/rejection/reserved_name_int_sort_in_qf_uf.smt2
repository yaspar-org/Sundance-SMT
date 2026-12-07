; Without the Ints theory, a sort named `Int` is free to declare, but Sundance reads it as
; the integers: this satisfiable input used to be answered `unsat`. It must be rejected.
(set-logic QF_UF)
(declare-sort Int 0)
(declare-fun + (Int Int) Int)
(declare-const a Int)
(declare-const b Int)
(assert (not (= (+ a b) (+ b a))))
(check-sat)
