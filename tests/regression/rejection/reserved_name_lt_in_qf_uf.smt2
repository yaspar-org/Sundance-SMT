; Without the Ints theory, `<` is free to declare, but Sundance reads it as integer `<`:
; this satisfiable input used to be answered `unsat`. It must be rejected.
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun < (U U) Bool)
(declare-const a U)
(declare-const b U)
(assert (< a b))
(assert (< b a))
(check-sat)
