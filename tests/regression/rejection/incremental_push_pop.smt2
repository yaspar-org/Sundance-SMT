; Sundance solves every `assert` at once, so the popped contradiction made this
; satisfiable script `unsat`. It must be rejected.
(set-logic QF_UF)
(declare-const p Bool)
(push 1)
(assert (not p))
(assert p)
(pop 1)
(check-sat)
