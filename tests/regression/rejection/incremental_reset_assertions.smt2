; `reset-assertions` removes the contradiction, so the answer is `sat`; solving
; every `assert` made it `unsat`. It must be rejected.
(set-logic QF_UF)
(declare-const p Bool)
(assert (not p))
(assert p)
(reset-assertions)
(check-sat)
