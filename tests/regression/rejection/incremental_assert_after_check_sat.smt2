; The `check-sat` asks about no assertion, so the answer is `sat`; solving the
; later assertions too made it `unsat`. It must be rejected.
(set-logic QF_UF)
(declare-const p Bool)
(check-sat)
(assert (not p))
(assert p)
