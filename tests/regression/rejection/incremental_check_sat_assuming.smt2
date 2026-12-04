; The assumption contradicts the assertion, so the answer is `unsat`; ignoring
; the assumption made it `sat`. It must be rejected.
(set-logic QF_UF)
(declare-const p Bool)
(assert p)
(check-sat-assuming ((not p)))
