# The Sundance Soundness Claim, Explained

This document explains the top-level soundness argument formalized in
`verification/spec/` (see also `VERIFICATION_PLAN.md`). Names refer to the Verus
definitions in `semantics.rs`, `clauses.rs`, `soundness.rs`, and `top.rs`.

## The claim

Build Sundance with `cargo build --no-default-features` and run it as

```
sundance-smt --verified-fragment [options] file.smt2
```

where the options, if any, are among `--debug`, `--stats`, `--proof`, `--partial-proof` and
`--trail-out`, which only write output, and `--timeout`, which can only stop the search early
(with `unknown`). **If it prints `unsat`, the script's assertions have no model:** no
interpretation of the script's sorts and symbols makes all of them true. Each uninterpreted
sort gets some non-empty domain, `Int` is the integers, a datatype's values are its finite
constructor trees, and what SMT-LIB leaves unspecified (a selector applied to the wrong
constructor, division by zero) is chosen freely by the interpretation (Part 1).

The claim holds under three conditions, which the solver checks before the search:

- **The configuration.** With `--verified-fragment`, every other option must have its default
  value (giving the default explicitly is fine); the SAT backend may also be CaDiCaL, in a
  build with `--features cadical`. Another arithmetic backend, MiniSat, a non-default search heuristic or `--ddsmt` is an error, before the input is read.
- **The script** is one non-incremental query: no `push`, `pop`, `reset`, `reset-assertions`
  or `check-sat-assuming`, and no `assert` after the first `check-sat` or `exit`. The answer is
  about all of the script's assertions at once, which for an incremental script would not be
  the question it asks. (This check runs with or without `--verified-fragment`.)
- **The input** is in the verified fragment: Booleans, uninterpreted sorts and functions,
  linear integer arithmetic, non-parametric datatypes, and quantifiers, after let-elimination
  and `define-fun` inlining. `Real`, bit-vectors, strings, regular expressions, arrays, sets,
  `match`, ground non-linear `*`, a declared sort named `Int` or symbol named like an `Int`
  operator, parametric datatypes and sorts, and recursive definitions (`define-fun-rec`) are
  errors.

Formally (`top.rs`, `src/verified/glue.rs`): if the solver prints `unsat`, then
`¬satisfiable(ctx_sig(ctx), F)`, where `ctx_sig(ctx)` is the signature the script declares and
`F` holds the script's assertions after let-elimination and `define-fun` inlining. The rest of
this document explains that statement and its proof; the last section lists what it rests on.

**Not claimed:** `sat` answers (they are not verified; with quantifiers, `sat` is reported as
`unknown`), termination (`unknown` and a timeout are always allowed), and the absence of
crashes. The eDRAT proof file (`--proof`) is not part of the claim.

## The idea in one paragraph

The SAT solver (Sunstone by default, or CaDiCaL with `--features cadical` and
`--sat-backend cadical`) sees only clauses over integers like `3`, `-7`. It knows nothing
about terms.
Sundance gives every integer a meaning: variable `v` *stands for* a Boolean term,
recorded in `lits[v]`. So any interpretation of the SMT symbols gives every SAT variable
a truth value, and therefore makes every clause true or false. The invariant `db_sound`
says: **if the input has a model, then some model, possibly extended with values for
Skolem constants, makes every clause we've sent to the SAT solver true.** Suppose the SAT
solver proves that *no* truth assignment satisfies the clauses. Then no model of the input can
exist, because that model would produce such an assignment.

## Part 1: The SMT side (`semantics.rs`)

**`Interp` (an interpretation)** is one way of reading the uninterpreted parts of the
input. Integers, Booleans and datatype constructors have a fixed meaning; everything
else is chosen by `Interp`:

- `udom(u)`: the elements of uninterpreted sort `u`.
- `fun(f, args)`: the value of uninterpreted function `f` on the given arguments. It
  also covers selectors applied to the wrong constructor, which SMT-LIB leaves
  unspecified.
- `div0`, `mod0`: the values of `(div x 0)` and `(mod x 0)`, which SMT-LIB also leaves
  unspecified.

**`wf_interp(sig, I)` (well-formed for a signature)** rules out nonsense
interpretations:

- every uninterpreted sort in `sig` has a non-empty domain;
- every function in `sig.funs` returns a value of its declared result sort when given
  well-sorted arguments; for example, `f : U → Bool` really returns a `Bool`;
- a selector on the wrong constructor still returns a value of the field's sort.

This matters because many theory lemmas are only true in well-formed interpretations.
Two examples:

- `p ∨ ¬p` for `p = f(a)` needs `f(a)` to be a Boolean.
- "some tester holds" needs `t` to evaluate to a datatype value.

**`eval(dt, I, env, t)` and `holds(dt, I, t)`.** `eval` is the value of term `t` under
`I`, with bound variables taken from `env`. `holds` evaluates a closed term with an
empty `env` and asks "is it true?". Quantifiers range over well-sorted values:
`∀x:U. φ` means φ holds for every element of `udom(U)`.

**`wf_sig(sig)` (well-formed signature)** is trusted to hold for the input, since
yaspar-ir's typechecker establishes it. Uninterpreted and datatype symbols are
disjoint, the datatype symbol table matches the declarations, field sorts are
declared, and datatypes are *well-founded*: some ranking of the datatypes gives every
datatype a constructor whose datatype fields all have strictly lower rank. This is
yaspar's `check_dt_emptiness`. Together with non-empty uninterpreted domains, it
makes every declared sort inhabited (`typing.rs::lemma_sort_inhabited`). Skolemization
relies on this when the quantifier is false and the Skolem constant still needs some
value.

**Well-sortedness (`typing.rs`).** `sort_of(sig, senv, t)` computes the sort of `t`,
or `None` if `t` is ill-sorted. `lemma_eval_has_sort` says a well-sorted term
evaluates to a value of its sort. `lemma_eval_agree` ("symbol irrelevance") says the
value of a term that is well-sorted under `sig` depends only on how `sig`'s symbols
are interpreted, so it is unaffected by fresh Skolem symbols.

**`models(sig, I, F)`** means every input assertion in `F` holds under `I`.

**`satisfiable(sig0, F)`** means there is a well-formed interpretation that models `F`.
This is the standard SMT-LIB notion, and the top-level theorem is its negation.

## Part 2: The SAT side (`clauses.rs`)

**`Lit`, `Clause`, `Assignment`:**

- A literal is a DIMACS integer: `5` means variable 5 is true, and `-5` means variable 5
  is false.
- A clause is a sequence of literals, read as a disjunction.
- An `Assignment` is a function from variables to `bool`; it is what the SAT solver
  searches over.

**`lit_true`, `clause_sat`, `cnf_sat`:**

- `lit_true`: a literal is true under an assignment. The literal `0` is never true.
- `clause_sat`: at least one literal in the clause is true.
- `cnf_sat`: every clause in the database is satisfied.

**`prop_unsat(db)`** means: for every assignment α, `cnf_sat(α, db)` fails. This is
exactly what the SAT solver claims when it answers UNSAT.

On **Sunstone**, the default, this is proved: Sunstone's verified specification says that in
its `Unsat` state no assignment satisfies the clauses it holds, with no assumptions, and the
verified driver (`src/verified/sunstone_driver.rs`) shows that those clauses are exactly the
input clauses and the external clauses Sundance delivered. The trust is in Sunstone's own
Verus proof and its own trusted items.

On **CaDiCaL**, it is the one fact we take from CaDiCaL on trust (T-C1, `src/verified/cadical_spec.rs`). CaDiCaL states it about the clauses
it *received*. External clauses arrive one literal at a time through a callback, in reverse
order. The verified `ClauseQueue` (`src/verified/clause_queue.rs`) shows that each received
clause is implied by a clause Sundance queued, so by weakening (`lemma_prop_unsat_weaken`) the
verdict carries over to the queued clauses, and from them to `db`.

## Part 3: The bridge between the two sides

**`LitMap` (`lits`)** maps each SAT variable to the Boolean term it stands for. It
only ever grows. It is kept in `CNFCache` (`src/verified/cnf_cache.rs`) and is tied to the
cache's maps *semantically*. Every entry "term `t` has literal `l`" satisfies
`lit_denotes`: in every well-formed interpretation, `l` is true exactly when `t` holds. An
exact mirror is impossible, because Sundance re-points literals to equivalent terms (for
example, it reuses `(= b a)` for `(= a b)`). Every SAT variable in
Sundance stands for an actual term, including Tseitin variables (which stand for the
subformula itself), `make_eq` atoms and Nelson–Oppen atoms.

**E-graph ids** are tied to terms by the verified term table
(`src/verified/term_table.rs`): every stored entry is the term with that uid, and every uid in
the id map has a stored entry, so an e-graph id `e` stands for the term `eterm(e)`. The theories
build their conflict clauses from `make_eq(x, y)` literals, and the verified `make_eq`
(`src/verified/term_lits.rs`) returns a literal that denotes `(= eterm(x) eterm(y))`, including
in its shortcuts for `true` and `false`. This is what will let the e-graph and arithmetic proofs
read such a clause as a clause about terms.

**The e-graph's proof forest** (`src/verified/proof_forest.rs`) is verified to be labelled
correctly: an equality edge between two e-graph ids carries exactly that pair, and a congruence
edge joins two applications of the same operator and arity and carries their argument pairs.
An e-graph conflict clause is built from these pairs with `make_eq`, so its validity depends on
the labels, not on which literals were asserted. The conflicts of `process_assignment` are
built by verified code (`src/verified/conflict.rs`) and their clauses are proved valid
(`euf::conflict_clause`): the explanation implies the equation of the conflicting pair, and the
clause ends with that equation, with the negation of the literal that asserted the pair's
disequality (the e-graph records which literal asserted which disequality), or, for two
distinct constants, with nothing.

**`induced(dt, I, lits)`** is the assignment *produced by* an interpretation:
`α(v) = holds(lits[v])`. This is the key definition. It turns any SMT model into a SAT
assignment, so a clause "means" something about interpretations:
`clause_sat(induced(I, lits), c)` says clause `c`, read as a formula over terms, is true
in `I`.

**`valid_clause(sig, lits, c)`** means `c` is true under every well-formed `I`. Theory
lemmas, quantifier instances (`¬∀x.φ ∨ φ[t/x]`) and Tseitin definitions are all of this
kind.

**`entailed_clause(sig, F, lits, c)`** means `c` is true under every well-formed `I` that
models `F`. The unit clause asserting an input formula is of this kind; it isn't valid on
its own.

## Part 4: The invariant, conjunct by conjunct

```
db_sound(sig0, F, sig, lits, db) :=
  (a) sig_extends(sig0, sig)
  (b) db_mapped(lits, db)
  (c) ∀ I. wf_interp(sig0, I) ∧ models(sig0, I, F) ⇒
        ∃ I2. wf_interp(sig, I2)                     (c1)
            ∧ agrees_on(sig0, I, I2)                 (c2)
            ∧ models(sig, I2, F)                     (c3)
            ∧ cnf_sat(induced(sig.dt, I2, lits), db) (c4)
```

The inputs are:

- `sig0`: the input's signature;
- `F`: the input assertions;
- `sig`: the current signature, which is `sig0` plus the Skolem symbols created so far;
- `lits`: the current literal map;
- `db`: every clause given to the SAT solver so far.

- **(a) `sig_extends`.** The current signature only *adds* uninterpreted symbols
  (Skolems). Datatypes and sorts never change. Because `eval` depends only on the
  datatype part, adding symbols never changes the meaning of an existing term.
- **(b) `db_mapped`.** Every variable in every clause has an entry in `lits`. Without
  this, a clause could mention variable 7 before 7 means anything. When 7 was later
  registered as some term, the clause's meaning would change after the fact and could
  break (c). Because every variable is mapped and `lits` only grows, a clause's meaning
  is fixed once it is added.
- **(c) The core.** Take any genuine model `I` of the input. We need *some* `I2` that
  makes the whole database true:
  - **(c4)** is the payload: every clause holds under the assignment `I2` induces.
  - **(c1)** requires `I2` to be well-formed for the *current* signature, so new Skolem
    constants get well-sorted values. This is what lets us add a valid clause later:
    validity only promises truth in well-formed interpretations, so `I2` must be one.
  - **(c3)** requires `I2` to still model the input. This is what lets us add an
    entailed clause at any point, even after a Skolem extension.
  - **(c2)** requires `I2` to agree with `I` on every original symbol. The meta-theorem
    doesn't need it; (c3) suffices. It's there because it is the natural statement
    ("`I2` is `I` plus Skolem values"), and it will matter for the `sat` direction. We
    can drop it if it ever costs proof effort.

**Why "∃ I2" and not simply "`I` itself satisfies the database"?** Skolemization.
Suppose the input is `∃y. y > x`, so variable 1 stands for that formula. Sundance adds
the clause `¬1 ∨ 2`, with `2 ↦ (> k x)` for a fresh constant `k`. This clause is neither
valid nor entailed: an interpretation is free to set `k = x − 5`. But for any model `I`
of the input, we can build `I2` = `I` with `k` set to the witness for `y`, and `I2`
satisfies the clause. Only Skolem steps need this freedom. Every other clause kind keeps
the same `I2`.

## Part 5: The step lemmas

Each clause producer must preserve `db_sound`:

| Event | Lemma | Why the invariant survives |
|---|---|---|
| Start | `lemma_db_sound_empty` | Take `I2 = I`; the empty database is trivially satisfied. |
| Add a valid clause | `lemma_add_valid` | The same `I2` works: it is well-formed (c1), so the valid clause holds in it. |
| Add an entailed clause | `lemma_add_entailed` | The same `I2` works: it is well-formed and models `F` (c1, c3). |
| Register new variables | `lemma_extend_lits` | Old clauses mention only old variables (b), and their entries are unchanged, so they mean the same thing. |
| Skolemize | `lemma_add_skolem` (`skolem.rs`) | Build `I3` = `I2` with the fresh constants set to a witness of the quantifier, or to arbitrary values of their sorts if the quantifier lacks existential force. `F` and the old clauses' terms are well-sorted under the old signature, so by symbol irrelevance they are unaffected. The new clauses only need to hold when the constants are witnesses (`skolem_chosen`). |

## Part 6: The theorem

```
theorem_cdcl_t_unsat_sound:
    db_sound(sig0, F, sig, lits, db) ∧ prop_unsat(db) ⇒ ¬satisfiable(sig0, F)
```

The proof is by contradiction:

1. Suppose `I` models `F`.
2. By (c), there is an `I2` with `cnf_sat(induced(I2, lits), db)`.
3. So the assignment `induced(I2, lits)` satisfies every clause.
4. But `prop_unsat(db)` says no assignment does. Contradiction.

In Verus this proof is about ten lines. All the real work moves into the step lemmas,
one per clause producer, and that is exactly the per-module decomposition in
`VERIFICATION_PLAN.md`.

`theorem_top_level_unsat` (`top.rs`) restates this in terms of the solver's ghost state:
if `solver_inv(sig0, F, g)` holds (that is, `db_sound` plus `ghost_wf`: the signature
is well-formed, and the input assertions and every literal-map entry are closed,
well-sorted formulas) and `g.db` is propositionally unsatisfiable (`prop_unsat`, what the SAT
solver's UNSAT gives, Part 2), then the answer
`unsat` is correct (`unsat_sound`).

## A small example

Input `F = [(and (= x 1) (not (= (f x) (f 1))))]`. The Tseitin variables are:

- `1 ↦ (and …)`
- `2 ↦ (= x 1)`
- `3 ↦ (= (f x) (f 1))`

The `not` becomes the negative literal `-3`.

| Clause | Kind |
|---|---|
| `[1]` | entailed: it is the input assertion |
| `[-1, 2]`, `[-1, -3]`, `[1, -2, 3]` | valid: they define 1 as `2 ∧ ¬3`, and that is literally what term 1 is |
| `[-2, 3]` (e-graph conflict) | valid: `x = 1 ⇒ f(x) = f(1)` holds under every interpretation, by congruence |

These clauses are propositionally unsat. By the theorem, `F` is unsat, and the proof
never looked at how the e-graph found the conflict. It only used the fact that the
conflict clause is valid.

## How the solver reaches the theorem

The invariant lives in the code as `Glue::inv()` (`src/verified/glue.rs`), which is
`solver_inv` of the solver's ghost state. `Glue::new` establishes it at the start of
`cdcl_decision_procedure`, from the trusted input precondition `input_ok`. Every clause
that reaches the SAT solver passes one of `Glue`'s verified methods, and each method applies
the matching step lemma from Part 5. On Sunstone, the default, the answer `unsat` is printed
only when the verified driver `solve_sunstone` returns `Verdict::Unsat`. During the search
the glue lives in a verified shell whose type invariant keeps `Glue::inv()` and ties the
clauses Sunstone holds to the glue's; after the search, Sunstone's `Unsat` and that tie give
`prop_unsat` of the glue's clauses, and the driver applies `theorem_top_level_unsat`. On
CaDiCaL (the `cadical` configuration), it is printed only when `Glue::unsat_cadical` returns
`true`. Both postconditions are `unsat_sound(sig0, F, Unsat)`.

The step lemmas need a fact about each clause (valid, entailed, or a sound Skolem step).
Every clause producer of the verified configuration proves that fact; no choke point assumes
it (no `admit` and no `assume` remain):

| Clause | Built by (`src/verified/`) | Step lemma | Why it holds |
|---|---|---|---|
| The unit of each input assertion | `glue.rs` (`encode_input`) | `lemma_add_entailed` | it is an assertion of `F` |
| Tseitin definitions (input, instances, side constraints) | `tseitin.rs` | `lemma_add_valid` | each variable stands for its own subformula |
| `ite`, `abs` and Boolean-under-function side constraints | `side.rs` | `lemma_add_valid` | the meaning of `ite` and `abs` |
| Datatype axioms: testers and selectors of a constructor application, the tester split | `dt_axioms.rs` | `lemma_add_valid` | datatype values are constructor trees |
| E-graph conflicts, and the Nelson–Oppen probe conflicts | `conflict.rs`, `euf.rs` | `lemma_add_valid` | the explanation implies the equation it explains (congruence) |
| Arithmetic conflicts (partial-trail and final check) | `lira_state.rs`, `translation.rs` | `lemma_add_valid` | the cited constraints have no common integer solution (a Farkas or branch-and-bound refutation, over a valuation built from the interpretation) |
| Nelson–Oppen trichotomy `x < y ∨ x > y ∨ x = y` | `trichotomy.rs` | `lemma_add_valid` | the integers are totally ordered |
| Lazy datatype lemmas: tester exclusion, `is-C(t) ⇒ t = C(sel₁(t), …)`, deferred splits | `dt_lazy.rs` | `lemma_add_valid` | as for the datatype axioms |
| Occurs-check conflicts | `dt_occurs.rs` | `lemma_add_valid` | no finite tree is its own proper subterm |
| Quantifier instances `¬∀x.φ ∨ φ[t/x]` | `instance.rs` | `lemma_add_valid` | the substitution lemma |
| Skolemizations | `skolem.rs` | `lemma_add_skolem` | the constants can be set to witnesses (Part 4) |

New SAT variables (Tseitin variables, `make_eq` atoms, instance and Skolem atoms) go through
`lemma_extend_lits`. The heuristics around these producers (decisions, e-matching, trigger
inference, the batching of instances, the choice between instantiating and Skolemizing) are
not verified, and need not be: they only choose which proved clauses to add.

## What the claim rests on

Verus checks the proof, but some facts are taken on trust. `VERIFICATION_PLAN.md` §2 lists
them, with the register of trusted assumptions (§2.1, every entry with an ID, `TRUSTED (T-…)`
in the code, reviewed by the user) and the resulting claim (§2.2). In short:

- **yaspar-ir**: parsing, typechecking, let-elimination and `define-fun` inlining are correct,
  and its terms behave as the trust layer says (hash-consing, allocation, substitution, the
  declared signature, `wf_sig`).
- **The SAT solver**: on Sunstone, the default, its own Verus proof at the pinned commit and
  its own trusted items, listed in the register (T-SS1, Part 2). On CaDiCaL, that when it says
  UNSAT, the clauses it received are propositionally unsatisfiable (T-C1).
- **dashu**: its integer and rational operations compute the mathematical ones.
- **Specifications of unverified code**: the collections, the fields and hooks of the
  solver's state, and the simplex search, which reaches the verified simplex basis only
  through its methods and adds no claims to it.
- **Rust, Verus and the SMT solver Verus uses**: `panic!` does not return, and the checker is
  correct.
- **Unverified checks**: the configuration, script and input checks of "The claim"
  (`config.rs`, `theory_check.rs`) are ordinary code, and so are the parts of the solver that
  call verified code; the conditions under which they do (the shim obligations S1–S19 of
  `VERIFICATION_PLAN.md`) are argued by review.

Everything else that leads to `unsat`, from the input's clauses and every theory lemma to
every quantifier instance, every Skolemization and the `unsat` exit itself, is verified.
