# Sundance Verification Plan (Verus)

Status as of 2026-12-04: **phases 0 to 7 are complete**; phase 8 (optional extensions) is
open. **Since 2026-12-19 the default SAT backend is Sunstone**, a SAT solver verified with
Verus, and CaDiCaL is behind the `cadical` feature (`SUNSTONE_PLAN.md`). The default build no
longer trusts the SAT solver beyond Sunstone's own verification (T-SS1, approved by the user
2026-12-19); the `cadical`
configuration still trusts CaDiCaL (T-C1). Sections written before that date describe CaDiCaL
as the backend; §1, §2 and §2.2 are current. Companion to `ARCHITECTURE.md`; `SOUNDNESS_CLAIM.md` explains the soundness statement
predicate by predicate. The spec lives in the workspace crate `sundance-spec`
(`verification/spec/`, **359 verified, 0 errors**), and the in-place verified code under
`src/verified/` adds **852 verified, 0 errors** (867 since 2026-12-16, with the Sunstone proof
tracer adapter, which is outside the claim). On 2026-12-19, with the Sunstone driver and
shell, `cargo verus verify` reports 998 verified, 0 errors in the default build and 1001 with
`--features cadical`. The whole workspace is checked with
`cargo verus verify --no-default-features -- --triggers-mode silent`, and again with
`--features cadical`, in the CI job `verify`; `verification/verify.sh` remains as a fast
spec-only check.

**The claim.** Sundance built with `--no-default-features` and run with `--verified-fragment`
(§1, §2.2) answers `unsat` only if the script's assertions are unsatisfiable. The answer
`unsat` is produced only by the verified Sunstone driver `solve_sunstone` (in the `cadical`
configuration, by the verified exit `Glue::unsat_cadical`), whose postcondition is the
top-level theorem (`¬satisfiable(ctx_sig(ctx), F)`, P1.8). Every clause the SAT solver
receives goes through a verified choke point that proves it valid, entailed, or a sound Skolem
step:
**no admit and no `assume` remain** (A1 to A5 are discharged, the last, A3, by P7.4). The claim
rests on the trusted computing base of §2 (the register §2.1, approved by the user), the shim
obligations S1 to S19 at the unverified call sites (P1.8, checked by review), and the
unverified run-time checks that keep the run in the verified configuration and the input in
the verified fragment (§2.2). `sat` is not claimed (P8.1); `unknown`, timeouts and panics are
allowed.

**By phase.**
- **P0, the spec** (§3): the semantics, the invariant `db_sound`, its step lemmas, and the
  theorems `theorem_cdcl_t_unsat_sound` and `theorem_top_level_unsat`.
- **P1, infrastructure**: the build integration, the trust layers for yaspar, CaDiCaL and the
  collections, the verified CNF cache and clause queue, and the `Glue` choke points, with
  `unsat` produced only by `Glue::unsat`.
- **P2, front end**: the input's NNF, Tseitin clauses and side constraints are built by
  verified code (A1 discharged, A2 narrowed to the datatype axioms), as are the term table and
  `make_eq`.
- **P3, quantifiers**: instances and Skolemizations are built by verified code (A4 and A5
  discharged), and the choice between them carries no soundness obligation.
- **P4, e-graph**: the proof forest is labelled correctly, explanations imply the explained
  equation, and the e-graph conflicts (of `process_assignment` and of the Nelson–Oppen probe)
  are built by verified code and proved valid.
- **P5, arithmetic**: the dashu trust layer and the `QDelta` numbers, the translator, the
  normalization and integer tightening of constraints, the tableau, the Farkas conflicts,
  branch-and-bound, the reasons carried by bounds, the partial-trail check and the
  Nelson–Oppen trichotomy clause.
- **P6, datatypes**: the eager axioms (A2 discharged), the lazy lemmas and the occurs-check
  conflict.
- **P7, close-out**: P7.1 to P7.4 discharge A3 (a verified valuation of the arithmetic
  backend's variables, the link from each literal to its relation, the permanent relations of
  the quotient rows, and the verified backend state, whose conflicts reach CaDiCaL as clauses
  proved valid, `ArithTranslator::lemma_conflict_valid`); P7.5 reviews every trusted item and
  shim obligation; P7.6 enforces the verified configuration; P7.7 documents the final TCB
  (§2, §2.2), `SOUNDNESS_CLAIM.md` and `ARCHITECTURE.md`.

**Wrong answers found by the verification work**, each also with `--verified-fragment`, and
all fixed in the verified configuration: an indexed identifier's e-graph key collided with a
quoted symbol (P4.2, a wrong `unsat`); a declared `<`, `+` or sort `Int` in a logic without
`Ints` was read as integer arithmetic, `define-fun` bodies escaped the theory check, and
e-matching produced ill-sorted instances (P7.5, three wrong `unsat`s); scripts with
`push`/`pop`, `reset-assertions`, `check-sat-assuming` or an `assert` after `check-sat` were
solved as one query (P7.6, three wrong `unsat`s and a wrong `sat`); and recursive definitions
were solved as uninterpreted functions (P7.7, a wrong `sat`; now rejected in every
configuration). Known and not fixed, outside the verified configuration: `--arithmetic none`
answers `sat` on unsatisfiable arithmetic (P7.6; a wrong `sat`, P8.1).

## 1. Goal

Prove, with Verus and **in place** in the Sundance code base, that Sundance never
gives a wrong answer:

```rust
fn solve(script) -> (r: SolveResult)
    requires wf_sig(sig0), /* F is the view of the typechecked assertions */
    ensures  r is Unsat ==> !satisfiable(sig0, F),      // phase 1 (main goal)
             r is Sat   ==> satisfiable(sig0, F);       // phase 2
```

Out of scope: completeness and termination. `unknown` is always allowed, and so is a
timeout. Panics are allowed for now and are tracked as a separate goal (§8).

### Constraints set by the user

- **Verify the real code in place.** No separate model, and no runtime checkers
  (they would add solver overhead).
- **Trusted for now:** yaspar-ir (parsing, typechecking, the term arena,
  let-elimination, `define-fun` inlining) and CaDiCaL. Since 2026-12-19, CaDiCaL only in the
  `cadical` configuration: the default SAT backend is Sunstone, whose own Verus proof (T-SS1)
  replaces that trust.
- **Zero run-time overhead.** All ghost state and proofs are erased by Verus. Any
  exec-code restructuring that verification forces (for example, iterator chains →
  loops, or removing `RefCell`) must be benchmarked against the Verus suite before it
  is merged.
- **Only the default configuration is in scope** (decided by the user, 2026-11-23). The
  target is the solver run with no flags other than `--verified-fragment`, as built with
  `--no-default-features` (so the arithmetic backend is the default `internalincremental` and
  the SAT backend CaDiCaL; since 2026-12-19, Sunstone. The build with `--features cadical`, run
  with `--sat-backend cadical`, is a second verified configuration, §2.2). `--verified-fragment` counts as part of the default for
  verification: it adds the runtime rejection of `par` datatypes and `declare-sort` with
  arity > 0 that T-F1 relies on.
  Other configurations are not verified for now, and code reachable only through a
  non-default flag needs no clause obligation: it may stay unverified, behind a `requires
  false` hook or an explicit precondition (as for `--ddsmt`). In particular the
  `--lazy-dt=false` branch (the eager constructor-selector axioms) is out of scope; it cannot
  even be selected today (S11).
  Since P7.6 the solver enforces this: under `--verified-fragment`,
  `Args::reject_outside_verified_configuration` (`config.rs`) rejects every option that steers
  the search unless it has its default value, so the claim no longer relies on the user not
  passing other flags. Options that only write output (`--debug`, `--stats`, `--proof`,
  `--partial-proof`, `--trail-out`) and the resource limit `--timeout` stay free. §2.2 states
  the resulting claim.
- **No plan numbering in the code.** Code, comments and specs must not refer to this plan's
  phase or task numbers (`P2.3`, "phase 1", …) or section numbers (`§2.1`). Describe the
  property or component instead. The stable register IDs (`T-…` in §2.1, `ADMIT (A…)`, the
  shim obligations `S…`) and plain references to `VERIFICATION_PLAN.md` are fine.

## 2. Trusted computing base

The final TCB of the claim (§2.2), as of 2026-12-04, updated on 2026-12-19 for the Sunstone
default. Everything else the `unsat` answer depends
on is verified in place (`src/verified/`) against the spec (`verification/spec/`); the other
unverified code (search heuristics, e-matching, statistics, proof output) only chooses which
proved clauses to add, or writes output (§5, item 6). What Verus takes on
faith is 6 axioms (`axiom_uid_injective`, `axiom_repr_injective`, `axiom_depth`,
`axiom_fx_builds_valid_hashers`, `axiom_id_map_injective`, `axiom_rbig_reduced`), 1
`assume_specification` (`RBig::clone`), and 127 `external_body` functions with a postcondition
(four of them, T-C1's, exist only in the `cadical` build), each tagged `TRUSTED (T-…)` with its register entry (§2.1); the other `external_body` items are
opaque types or functions that claim nothing. From 2026-12-16 to 2026-12-18, six more `external_body`
methods (the Sunstone adapter, T-C2) carried postconditions, outside the claim's TCB; they were removed with the adapter. There is no `admit` and no `assume`. The rest of
the TCB is unverified code whose correctness the claim relies on: the run-time checks of the
input and of the configuration, and the call sites of the verified functions (S1–S19).
Sunstone's own trusted items are listed under T-SS1.

| Component | What we assume | Where it appears |
|---|---|---|
| yaspar-ir | Parsing and typechecking are correct, and so are let-elimination and `define-fun` inlining (T-F2). The structural trust layer (T-Y1–T-Y10): what term handles contain, what allocators and substitution return, hash-consing, and signature and freshness facts. The semantic view itself is untrusted spec code. | `src/verified/yaspar_spec.rs` (P1.3) |
| Input checks (unverified) | The script is one non-incremental query (T-F2), the `Int` names are not redeclared (T-Y7), and every assertion reaching the solver lies in the verified fragment (T-F1). Established at run time by `theory_check.rs`: `reject_reserved_names`, `reject_incremental_commands`, `reject_recursive_definitions`, `reject_unsupported_theories` (on the typechecked and again on the expanded assertions, after `main` let-eliminates the inlined `define-fun` bodies), and, under `--verified-fragment`, `reject_outside_verified_fragment`. Verifying them is P8.4. | `input_ok` (`src/verified/view.rs`), `theory_check.rs`, `main.rs` |
| Configuration check (unverified) | The run is the verified configuration (§1, §2.2): under `--verified-fragment`, `Args::reject_outside_verified_configuration` rejects every search option that does not have its default value, before the input is read (P7.6). The values that S11, S12 and S16 and the exclusion of MiniSat (P1.8) need are checked by it. It accepts CaDiCaL and Sunstone as SAT backends. | `config.rs`, `main.rs` |
| Unverified call sites | The preconditions of verified functions at their unverified call sites hold: the shim obligations S1–S19 (listed under P1.8), each discharged by an argument over the code and checked by review (P7.5). S4 is needed only in the `cadical` configuration, and S19 only with Sunstone. | `main.rs`, `cdcl.rs`, `cadical_propagator.rs`, `solver_state.rs`, `quantifiers/`, `arithmetic/` |
| Sunstone (default configuration) | Sunstone and `ipasir-spec` at the pinned commit verify with Verus, and Sunstone's own trusted items hold. The driver proves the rest: Sunstone's `Unsat` means that no assignment satisfies the clauses it holds, which are the input clauses and the external clauses Sundance delivered. | `sunstone`, `ipasir-spec` (T-SS1); `src/verified/sunstone_driver.rs` |
| CaDiCaL (`cadical` configuration only) | If `solve()` returns UNSAT, the set of clauses it received (original + external) is propositionally unsatisfiable. | `src/verified/cadical_spec.rs` (T-C1, P1.4) |
| Solver state | `SolverState` is opaque; its hooks read and grow it as stated: field accesses (T-S1), growth only (T-S2), and the datatype declarations (T-S3). | `src/verified/solver_state_spec.rs` (P2.3, P6.1) |
| Simplex solver layers | `LIRASolver` / `LRASolver` reach the verified basis only through its methods, and their search keeps the basis's invariant, definitions and claims (T-A1, T-A2). | `src/verified/lira_solver_spec.rs` (P7.4) |
| dashu | Big-integer and rational operations agree with `int` / rationals (T-D1–T-D3). `num` is not on the verified path. | `src/verified/dashu_spec.rs` (P5.1) |
| Collections | `DeterministicHashMap`/`Set` (BTree) and FxHash `HashMap`/`HashSet` use vstd's specs. FxHash needs one extra axiom (T-L1). `bimap` has hand-written specs (T-L2). | `src/verified/collections_spec.rs` (P1.5) |
| Rust | `panic!` does not return, and nothing catches a panic (T-P1). | the `ensures false` helpers (T-P1) |
| Verus + Z3, rustc, Rust std / vstd specs | Standard (T-V). | — |

### 2.1 Register of trusted assumptions

Every assumption the proof takes on faith gets an ID here. Code comments use the same
ID (`TRUSTED (T-…)`). Adding or changing an entry needs user review (P0.5b). Status:
**in code** means it is stated in `src/verified/` or `verification/spec/`. As of 2026-12-04 the
user has reviewed and approved every entry marked **in code**. The approvals came in stages:
the original entries, T-S1, T-S2 and the P2.2 wrapper additions to T-Y1/T-Y3/T-Y4 on
2026-11-12; the P4.1 T-P1 uses on 2026-11-16; the P5.3 wrappers (`ibig_abs`, `ibig_gcd`,
`ibig_div`, `rbig_mul_assign`, `rbig_div_assign`) on 2026-11-18; and on 2026-11-30, after the
P7.5 trust review checked each against the code, everything that was still pending (the
P2.4–P7.4 extensions and wrappers of T-Y1, T-Y3, T-Y4, T-Y7, T-Y8, T-Y10, T-D1–T-D3, T-L1,
T-S1–T-S3 and T-P1, and T-A1, T-A2), together with the P7.5 corrections of T-F1, T-Y3 and
T-Y7 (T-F1 and T-Y7 with the fixes in `main.rs` and `theory_check.rs`) and the shim
obligations S17 and S18. P7.6 added the script clause of T-F2, approved by the user on 2026-12-04.
P7.7 added one more check to T-F1's justification (recursive definitions), approved by the user
on 2026-12-04. T-C2, which was outside the claim's TCB, was approved by the user on 2026-12-16 and removed on 2026-12-18. The signature anchor of T-Y4 was approved by the user on 2026-12-18. On 2026-12-19 the user approved T-SS1, the scope of T-C1 (the `cadical` configuration only), and the updates of S2 (with its correction), S3, S4 and S19.
**planned** means it is part of the agreed P1.3 design but not written yet.

| ID | Assumption | Why we believe it | Status |
|---|---|---|---|
| T-F1 | **Fragment.** Every assertion reaching the solver (after let-elimination and inlining) lies in the verified fragment. Formally this is `in_fragment` (no `let`, no `match`, only Boolean and numeral constants, non-parametric binder sorts) plus well-sortedness under `ctx_sig`, which excludes `Real`, the other theories, and undeclared symbols. It is part of `input_ok` (`src/verified/view.rs`), the `requires` of the verified entry point. The proof assumes it; the check that establishes it is not verified. | Runtime rejection in `theory_check.rs`: `reject_unsupported_theories` covers the unsupported sorts, `Real` and `match`; it runs on the typechecked assertions and again on the expanded ones (after `define-fun` inlining), which are what `Glue::new` receives (P7.5: before, it saw only the first, so the body of a `define-fun` was never checked, and `(define-fun r () Bool (= #b0001 #x1))` gave a wrong `unsat`); under `--verified-fragment`, `reject_outside_verified_fragment` covers `par` datatypes and `declare-sort` with arity > 0. (P7.7, approved by the user 2026-12-04:) `reject_recursive_definitions`, in every configuration, rejects `define-fun-rec` / `define-funs-rec`: `gsubst_all` does not inline them, so their functions reached `Glue::new` as symbols outside `ctx_sig`, which has the declared functions only (T-Y6; the solver treated them as uninterpreted, which only weakens `F`, so no wrong `unsat`, but a wrong `sat`). yaspar's `let_elim` removes all `let`s; `main` runs it again after inlining, for the `let`s of `define-fun` bodies. The typechecker gives decimals the `Real` sort. Verifying the check is P8.4. | in code (`input_ok`; exec check; the P7.7 recursive-definition check approved by the user 2026-12-04) |
| T-F2 | **Preprocessing.** yaspar's `let_elim` and `gsubst_all` (`define-fun` inlining) preserve satisfiability. `F` is *defined* as the view of their output (`view_all(ctx_sig(ctx), F)` in `input_ok`), so the theorem is about the expanded assertions. **P7.6, the script:** `F` holds every `assert` of the script, so the theorem is about the script's query only if the script is one non-incremental query: no `push`, `pop`, `reset`, `reset-assertions` or `check-sat-assuming`, and no `assert` after the first `check-sat` or `exit`. | yaspar is trusted (§1). The script's shape is checked at run time, in every configuration, by `theory_check::reject_incremental_commands` (unverified, like T-F1's checks). P7.6 found that nothing checked it: `(push 1) (assert (not p)) (assert p) (pop 1) (check-sat)`, a `check-sat` before the contradictory assertions, and a `reset-assertions` after them were `unsat`, and `(assert p) (check-sat-assuming ((not p)))` was `sat` (Z3 and cvc5: `sat`, `sat`, `sat`, `unsat`). No file of the regression or Verus suites has this shape. | in code (by definition of `F`; the P7.6 script clause approved by the user 2026-12-04) |
| T-Y1 | Contents of opaque handles: `repr_of(t)` (a `Term`'s `ATerm`), `sort_repr_of(s)` (a `Sort`'s raw sort), `str_chars(s)` (a `Str`'s characters), and `const_view(c)` (`Numeral(n)` ↦ `Numeral(ubig_val(n))`, `Bool(b)` ↦ `Bool(b)`, else `Other`). **P5.2 wrappers:** `const_numeral` (`Constant::Numeral(n)` is `Some(&n)`, anything else `None`) and `qid_arith_op` (the `ArithOp` an identifier names: an unindexed `+`, `-`, `*`, `div`, `mod`, `abs`, `<=`, `<`, `>=`, `>`, exactly `qid_arith`). | Handles are immutable; `const_view` reads the `Constant` enum directly. `qid_arith_op` checks `indices.is_empty()` and matches `symbol.as_str()` against the ten names, the same reading `str_chars` gives `qid_arith`. | in code (P5.2 wrappers approved by the user 2026-11-30) |
| T-Y2 | `term_repr` / `sort_repr` (`repr()`) return `repr_of` / `sort_repr_of`. | One-line wrappers. | in code |
| T-Y3 | Allocators `mk_and`, `mk_or`, `mk_not`, `mk_eq`, `mk_ite`, `mk_app`, `mk_global`, `mk_skolem_const` (a `Global` of an unindexed name, P3.3) and `mk_bool` return a handle whose `repr_of` is the allocated `ATerm`. They change neither `ctx_sig` nor `interned` (`ctx_frame`). **P5.9:** `mk_int_sort` is the unindexed sort `Int` (`is_int_sort_repr`, like `mk_bool_sort`'s `is_bool_sort_repr`), and the identifiers `mk_qid_lt` / `mk_qid_gt` are the unindexed `<` / `>` (like `mk_qid_ge`, T-Y9: yaspar interns the `Ints` theory's names when the logic is set, `extend_theory_ints`; P7.5 corrected the earlier "when the `Context` is created": these allocators run only for `Int` terms, so in a logic with `Ints`, as `reject_reserved_names` keeps a logic without it from declaring `Int`). **P6.1:** `mk_is_symbol` is the string `is` (the head of a tester `(_ is C)`); it keeps `ctx_sig` and only grows `interned` (interning `is` may add it). | yaspar's `gen_ctors!` constructors are `allocate_term(ATerm::…)`; hash-consing returns a handle with equal contents; allocating terms interns no new strings. `int_sort` is `simple_sort("Int")`; the identifiers are `QualifiedIdentifier::simple(allocate_symbol(…))`. `mk_is_symbol` is `allocate_symbol("is")` (`strip_symbol_quote` leaves `is` alone). | in code (P5.9 and P6.1 additions approved by the user 2026-11-30) |
| T-Y4 | Hash-consing is sound: `uid_of` and `repr_of` are each injective on handles (`axiom_uid_injective`, `axiom_repr_injective`), and `term_uid` returns `uid_of`. `term_clone` returns the same handle (P1.6); `str_clone` likewise for an interned string (P3.3). **P6.1:** `str_eq` (`a == b` on two `Str` handles) returning `true` means the same handle. This assumes Sundance's single `Context`/arena. The only other `Context::new()` calls (`lia/frontend.rs:375`, `:477`) only read sorts. **Signature anchor:** `input_sig()` is an uninterpreted spec constant (`yaspar_spec.rs`) that stands for the signature of the run's one `Context`. `CNFCache::new_for(ctx)` and `Glue::new(ctx, …)` require `ctx_sig(ctx) == input_sig()`. The obligation on their callers (`SolverState::new` and `main`) is that every `Context` reaching these two constructors in one run has the same `ctx_sig`. If so, `input_sig()` can be read as that value, and nothing Verus derives from the requirement is false. `Glue::new` still ensures `sig0() == ctx_sig(ctx)`, so the theorem is still about the run's `Context`. | The `hashconsing` crate gives each distinct value one handle and one uid per consign. For the signature anchor: `main` typechecks into one `Context` and moves it into `SolverState::new`, which calls `new_for(&context)`. `main` then passes `&solver_state.context` to `Glue::new`. In between, the `Context` only allocates terms and interns strings (`let_elim`, `gsubst_all`; T-Y3, T-Y6), so its `ctx_sig` does not change. No other `Context` reaches either constructor in the solver binary. The two other `Context::new()` calls (`lia/frontend.rs:375`, `:477`) only read sorts. Unit tests that build their own `Context` (`proof_tracer.rs`, `nelsonoppen.rs`) are outside the claim. | in code (the signature anchor approved by the user 2026-12-18) |
| T-Y5 | `depth`: a measure that decreases from a term to each of its `children` (`axiom_depth`). It is used to define `view` recursively. | Terms form finite DAGs. | in code |
| T-Y6 | Sig view: `ctx_sig(ctx)` is the signature the `Context` declares: declared sorts → `Uninterp`; datatypes → `Datatype`, with constructors, selectors and testers `(_ is C)`; declared functions and constants → `funs`. It contains no theory symbols and no Skolems. `wf_sig(ctx_sig(ctx))` holds after typechecking, including well-founded datatypes; this is part of `input_ok`. | yaspar's typechecker and `check_dt_emptiness` (P0.4). | in code (`input_ok`) |
| T-Y7 | Typechecked terms are well-sorted. The views of the assertions are `wf_formula`s (`inputs_wf`, part of `input_ok`), and `term_sort` (`get_sort`) returns the sort of the view, for closed, well-sorted terms in the fragment. Builtin names (`+`, `<=`, …) cannot be redefined, so `view` recognises them by name. **P3.3 extension:** the claim is made against any signature that extends the declared one and leaves its datatype part alone (in practice: plus the Skolem constants, which the `Context` does not declare). | yaspar's typechecker; SMT-LIB forbids redefining theory symbols. yaspar enforces that only for the theories of the logic: without `Ints` (`QF_UF`, `QF_BV`, `QF_UFLRA`, …) it accepts a declared `<`, `+`, `abs` or sort `Int`, which `view` and the solver read as integer arithmetic (P7.5 found a wrong `unsat` this way: `(declare-fun < (U U) Bool)` with `(< a b)` and `(< b a)`). `theory_check::reject_reserved_names` now rejects a declared sort named `Int` and a declared function, constant, constructor or selector named like one of the ten `Int` operators, in every configuration. `get_sort` is a structural computation: a `Global` or `App` node carries its sort annotation and a declared symbol is looked up in the `Context`, so neither reading depends on the extra symbols, and `sort_view` reads only the datatype part of the signature. | in code (P3.3 extension approved by the user 2026-11-30) |
| T-Y8 | `LocalId`s are unique per binder: distinct binders have distinct ids, and fresh ids (from `new_local`) are unused. The **string → symbol encoding is no longer trusted**: `Sym` is now structural (`Sym::Id(chars, indices)`, `Sym::Local(id)`), so distinct identifiers are distinct symbols by construction. P3.2 needs it as `no_capture(body)` (`subst.rs`: no variable of a quantifier's body is both free and bound), a precondition of the substitution lemma (P3.1); P3.3 also needs `binders_distinct` (no two binders of one quantifier are the same variable), because a Skolemization substitutes one constant per binder. T-Y10 is accurate only for such terms: the spec `subst` renames *every* occurrence of a variable in `dom(rho)`, free or bound, while yaspar renames only inside the binder's scope. | `new_local` increments a counter. | in code (as the call-site obligations `inst_pre` and `skolem_pre`, listed as S17 and S18 since P7.5; approved by the user 2026-11-30) |
| T-Y9 | `interned(ctx)` is the arena's string table and only grows. `fresh_var` returns a string not in it and adds it. Every declared name is interned (`names_interned`, part of `input_ok`). | `fresh_var` loops until `!self.string.contains(candidate)`, then interns it; declared names are interned when parsed. | in code |
| T-Y10 | `Substitution::empty` maps nothing and `Substitution::push` adds one binding keyed on the bound variable's `LocalId` (`subst_empty`, `subst_push`, P3.3; `Substitution` is a `HashMap<LocalId, Term>` and `Local::from(VarBinding)` keeps the id). `term_subst` (`Term::subst`), when every substituted term is closed, computes `sundance_spec::subst::subst(view(t), subst_view(σ), ρ)` for some ρ satisfying `rename_ok`: every bound variable is renamed, injectively, to a fresh one. **P3.2 extension:** if `t` and every substituted term are `in_fragment`, so is the result. | yaspar's `SubstituterInner` allocates a fresh `LocalId` per binder (`setup_quantifier_scope`) and memoizes per term. It replaces locals by the substituted terms and rebuilds every other node with the same constructor; binders keep their sorts, and no `let`, `match` or new constant is introduced. | in code (P3.2 extension and the P3.3 wrappers approved by the user 2026-11-30) |
| T-D1 | `ubig_val(n)` is the value of a dashu `UBig`. Since P5.1 it lives in `src/verified/dashu_spec.rs` (with T-D2/T-D3), and `rbig_denominator` returns a `UBig` whose value is the denominator. | dashu is trusted (§1). | in code (the move and `rbig_denominator` approved by the user 2026-11-30) |
| T-D2 | **dashu `IBig`.** `ibig_val(n)` is the value of an `IBig`. The wrappers `ibig_zero`, `ibig_one`, `ibig_from_i64`, `ibig_clone`, `ibig_add`, `ibig_sub`, `ibig_mul`, `ibig_neg` compute the integer operation, and `ibig_eq` / `ibig_cmp` compare values (`int_ordering`). **P5.2:** `ibig_from_ubig` (`IBig::from(n.clone())`) has value `ubig_val(n)` (T-D1 and T-D2). **P5.3:** `ibig_abs` is the absolute value; `ibig_gcd` (`IBig::from(a.gcd(b))`) is non-negative and, unless both arguments are zero, a positive common divisor of both (only that much is promised, not that it is the greatest); `ibig_div` (`&a / &b`, requires `b ≠ 0`) is Verus's `/` when `a ≥ 0` and `b > 0` (nothing is promised otherwise: dashu rounds towards zero). | dashu is trusted (§1); each wrapper is the one-line dashu call. dashu's `IBig` gcd is the gcd of the magnitudes, as a `UBig`. | in code (P5.3 wrappers approved by the user 2026-11-18; P5.1 and P5.2 approved 2026-11-30) |
| T-D3 | **dashu `RBig` (`Rational`).** `rbig_view(r)` is the pair (numerator, denominator) that `r` stores, as a spec rational (`sundance_spec::rat::Rat`), and it is in lowest terms with a positive denominator (`axiom_rbig_reduced`: `rat_reduced`). The wrappers `rbig_zero`, `rbig_one`, `rbig_from_ibig`, `rbig_from_i32`, `rbig_add` (and `_owned`), `rbig_sub` (and `_owned`), `rbig_mul` (and `_owned`), `rbig_neg`, `rbig_div` (requires a non-zero divisor), and the in-place `rbig_add_assign` / `rbig_sub_assign` (and `_owned`), and (P5.3) `rbig_mul_assign` and `rbig_div_assign` (requires a non-zero divisor) return a value equal (`req`) to the spec operation; `rbig_clone` copies the representation; `rbig_eq` / `rbig_cmp` / `rbig_is_zero` compare values; `rbig_is_int` is `denominator == 1`; `rbig_floor` / `rbig_ceil` are `rfloor` / `rceil`; `rbig_numerator` / `rbig_denominator` return the two components. **P5.4:** an `assume_specification` for `<RBig as Clone>::clone` (`dashu_spec.rs`) with the same claim as `rbig_clone` (the representation is copied); it is the clone that `Vec::clone` and `HashMap::clone` call on their elements, which the tableau snapshot uses. | dashu-ratio's `Repr` invariant (every constructor and operation reduces; `is_int` is `denominator.is_one()`); each wrapper is the one-line dashu call. Results are stated up to `req`, so the specs do not depend on which representation dashu returns. A smoke test confirmed `axiom_rbig_reduced` does not prove `false`. | in code (P5.3 wrappers approved by the user 2026-11-18; P5.1 and the P5.4 `clone` specification approved 2026-11-30) |
| T-C1 | **CaDiCaL (the `cadical` configuration only; scope approved by the user 2026-12-19).** The default build does not contain it: `cadical_spec.rs` is compiled only with `--features cadical`. A new solver (`cadical_spec::new`) has `added(s) = []` (P1.8; approved by the user 2026-11-12). `add_clause` (`clause6`) appends to the ghost `added(s)` and needs literals ≠ 0 and ≠ `INT_MIN`; `solve()` leaves `added` unchanged. `unsat_certificate(s, q)` (`status() == UNSATISFIABLE`) ⇒ `prop_unsat(added(s) + q.delivered())`. Here `q` must be the `ClauseQueue` of the propagator connected to `s`, and `delivered()` holds the literals its verified `next_lit` returned, split at `0`. No other channel adds clauses: `cb_propagate` always returns 0, so CaDiCaL never asks for reason clauses, and the proof tracer and terminator only observe or stop. | CaDiCaL is trusted. Sundance connects one propagator per CaDiCaL instance. The call-site discipline is checked by review (P1.8, S3/S4): `cdcl.rs` creates the one solver with `cadical_spec::new`, and only `Glue` calls `add_clause` and `unsat_certificate`, passing its own queue. | in code |
| T-C2 | **Removed on 2026-12-18.** It was the Sunstone adapter (`src/sunstone_adapter.rs`): six `external_body` methods of `impl sunstone::ExternalPropagator for SunstoneAdapter<P>` that took the trait's postconditions on faith. | The verified propagator shell (`src/verified/sunstone_shell.rs`) replaces the adapter: Verus proves the trait's postconditions for each method, from the shell's type invariant. The callback code behind it is reached through `external_body` hooks that claim nothing. | removed (approved by the user 2026-12-16; removed 2026-12-18) |
| T-SS1 | **Sunstone (the default configuration).** Sunstone and `ipasir-spec`, at the commit pinned in `Cargo.toml` (`4131da4`), verify with Verus, so the specs they export hold of the code Sundance runs. `solve_sunstone` relies on those of `Solver::new`, `add_clause`, `connect_external_propagator`, `add_observed_var`, `solve` and `disconnect_external_propagator`: in particular, after `solve` returns `Unsat` with no assumptions, no assignment satisfies `clauses()` (`is_failed` names only assumptions), and `clauses()` is the clauses added before `solve` followed by those the connected propagator returned (`returned_since`). Sunstone's own trusted items hold. These make a claim: (a) the target is 64-bit (`global size_of usize == 8`, `specs/standard_library.rs`); (b) `panic!` does not return, for the `ensures false` helpers `die` (`standard_library.rs`), `not_a_literal` and `not_a_variable` (`incremental.rs`) and `panic_bad_decision` (`internal/search.rs`), as T-P1; (c) the `std` contracts of `standard_library.rs`: `i32::unsigned_abs` is the absolute value, `<[T]>::fill` overwrites every element, `Option::as_deref_mut` keeps `None`/`Some`, `mem::take` returns the old value and leaves the default, and `VecDeque::is_empty`; (d) `sort_worst_first` (`internal/reduce.rs`, `sort_by`) only permutes the slice; (e) `ProofRecorder::take_proof` (`tracer.rs`, `mem::take`) returns the recorded proof. | The pinned commit verifies with no `admit` and no `assume`: Sundance's `cargo verus verify` checks `sunstone` and `ipasir-spec` as dependencies (and the Sunstone checkout itself, `cargo verus verify` there), and the checkout is read-only for Sundance. The audit of 2026-12-19 found the items (a)–(e) and no others that claim anything. The rest of Sunstone's trust surface claims nothing: the `requires false` panic helpers (`contract_broken`, `panic_no_reason`, `panic_unobserved_propagation`, `panic_unexplained_rejection`), which the proof shows unreachable; the `assume_specification`s with no `ensures` of the heuristics and statistics (the `f64` operations of `internal/decide.rs`, the activity bits and `debug_check_lbd` of `internal/clausedb.rs`, `lbd_of`, the `Schedule` and `ConflictBudget` methods, the counters, `Instant::now`, `Stats::new`, `Stats::add_propagate`, the debug checks of `internal/mod.rs`), and the opaque types `Schedule`, `ConflictBudget`, `Stats` and `Instant`; `print_report` (output only); the `Terminator` trait (`external_trait_specification`, no spec), which Sunstone calls as external code: Sundance's `DeadlineTerminator` only reads the clock, and the trait takes only the terminator; and the four `exec_allows_no_decreases_clause` loops, which concern termination only. `ipasir-spec` has no trusted item. `lrat.rs`, Sunstone's unverified LRAT writer, is not on Sundance's path. Sunstone has no `unsafe` block or `unsafe fn` (its `#[allow(unsafe_code)]` attributes mark the `assume_specification`s). | in code (approved by the user 2026-12-19) |
| T-L1 | FxHash: `builds_valid_hashers::<BuildHasherDefault<FxHasher>>()`, so vstd's generic `HashMap`/`HashSet` specs apply to `FastDeterministicHashMap`/`Set`. **P5.4:** `sparse.rs::line_with_capacity` (`with_capacity_and_hasher(n, Default::default())`) returns an empty map. | Every `FxHasher` is built in the same default state, and its digest is a deterministic function of the bytes written. vstd assumes the same for `RandomState`. A capacity hint does not add entries. | in code (P5.4 wrapper approved by the user 2026-11-30) |
| T-L2 | `bimap` (`id_map`). `id_map_view` is an injective `Map<u64, u32>` (`axiom_id_map_injective`). The wrappers `id_map_new`, `id_map_insert` (removes any pair with the same left or right value, then inserts), `id_map_get_by_left` and `id_map_get_by_right` match it. | bimap `hash.rs`: `insert` is `remove_by_left`, then `remove_by_right`, then insert. | in code |
| T-S1 | **`SolverState` fields.** `SolverState` is opaque. `ss_ctx(ss)` / `ss_cache(ss)` are its `context` / `cnf_cache` fields; `ss_parts` borrows both mutably (with `final` prophecies tying them back to `ss`), and `ss_cache_ref` borrows the cache. **P2.4 extension:** `ss_terms(ss)` is its (private) `terms` field, the verified `TermTable`; `ss_terms_ref` borrows it (`SolverState::terms()`); `ss_parts` leaves it unchanged. | One-line field accesses (`src/verified/solver_state_spec.rs`); `ss_parts` borrows only `context` and `cnf_cache`. | in code (P2.3; approved by the user 2026-11-12; P2.4 extension approved 2026-11-30) |
| T-S2 | **Hooks only grow the solver state.** `ss_insert_predecessor` (`SolverState::insert_predecessor`) ensures `ss_grows`: the cache grew (`grows_to`: same `sig`/`vsig`, `lits_extend`, `inv()`), `ctx_sig` is unchanged, and the interned strings only grew. (Until P6.1 also `ss_datatype_axioms`, now removed.) **P6.1:** the datatype bookkeeping hooks `ss_mark_dt_axioms` (`datatype_axioms_applied`), `ss_note_constructor` (`add_to_term_constructors` if the term has no entry), `ss_push_base_case_lits` (`base_case_tester_lits`) and the statistics `ss_stat_dt_constructor` / `ss_stat_dt_accessor` ensure `ss_frame`: the cache and the term table are unchanged, `ctx_sig` is unchanged, and the interned strings only grew. The read-only hooks `ss_is_recursive_sort`, `ss_is_constructor` and `ss_base_case_uids` promise nothing; they only steer which axioms are built. **P6.2:** `ss_note_rec_children` (the recursive children of a term in `term_constructors`, `axioms::note_rec_children`) and the statistic `ss_stat_dt_split` (`stat_dt_splits`) ensure `ss_frame` too. **P2.4 extension:** they also ensure `ss_terms_grow`: if the term table's `inv()` held, the table grew (`TermTable::grows_to`: `inv()`, same `true`/`false` uids, stored terms stay). **P4.2 extension:** `TermTable::grows_to` now also says that the id map only grows (a mapped uid keeps its e-graph id), so an e-graph id keeps the term it stands for (`lemma_eterm_stable`). | This is the S3 argument (P1.8) made explicit (P6.1: the bookkeeping hooks touch only `datatype_axioms_applied`, `term_constructors`, `base_case_tester_lits` and the statistics (P6.2: `note_rec_children` only overwrites the `children` of an existing `term_constructors` entry), and allocate terms and the string `is` in the `Context`; `base_case_tester_lits` reads the cache with `lookup_uid`): the cache's fields are private, and every `&mut` `CNFCache` method except `extend_sig` (not reached) ensures `grows_to`, *provided* its preconditions hold at the unverified call sites inside these hooks (the P1.6 call-site obligations, e.g. `insert` in `datatypes/axioms.rs`); the `Context` only allocates terms and interns strings after typechecking (T-Y3, T-Y6). For the term table (P2.4): its fields are private, every `&mut` method (`set_term`, `set_uninit_if_none`, `map_id`) ensures `grows_to` with no precondition beyond `inv()`, and `SolverState::terms` is private to `solver_state.rs`, which assigns it only in `SolverState::new`. Since P4.2, `map_id` also requires that the uid has no e-graph id yet and that the e-graph id is fresh (S6); its two callers in these hooks (`insert_predecessor`, and `build_pattern_tree`, reached from it through quantifier registration) meet it: each first checks that the uid has no e-graph id, and passes the id that `register_term` / `register_constant` / `register_opaque` just allocated (`Egraph::next_id` only increases, and every mapped e-graph id came from it). | in code (P2.3; approved by the user 2026-11-12; P2.4, P4.2, P6.1 and P6.2 extensions approved 2026-11-30) |
| T-S3 | **Datatype declarations.** `ss_datatype_dec(ss, sort)` (P6.1) returns `datatype_info.datatypes[sort_name(sort)]`, monomorphized to `sort`, or `None`. If it returns `dec`, then `sort_view(ctx_sig, sort)` is a datatype `d`, and `dec_matches(ctx_sig.dt, d, dec)`: `dec` lists `d`'s constructors in `ctx_sig`'s order, constructor `k` is named `Id(ctor_k, [])` with tester `Id("is", [Sym(ctor_k)])` (`tester_sym`) and selectors `Id(sel_kj, [])`, and no constructor or selector is named like an `Int` operator (`arith_op` is `None`). It keeps `ss_frame`. | `DatatypeInfo::from_context` (`process.rs`) copies the `Context`'s `SortDef::Datatype` of each declared sort, keyed by its name, once in `SolverState::new`; `datatype_info` is never written after. T-Y6 describes `ctx_sig` as those declarations, with testers `(_ is C)` (yaspar's `IS`). Monomorphization keeps the constructor and selector names (`ConstructorDec::monomorphize` clones `ctor` and each binding's name). yaspar rejects a datatype named `Int` / `Bool` ("cannot be added to the sort table"), a constructor or selector named `+` etc. ("already defined"), and a constructor named `is` ("cannot be used as a symbol"); datatypes are allowed only in logics that include `Ints` (`ALL`, `UFDTLIA`, the default), so the `Int` operator names are always taken (checked 2026-11-23). A datatype sort's name is an unindexed symbol. | in code (approved by the user 2026-11-30) |
| T-A1 | **The simplex solver's basis.** `LIRASolver` is opaque (P7.4). `lira_basis(s)` is the basis of its LRA solver (`LIRASolver::lra_solver`, `LRASolver::basis`); `lira_basis_ref` / `lira_basis_mut` borrow it (the latter with a `final` prophecy tying it back to `s`); `lira_new(b, config)` builds a solver around `b` (`LRASolver::from_basis`, which indexes the records in their order, then `LIRASolver::new`), whose basis is `b`. | One-line field accesses (`src/verified/lira_solver_spec.rs`); `from_basis` and `LIRASolver::new` only move the basis in. `LRASolver::basis_mut` (`pub(crate)`) is called only by `lira_basis_mut`. A unit test checks that `from_basis` indexes the records as `from_eqs` does. | in code (approved by the user 2026-11-30) |
| T-A2 | **Hooks into the simplex solver** (P7.4). `lra_index` (a record's index) and `lra_level` (the backtracking level) promise nothing: the basis checks that a record stands for what it is used for, and a level only decides when a bound is relaxed. `lra_new_level` (`clear_unsat_state` then `set_bounds_backtrack`) and `lra_clear_unsat` leave the basis unchanged. `lra_ensure_var` (`LRASolver::ensure_var`, i.e. `Basis::add_col`) and `lra_add_relation` (`ensure_var` per term, then `Basis::add_row`) keep the basis's `inv()` and claims (`claims_kept`: permanent relations and literal reasons), and change its definitions as those methods do (none; one pushed `(slack, terms)` on success). `lira_solve` (`LIRASolver::solve`: unit cube test, relaxation, rounding, branch-and-bound) and `lra_partial_solve` (the branch-depth check, `clear_unsat_state`, `LRASolver::solve`) keep `inv()`, the definitions and the claims. | Each hook is the one-line call. What it claims of the basis is the verified postcondition of the `Basis` methods it reaches (S15): the basis's fields are private, only `add_row`, `assert_rel` and the constructors add a definition, a permanent relation or a literal reason, every other `&mut` method ensures `inv()`, the same definitions and `claims_kept`, and the search calls neither `add_row` nor `assert_rel` (`LRASolver::assert_rel` is now test-only). | in code (approved by the user 2026-11-30) |
| T-P1 | `panic!` does not return. This justifies `ensures false` on `side.rs::literal_mismatch` (P2.3, the old `assert!` that a term's literal equals its NNF's), on `clause_queue.rs::protocol_violation`, which runs when CaDiCaL asks for a literal with nothing queued, and on `cnf_cache.rs::too_many_vars` (SAT variable overflow, P1.6). **P2.4 uses:** `term_table.rs::no_term` (a missing term, formerly `TermOption::unwrap`), and `term_lits.rs::no_egraph_id` / `no_solver_uid` (the old `to_egraph_id` / `to_solver_uid` panics), `no_literal` (the old `get_lit_from_u64` unwrap) and `no_term_for_lit` (the old `get_term_from_lit` unwrap). **P3.2 use:** `instance.rs::no_literal_for` (the old `get_lit_from_u64` / `get_lit_from_term` unwraps for the quantifier and the NNF of an instance). **P3.3 uses:** `skolem.rs::no_literal_for` (the same unwraps for a Skolemization) and `skolem.rs::no_skolem` (the old `panic_not_quant`). **P4.1 uses:** `proof_forest.rs::no_node` (an e-graph id out of range, formerly a `Vec` index panic) and `bad_backtrack` (the old `assert_eq!`s and `get_parent` panic in `proof_forest_backtrack`: the logged union is not where re-rooting left it). **P5.2 uses:** `translation.rs::lit_not_found` (the old `get_u64_from_lit_with_polarity` panic) and `bad_var_id` (new: the backend returned a `VarId` other than the next one). **P6.1 use:** `dt_axioms.rs::no_constructor` (the old `unwrap` in `learn_selector_ctor_clause`: a constructor application whose constructor is not in its sort's declaration). **P7.4 uses:** `lira_state.rs::seed_failed` (the old `expect` building the seed row), `reassert_failed` (the old panic re-asserting a permanent bound after a backtrack), and `translation.rs::backend_failed` (the backend's errors, which `lira.rs` used to turn into panics). | Rust semantics. | in code (P4.1 uses approved by the user 2026-11-16; P2.4, P3.2, P3.3, P5.2, P6.1 and P7.4 uses approved 2026-11-30) |
| T-V | Verus, Z3, rustc, and the vstd specs. | Standard. | — |

Excluded from the verified configurations, and rejected under `--verified-fragment` since P7.6:
the Z3 arithmetic backends, the from-scratch `Internal` arithmetic backend (it is kept for
comparison only), `--arithmetic none`, the MiniSat SAT backend, `--ddsmt`, and the search
heuristics with other than their default values. Proof output (`proof/`, `--proof`,
`--partial-proof`) is allowed but not verified: it does not affect the answer, and in-place
verification replaces it as the trust story.

**Sunstone.** `SUNSTONE_PLAN.md` records how Sunstone entered the claim. In short: it was added
as an opt-in backend outside the claim on 2026-12-16 (with the adapter T-C2). The
type-invariant prototype of 2026-12-17 showed that Verus checks, without new trust, almost
everything that a verified propagator shell needs (the glue invariant through Sunstone's
`solve`, `solver.clauses() == base ++ delivered`, the `cb_decide` postcondition, the requests'
`wf()`, and the literal-map part of `tracks(cache)`, by run-time checks against exec uids under
T-Y4). The exception was the identity of the input signature: `sig0` cannot be carried through
Sunstone, whose spec keeps only integer data of the propagator across `solve`, and the
signature equalities of the pushes cannot be checked at verified call sites, because every
`Sig` is ghost-only. On 2026-12-18 the user chose to anchor the input signature with a spec
constant (the signature anchor of T-Y4, approved the same day; S3 now reads
`cache.sig() == input_sig()`). The verified driver `solve_sunstone`
(`src/verified/sunstone_driver.rs`) and shell (`src/verified/sunstone_shell.rs`) then replaced
the adapter (T-C2 removed, 2026-12-18): the driver proves that its `Verdict::Unsat` is
`unsat_sound` for the glue's input, with no trusted item beyond T-SS1 and the T-Y4 anchor, and
rests on the obligation S19. `--verified-fragment` accepts Sunstone since 2026-12-19, and it is
the default backend since the same day.

### 2.2 The verified configuration and the claim

This is what the verification establishes, as of 2026-12-04, updated on 2026-12-19
(`SOUNDNESS_CLAIM.md` explains it). The user decided on 2026-11-23 that only the default
configuration is in scope (§1), and on 2026-12-04 that `SOUNDNESS_CLAIM.md` states the claim for
the `--no-default-features` build only. Since 2026-12-19 there are two verified
configurations, which differ only in the SAT solver:

- **The default build**, `cargo build --no-default-features`: the arithmetic backend is the
  default `internalincremental` and the SAT backend Sunstone (the default `--sat-backend`).
  Nothing about the SAT solver is trusted beyond T-SS1. `unsat` comes only from
  `solve_sunstone`.
- **The `cadical` build**, `cargo build --no-default-features --features cadical`, run with
  `--sat-backend cadical`: the same, with CaDiCaL as the SAT solver, which is trusted (T-C1).
  `unsat` comes only from `Glue::unsat_cadical`. In that build `--sat-backend sunstone` is the
  default configuration's claim again.

Both share the rest:

- **Build:** `--no-default-features`, so the arithmetic backend is the default
  `internalincremental`.
- **Command line:** `sundance-smt --verified-fragment [options] file.smt2`. The options may
  be `--debug`, `--stats`, `--proof`, `--partial-proof` and `--trail-out`, which only write
  output, and `--timeout`, which can only stop the search early (`unknown`). Every other
  option must have its default value (given explicitly or not); otherwise the solver exits
  with an error before reading the input (`Args::reject_outside_verified_configuration`). The
  unit test `every_option_is_classified` fails when an option is added without being
  classified.
- **Input:** the script must be one non-incremental query (no `push`, `pop`, `reset`,
  `reset-assertions` or `check-sat-assuming`, and no `assert` after the first `check-sat` or
  `exit`), must not declare a sort named `Int` or a symbol named like an `Int` operator, and,
  after let-elimination and `define-fun` inlining, every assertion must use only the Booleans,
  uninterpreted sorts and functions, linear `Int` arithmetic, non-parametric datatypes and
  quantifiers. `Real`, bit-vectors, strings, regular expressions, arrays, sets, `match`, ground
  non-linear `*`, parametric datatypes and sorts, and recursive definitions (P7.7) are errors.
- **Claim:** if the solver prints `unsat`, then `¬satisfiable(ctx_sig(ctx),
  view_all(ctx_sig(ctx), F))`, where `F` holds the script's assertions after let-elimination and
  `define-fun` inlining (P1.8, "the resulting claim"); by T-F2, the script's assertions are then
  unsatisfiable.
- **It rests on** the TCB above: the register (§2.1), the shim obligations S1–S19 (S4 only on
  CaDiCaL, S19 only on Sunstone), and the unverified run-time checks.
- **Not claimed:** `sat` (P8.1; the solver can answer `sat` wrongly with `--arithmetic none`,
  P7.6, and gave a wrong `sat` on recursive definitions before P7.7 rejected them), completeness and termination (§1), and the absence of panics (P8.2;
  a panic inside a CaDiCaL callback aborts the process; on Sunstone it unwinds, and the process
  exits with status 101). The eDRAT proof file is not verified.

## 3. The top-level spec (done, `verification/spec/`)

| File | Contents |
|---|---|
| `syntax.rs` | Spec AST (`Term`, `Sort`, `ArithOp`), structural symbols `Sym` (`Id(chars, indices)` / `Local(id)`, P1.3), datatype signature `DtSig`, `Sig`, `sig_extends`. |
| `subst.rs` | Substitution with renaming of bound variables (`subst`, `rename_ok`, `bound_vars`, `free_vars`, `closed`): the meaning of yaspar's `subst` (T-Y10). P3.1: the substitution lemma `lemma_subst_eval` and environment irrelevance `lemma_eval_env_agree` (all proved). |
| `semantics.rs` | `Value`, `Interp`, `has_sort`, `eval`, `holds`, `wf_sort`, `wf_sig` (including well-founded datatypes, `dt_well_founded`), `wf_interp` (opaque), `models` (opaque), `satisfiable`, `agrees_on`. |
| `typing.rs` | `sort_of` / `well_sorted` / `wf_formula`, `env_sorted`, `bind_sorts`; `lemma_eval_has_sort` (well-sorted terms evaluate to values of their sort), `lemma_formula_is_bool`, `lemma_bind_env_sorted`, `lemma_sort_of_extends` (Skolem extension preserves sorts), and the `eval_seq`/`sort_seq` indexing lemmas; inhabitation `lemma_sort_inhabited` (P0.4); symbol irrelevance `lemma_eval_agree` (P0.2a), `lemma_has_sort_udom` (all proved). |
| `skolem.rs` | `lits_wf`, `inputs_wf`, `ghost_wf`; `skolem_extends`, `skolem_chosen`, `skolem_interp`; **`lemma_add_skolem`** (P0.2); freshness `sig_syms_in`, `fresh_for`, `skolem_sig`, `lemma_skolem_sig` (P0.6). P3.3: the guarded clause a Skolemization adds (`skolem_clause`), what it claims (`skolem_cond_clause`: the clause holds in every wf interpretation in which the constants are witnesses), **`lemma_skolem_clause`**, the sort of a Skolem constant (`lemma_skolem_const_sort`), and the weakenings `lemma_skolem_cond_extend`, `lemma_valid_skolem_cond`, `lemma_valid_weaken` (all proved). |
| `clauses.rs` | DIMACS `Lit`, `Clause`, `LitMap` (var → term), `induced` assignment, `prop_unsat`, `valid_clause`, `entailed_clause`, `lits_extend`. Weakening (P1.4): `clause_subset`, `db_implies`, `db_includes`, `lemma_prop_unsat_weaken` (if `db1` implies `db2` and `db2` is unsat, so is `db1`), `lemma_db_includes_implies`, `lemma_db_implies_append` (all proved). |
| `soundness.rs` | The invariant `db_sound`, the step lemmas, `lemma_db_sound_sub` (soundness depends only on which clauses the database contains), and **`theorem_cdcl_t_unsat_sound`** (all proved). |
| `denote.rs` | `lit_denotes(sig, lits, l, φ)` (literal `l` is true exactly when `φ` holds, in every wf interpretation), plus lemmas for variables, negation, `=` symmetry, `(= y true/false)`, and stability under signature and `lits` extension (`lemma_wf_interp_mono`). P1.6, all proved. P2.4: `lemma_eq_bool_side`, `lemma_denotes_eq_bool` (the `make_eq` shortcuts with a constant on either side), `lemma_denotes_const_eq` (two constants). |
| `top.rs` | `SolveResult`, `unsat_sound`, `result_sound`, `SolverGhost`, `solver_inv` (`db_sound` ∧ `ghost_wf`), `theorem_top_level_unsat` (proved). |
| `instance.rs` | P3.2: substitution preserves sorts (`lemma_subst_sort_gen`, `lemma_instance_sort`), `inst_ok` (partial substitutions), `lemma_instance` (moved from `subst.rs`), and the validity of the instance clause, `lemma_instance_clause` (all proved). |
| `rat.rs` | P5.1: rationals as `num / den` pairs (`Rat`, `wf`: `den > 0`), value equality and order by cross-multiplication (`req`, `rle`, `rlt`), `radd`/`rneg`/`rsub`/`rmul`/`rdiv`, `rfloor`/`rceil`/`ris_int`, `rat_reduced`. Lemmas: `req` is an equivalence and `rle` a total order on values, the operations respect `req`, the ring laws, monotonicity of `+` and of multiplication by a non-negative (strictly, positive) rational, the integer embedding, floor/ceiling, and "in lowest terms, an integer has denominator 1" (all proved). |
| `qdelta.rs` | P5.1: `Q_δ` (`QD`: `rat + inf·δ`), componentwise `qeq`, lexicographic `qle`/`qlt`, `qadd`/`qneg`/`qsub`/`qscale`, `qinst`, `qis_int`, `qfloor`. Lemmas: `qle` is a total order on values (`lemma_qle_total`, `_trans`, `_cong`), `Q_δ` is an ordered vector space over `Q` (`lemma_qadd_mono`, `lemma_qscale_mono`, `lemma_qd_ops_cong`), the embedding of `Q` keeps order (`lemma_qd_embed`), strict bounds: `v < c` iff `v <= c − δ`, `c < v` iff `c + δ <= v` (`lemma_qd_strict_upper` / `_lower`), and `qfloor` is the largest integer `<= x` (`lemma_qfloor`). P5.6: an integer is `<= k` or `>= k + 1` (`lemma_qd_int_split`) (all proved). |
| `lin.rs` | P5.2: the arithmetic solver's linear expressions and constraints over variable valuations (`Lin`: constant, terms, `div` / `mod` entries; `Con`: `Le` / `Lt` / `Eq`), their values `lin_val` / `con_holds` (`div` / `mod` as the interpretation has them, `smt_div` / `smt_mod`), `lin_below` / `con_below`, `lin_var`. Lemmas: values depend only on the variables' values (`lemma_lin_val_agree`, `lemma_con_holds_agree`), appending a term or a `div` / `mod` entry (`lemma_tsum_push`, `lemma_dsum_push`), and the quotient row: for `n ≠ 0` and `q = (div a n)`, `0 <= a − n·q <= |n| − 1` and `(mod a n) = a − n·q` (`lemma_quotient_row`, from `lemma_euclid`) (all proved). |
| `rel.rs` | P5.3: the simplex front end's relations `Σ aᵢ·xᵢ ⋈ c` over a valuation of any variable type (`RelV`, `RKind`, `kind_holds`, `lsum`, `rel_holds`). Lemmas: a sum changes by the term's value when a term is inserted, removed, or added to a coefficient (`lemma_lsum_insert`, `_remove`, `_remove_zero`, `_add_at`); scaling the coefficients scales the sum (`lemma_lsum_scale`); scaling a relation by a positive rational, or negating it and reversing the kind, keeps its solutions (`lemma_rel_scale`, `lemma_rel_negate`); integer coefficients and values give an integer sum (`lemma_lsum_int`); and rounding a bound against an integer value (`lemma_round`: `l <= c` iff `l <= ⌊c⌋`, `l < c` iff `l <= ⌈c⌉ − 1`, and the two lower-bound cases; `l = c` only for an integer `c`) (all proved). |
| `farkas.rs` | P5.5: the Farkas argument of a conflict row. A `Q_δ` value as a pair of reals under the lexicographic order `ple`, which is `qle` (`lemma_qle_ple`, from `lemma_rv_le`); `ple` is kept by addition, sums and scaling with a sign (`lemma_ple_add`, `lemma_sumr_ple`, `lemma_ple_scale`). **`lemma_farkas_below`** / **`lemma_farkas_above`**: a row whose current value is below its lower (above its upper) bound, with every term of a valuation `y` on the wrong side of the current term, cannot hold for a `y` within that bound; `lemma_col_below` / `lemma_col_above` give each term's inequality from the cited bound (all proved). |
| `tableau.rs` | P5.4: the tableau's rows as linear identities, over Verus's `real`s. `rv` is the value of a `Rat`; it turns `req` into `==` and the `Rat` operations into the field operations (`lemma_rv_req`, `lemma_rv_ops`), so the linear algebra is real arithmetic. `sumr` is a finite sum (`lemma_sumr_split`, `_update`, `_lin`, `_ext`, `_zero_tail`), and `lsum` is one (`lemma_lsum_rv`). **`lemma_row_replace`**: rewriting a row `x = Σ d_c·y_c` by the pivot row `x_r = Σ a_c·y_c` on column `k` (`t·a_k = d_k`; the new row is `t·x_r + Σ_{c≠k} (d_c − a_c·t)·y_c`) keeps its value; the pivot row is the case `d = e_k` (`lemma_unit_row`) (all proved). |
| `occurs.rs` | P6.3: acyclicity of datatype values. `vheight` is the height of a value (one more than its highest field for a constructor value); a field is lower than its value (`lemma_field_lower`), so no cycle of values that goes strictly down in height at every step can come back to its start (**`lemma_no_descent_cycle`**) (all proved). |
| `sanity.rs` | Non-vacuity checks: `(and p (not p))` is unsat, `p` is sat, `(and p (not p))` is well-sorted, a recursive `List` datatype satisfies `wf_sig`, and the preconditions of `lemma_instance` hold for an instance with a renamed inner binder (`sanity_instance`). Euclidean `div`/`mod` lemma. |

### Semantic choices (reviewed and approved by the user, 2026-11-10)

These define what "correct" means.

- `Int` is the mathematical integers. `Real` is excluded, and `theory_check` rejects it
  (added 2026-11-11; before that, a `Real` term only hit a `panic!` in
  `solver_state.rs` once it was registered).
- Uninterpreted sorts get an arbitrary **non-empty** domain chosen by the
  interpretation. Countable domains (`Set<int>`) suffice, by Löwenheim–Skolem. A
  fixed infinite domain would be **wrong**: it would make
  `(forall ((x U) (y U)) (= x y))` unsat.
- Datatype values are finite constructor trees, so distinctness, injectivity and
  acyclicity hold by construction. Selector-on-wrong-constructor, `(div x 0)` and
  `(mod x 0)` are chosen freely by the interpretation, as SMT-LIB specifies.
- `div`/`mod` are Euclidean (`lemma_euclid`). `+`, `*` and `-` are n-ary, with unary
  `-` as negation. Comparisons are chainable.
- Annotations, including `:pattern`, are semantically irrelevant, and the view drops
  them. Triggers affect only completeness.
- Evaluation depends only on the datatype part of the signature, so adding Skolem
  symbols never changes the meaning of existing terms.

### The proof architecture

Sundance's theory modules affect search **only by adding clauses**, and **every SAT
variable stands for a term** (`CNFCache.var_map_reverse`, including Tseitin variables;
see `cnf.rs::cnf_nnf_tseitin`). The whole soundness argument therefore reduces to one
ghost invariant:

```
db_sound(sig0, F, sig, lits, db) :=
    sig_extends(sig0, sig) ∧ every var in db is in lits ∧
    ∀ I. wf_interp(sig0, I) ∧ models(I, F) ⇒
        ∃ I2. wf_interp(sig, I2) ∧ agrees_on(sig0, I, I2) ∧ models(I2, F)
              ∧ cnf_sat(induced(I2, lits), db)
```

`theorem_cdcl_t_unsat_sound`: `db_sound ∧ prop_unsat(db) ⇒ ¬satisfiable(sig0, F)`.

Every clause producer must discharge one of these step lemmas:

| Step lemma | Status | Used by |
|---|---|---|
| `lemma_db_sound_empty` | proved | start of `cdcl_decision_procedure` |
| `lemma_add_valid` (clause valid in all wf interpretations) | proved | Tseitin definitions; `ite`/`abs` side constraints; datatype axioms; e-graph conflicts; arithmetic conflicts; trichotomy; QI instances; instance Tseitin clauses |
| `lemma_add_entailed` (clause holds in every model of `F`) | proved | top-level unit clauses of the input assertions |
| `lemma_extend_lits` (new SAT vars) | proved | `new_var`, `new_var_for_term`, `make_eq`, `sync_new_vars` |
| `lemma_add_skolem` (fresh constants, clauses that hold when the constants are witnesses; `skolem.rs`) | proved | `quantifiers/skolem.rs` |

In code, these lemmas are applied by the verified choke points of `src/verified/glue.rs`
(P1.8). Every step lemma above is used together with the well-formedness invariant
`ghost_wf(sig0, F, sig, lits)`: `wf_sig(sig)`, the inputs are closed well-sorted
formulas of `sig0`, and every `lits` entry is a closed well-sorted formula of `sig`.
`lemma_add_skolem` both needs and re-establishes it. For the other steps it is
preserved trivially, except that `lemma_extend_lits` call sites must show that the
new entries are well-sorted (P1.6).

The ghost database may be a superset of what CaDiCaL actually received, because
`prop_unsat` is monotone. We therefore add a clause to the ghost `db` when it is
**queued**, at the choke points below, rather than when CaDiCaL pulls it.

## 4. Clause producers: the proof obligations in the code

| Site | Clause | Obligation |
|---|---|---|
| `cdcl.rs:219` (`add_clause_to_proof_and_solver`, input) | Tseitin of NNF(assertion), plus the top unit | defs: `valid`; unit: `entailed` (needs NNF ≡ input) |
| `Glue::side_constraints` (input side constraints, P2.3) | verified `side::side_constraints` (formerly `preprocess::check_for_function_bool`): `ite`, `abs`, Boolean-under-function: **proved** `valid`; the eager datatype axioms (`dt_axioms::datatype_axioms`): **proved** `valid` (P6.1) | `valid` |
| ~~`cadical_propagator.rs` `queue_theory_clause`~~ | removed (P7.4). Every propagator lemma of the verified configuration is queued with `queue_proved_clause` (`Glue::push_proved`); the conflicts of the arithmetic backends outside it go through `queue_unverified_clause` (`Glue::push_unverified`, which requires `false`; S16) | — |
| `cadical_propagator.rs` `check_partial_arithmetic_trail`, `cb_check_found_model` | partial-trail / final arithmetic conflict (`QfLia`) | `valid` (LIA): **proved** (P7.4, `Glue::push_proved` of the one-clause buffer of `ArithTranslator::check_partial` / `check_backend`, `lemma_conflict_valid`; under S14 and S15). P5.2: what the backend receives is verified (`translation.rs`): every definition holds, and every constraint holds when its literal is true, so a conflict whose constraints have no common integer solution is a valid clause (`ArithTranslator::lemma_refutation`). P5.3: the backend's rewriting of a constraint (`Rel::normalize`, `Rel::tighten_integral`, `Rel::to_qdelta_bounds`, `src/verified/linear_rel.rs`) keeps its integer solutions, and a constraint that `tighten_integral` rejects has none. P5.4: the tableau rows the conflicts are read from are identities implied by the slack definitions (`Basis::inv`, `src/verified/basis.rs`), and a cached slack stands for its form. P5.5: the simplex's assignment satisfies every row (`Basis::inv`), and its conflict (`Basis::conflict`) cites bounds that no valuation satisfying the definitions satisfies (`infeasible`, the Farkas argument); a bound crossing the opposite one is decided by the verified `crosses_upper` / `crosses_lower`. P5.6: branch-and-bound's bounds and conflicts are kept by the verified basis (`Basis::branch_*`, `src/verified/branch.rs`), and the conflict it returns is an integer conflict of the bounds it started from (`Basis::int_infeasible`). P5.7: every bound carries its reason (literal and relation, or permanent), kept and backtracked with it by the basis, and the backend's conflict clauses are verified `Refutation`s (`Basis::explain`, `assert_rel`, `prepare`): the cited literals' relations have no common integer solution satisfying the definitions and the permanent relations. P5.8: the partial-trail check's clause is the same verified `Refutation` as the final check's (a conflict pending from a push, or `Basis::explain` of the conflict `Basis::conflict_at_root` keeps for the root relaxation), and a `Refutation`'s clause holds only the negations of cited literals (`only_cited`). P7.1: an interpretation gives lira's internal variables an integral valuation satisfying the definitions of every `Refutation` (`lira_val`, `verified/lira_vars.rs`; `lemma_refutation_val`, `verified/valuation.rs`). P7.2: the backend's affine forms and constraint relations are built by verified code (`Forms`, `verified/lira_forms.rs`), and a cited relation holds under `lira_val` whenever its literal is true (`ArithTranslator::lemma_lit_rel`). P7.3: the quotient rows' permanent relations are built and recorded by verified code (`Forms::perms`, `QuotRow::bound_rels`), and they hold under `lira_val` (`Forms::lemma_perms_val`). P7.4: the backend's state and its push, backtrack and check paths are verified (`LiraIncrementalState`, `verified/lira_state.rs`): every `Refutation` it reports cites relations its forms built for the cited literals' constraints, relies on its forms' permanent relations, and has definitions whose slacks are slacks (`ref_ok`); the translator drives it directly (not through `dyn`), in lockstep with its own records (`lira_ok`), and turns the `Refutation` into a clause proved valid (`lemma_conflict_valid`). A3 is discharged |
| `cadical_propagator.rs` `notify_assignment` | e-graph conflict (shrunk) | `valid` (EUF + Bool + constants): **proved** (P4.3, `Glue::push_proved` of `euf::conflict_clause`, under S6 and S7). P4.1: the proof forest the explanation walks is verified to be labelled correctly (`proof_forest.rs`). P4.2: the explanation is verified to imply the explained equation (`explain.rs`). P4.3: the conflict is built by verified code (`conflict.rs`), and its clause, shrinking included, is proved valid (`euf.rs`) |
| `cadical_propagator.rs` `emit_trichotomy_for_pair` | Nelson–Oppen trichotomy | `valid` (`Int`): **proved** (P5.9, `Glue::push_proved` of `trichotomy::trichotomy_clause`, under S10) |
| `cadical_propagator.rs` `cb_check_found_model` | NO probe conflict | `valid` (EUF): **proved** (P4.5, `Glue::push_proved` of `euf::conflict_clause`, as for the `notify_assignment` conflicts) |
| `cadical_propagator.rs` `notify_assignment` | datatype lemmas of `process_assignment`: tester exclusion, the lazy constructor-selector axiom with its side constraints | `valid`: **proved** (P6.2, `Glue::push_proved` of `dt_lazy::tester_exclusion` / `dt_lazy::ctor_selector_axiom`, each clause without repeated literals, `euf::dedup_proved`; under S13) |
| `cadical_propagator.rs` `cb_check_found_model` | deferred tester splits | `valid`: **proved** (P6.2, `Glue::push_proved` of `dt_lazy::deferred_split`, under S13) |
| `cadical_propagator.rs` `cb_check_found_model` | occurs-check conflict | `valid` (datatypes): **proved** (P6.3, `Glue::push_proved` of `dt_occurs::occurs_clause`, under S6 and S13) |
| `cadical_propagator.rs` `apply_instances` | instance clauses (`Glue::push_buffered`, P3.2): **proved** `valid` (`instance.rs`), their side constraints included since P6.1 (under S12); Skolemization batches (`Glue::push_skolem_batch`, P3.3): **proved** by `lemma_add_skolem`, the body's side constraints included since P6.1 | `valid` / `lemma_add_skolem`. For a Skolemization, the guarded clause and the body's definitional clauses go in as one `cs` batch, together with the signature and `lits` extension, because the witnesses are chosen when the batch goes in. They are then queued one at a time, which only shrinks the ghost database. |
| `instance.rs::instance_clauses` (P3.2) | instance body Tseitin and the guarded top clause | `valid`: **proved** |
| `skolem.rs::skolem_clauses` (P3.3) | the guarded Skolem clause, plus the body's Tseitin clauses and side constraints, each gated on the body's literal | the guarded clause: **proved** under `skolem_chosen`; the gated definitions: `valid`, **proved** (the datatype axioms since P6.1) |
| `proof_tracer.rs:461` `push_skolem_or_instantiation_derivation` | proof only, never sent to CaDiCaL | none (out of scope) |

## 5. In-place verification strategy

1. **Build integration** (done, P1.1). Add `vstd` as a dependency and `[package.metadata.verus]
   verify = true`, and verify with `cargo verus verify`. Plain `cargo build` keeps
   working, because ghost code is erased. Code outside `verus! {}` is ignored by Verus.
   Verified code is therefore adopted module by module, and everything else is treated
   as external, which makes it implicitly trusted. Each module moved inside `verus!`
   shrinks the TCB.
2. **The spec crate becomes a dependency** (done, P1.2). Move `verification/spec` into a workspace
   member, `sundance-spec`, used by the main crate.
3. **Ghost state** (done, P1.6/P1.8). Each component of `SolverGhost` lives next to the
   exec state it describes: `sig` and `lits` in the verified `CNFCache`, and `db` as
   the clauses given to the SAT solver directly (Sunstone's `clauses()` before `solve`, or
   CaDiCaL's `added(s)`) followed by `ClauseQueue::queued()`. The verified `Glue`
   (`src/verified/glue.rs`) owns the queue and snapshots of the rest, and `Glue::inv`
   assembles them into `solver_inv`. The exec maps are private, so every change goes
   through verified methods. A Verus `type_invariant` is not usable: it rejects `&mut` calls on fields
   that may unwind, such as `Vec::push` and `HashMap::insert`. The component invariants
   are therefore explicit pre- and postconditions. CaDiCaL calls the trait methods from
   C++, so between callbacks `Glue::inv` is carried by encapsulation and the shim
   obligations S1–S18 (P1.8, P5.2, P5.4, P5.9, P6.1, P6.2, P7.2, P7.4, P7.5). On Sunstone
   (since 2026-12-18) the verified shell owns the glue, and its type invariant carries
   `Glue::inv` and `returned_clauses(external_clauses_added()) == base ++ delivered` between
   callbacks. Each trait method swaps the whole shell out before it works on the parts, so no
   field of a type-invariant value is lent to a call that may unwind.
4. **The boundary to the SAT solver.** On CaDiCaL (the `cadical` configuration), the
   `ExternalPropagator` impl is unverified code that calls the verified glue (`next_lit`,
   the pushes), and the `unsat` exit `Glue::unsat_cadical` calls `theorem_top_level_unsat`,
   with `prop_unsat` supplied by the trusted `cadical_spec::unsat_certificate` (T-C1). On
   Sunstone (the default), there is no trusted shim: the shell's trait methods are verified
   against Sunstone's `ExternalPropagator` spec, and the verified driver `solve_sunstone`
   gets `prop_unsat` from Sunstone's verified `solve` (T-SS1) and then applies the same
   theorem. The callback code behind the shell is reached through `external_body` hooks that
   claim nothing.
5. **Proof-carrying clause construction.** Producers return the clause together with a
   ghost/`Tracked` witness: `proof { lemma_add_valid(...) }` at the call site, which
   requires `valid_clause(sig, lits, c)`. Each theory proves `valid_clause` for its
   output from its own *internal* invariant. We never need to prove the full
   correctness of the e-graph or the simplex, only that **what they cite justifies
   what they emit**.
6. **What can stay unverified.** Search heuristics, trigger inference, e-matching (it
   only selects *which* instances to add; every instance is valid), the choice between
   instantiating and skolemizing a quantifier (P3.4: both are valid for either kind),
   batching, `elevate`,
   eager QI, decision heuristics, stats, logging, and proof output. Each of these
   lives outside `verus!` or in `external_body` functions that do not touch the ghost
   state.

## 6. Phased task list

Effort is a rough size: S < 1 week, M 1–3 weeks, L > 3 weeks.

### Phase 0: Finish the spec (S–M)

- [x] P0.1 Semantics, clause layer, `db_sound`, meta-theorem, top-level theorem, sanity checks.
- [x] P0.2 `lemma_add_skolem` (`skolem.rs`, 2026-11-10). Given a closed, well-sorted
      `q = ∃x̄.φ` or `q = ∀x̄.φ`, fresh pairwise-distinct constants `k̄`
      (`skolem_extends`), a `lits` extension whose entries are well-sorted under
      `sig + k̄`, and clauses `cs` that hold in every wf interpretation in which `k̄`
      are witnesses of `q` (`skolem_chosen`: if `q` has existential force, then
      `φ(k̄) == (q is Exists)`), it preserves `db_sound` and `ghost_wf` for
      `sig + k̄`. Sundance's Skolems are always constants (`declare-const` over closed
      quantifiers), so constants suffice. Proved from:
      (a) symbol irrelevance, `typing.rs::lemma_eval_agree`: interpretations that agree
          on `sig` give terms that are well-sorted under `sig` the same value.
          "Occurring in `t`" is captured by well-sortedness, so no separate
          free-symbol function is needed;
      (b) the substitution lemma is **not** needed for the step lemma itself. The
          precondition is semantic, and P3.3 discharges it with P3.1
          (`eval(φ[k̄/x̄]) == eval(φ, x̄ := k̄)`);
      (c) sort inhabitation (P0.4), used when `q` lacks existential force.
      The new invariant `ghost_wf` (added to `solver_inv`) provides that `F` and the
      old `lits` are well-sorted under the old signature.
- [x] P0.3 `well_sorted(sig, env, t, s)` predicate, plus a lemma that well-sorted
      terms evaluate to values of their sort under a wf interpretation. Needed
      wherever a lemma relies on, for example, a Boolean term evaluating to `Bool`
      (merging an atom with `true`/`false`). Done in `typing.rs` (2026-11-10).
      Notes:
      - `sort_of` mirrors `eval`: a symbol in `sig.dt.funs` is a datatype symbol even
        if it is also in `sig.funs`. As a result, the lemma does not need `wf_sig`.
      - Arithmetic arity is deliberately **not** checked, because `eval_arith`'s
        result sort does not depend on it. This keeps the future trusted axiom "the
        view of a typechecked term is well-sorted" (P1.3) weaker. yaspar's arities
        are recorded in the module doc, for lemmas that need them.
      - Quantifiers require `wf_sort` for their bound variables, which P0.2(c) and
        P3.1 will use. `lemma_bind_env_sorted` is the sort half of the quantifier
        unfolding that P2/P3 need.
- [x] P0.4 Inhabited datatypes in `wf_sig` (2026-11-10). `wf_sig` now requires
      declared field sorts and `∃ rank. dt_well_founded(dt, rank)`: every datatype has
      a constructor whose datatype fields have strictly lower rank. This is
      equivalent to yaspar's fixpoint check `ctx/dt.rs::check_dt_emptiness`. Proved
      `typing.rs::lemma_sort_inhabited` (every `wf_sort` is inhabited under a wf
      interpretation). `sanity_list_wf_sig` shows the condition is satisfiable for
      recursive datatypes.
- [x] P0.5a User review of the semantic choices in §3 (approved 2026-11-10).
- [x] P0.5b User review of the trusted axioms (§2.1). A wrong trusted axiom is the main
      way this effort could become unsound. **The P1.3 yaspar layer was approved by the user
      on 2026-11-11** (T-F1, T-F2, T-Y1–T-Y10, T-D1, including `wf_sig(sig0)`,
      `inputs_wf(sig0, F)`, the `fresh_var` spec, and symbol-view injectivity from P0.6).
      The later items were approved by the user on 2026-11-11 as well: T-C1 and T-P1 (P1.4),
      T-L1 and T-L2 (P1.5), and the P1.6 extensions (`term_clone` under T-Y4,
      `too_many_vars` under T-P1). The P1.8 extension of T-C1 (`cadical_spec::new`: a new
      solver has `added(s) = []`) was approved by the user on 2026-11-12. The P2.2 wrappers (`mk_implies`, `mk_bool_sort`, `mk_int_sort`, `mk_zero`, `mk_qid_ge`,
      `mk_qid_minus`, `sort_eq`, `sort_clone`, `qid_clone`, `const_bool`, `qid_cmp`, `qid_is_abs`)
      and the P2.3 items T-S1 and T-S2 (plus the new T-P1 use `literal_mismatch`) were approved by
      the user on 2026-11-12. Every **in code** entry in §2.1 is now reviewed, except the P2.4
      extensions of T-S1, T-S2 and T-P1 (2026-11-12), the P3.2 extensions of T-Y10 and T-P1, and
      the P3.3 items — the generalization of T-Y7 to signatures extended by non-datatype symbols,
      the wrappers `mk_skolem_const` (T-Y3), `str_clone` (T-Y4) and `subst_empty` / `subst_push`
      (T-Y10), the T-P1 uses in `skolem.rs`, and T-Y8, which is now in code as the call-site
      obligations `inst_pre` and `skolem_pre` (2026-11-13) — all **pending review**. The P4.1 T-P1
      uses `no_node` and `bad_backtrack` (2026-11-14) were approved by the user 2026-11-16.
- [x] P0.6 Decide how Skolem symbols are named in the view (`context.fresh_var`
      produces strings). Add a ghost freshness invariant: the Skolem symbol is not in
      `sig.funs`. (2026-11-10, `skolem.rs`.) **Decision:**
      - Skolem names use the same injective symbol view `Str → Sym` as every other
        identifier, with no special encoding.
      - yaspar's `fresh_var` returns a string not yet interned in the arena, then
        interns it.
      - Skolems are not declared in the `Context` symbol table, so the ghost
        `SolverGhost.sig` is the source of truth for them.

      **Invariant** (restated in P1.3 as `names_interned(sig, interned(ctx))`, because the pinned
      vstd's sets are finite): `sig_syms_in(sig, interned)`, meaning every symbol of the ghost
      signature is the view of an interned string. The trusted `fresh_var` spec
      (P1.3) gives `fresh_for(interned, k̄)`. `lemma_skolem_sig` turns that into
      `skolem_extends(sig, skolem_sig(sig, k̄, x̄), k̄, x̄)` and re-establishes
      `sig_syms_in` for `interned + k̄`.

### Phase 1: Infrastructure (M)

- [x] P1.1 Add `vstd` and the `cargo verus` setup. Confirm that `cargo build
      --no-default-features` and CI (both `local-z3` and no-features, Linux and macOS)
      are unaffected. Add a CI job for `cargo verus verify` (and `verification/verify.sh`
      until then). (2026-11-11.) What was done:
      - `vstd = "=0.0.0-2026-11-01-0251"` is pinned to match Verus release
        `0.2026.11.02.8bf68ee` (its `cargo-verus` toolchain manifest).
      - `[package.metadata.verus] verify = true` is set, plus the `verus_only` and
        `verus_keep_ghost` cfg lints.
      - `src/verified/mod.rs` imports `vstd::prelude`, which Verus requires in the
        verified crate, and holds `spec_link_check`, a proof that calls
        `theorem_top_level_unsat` across the crate boundary.
      - Verus processes the whole solver crate without errors; code outside `verus!`
        is ignored.
      - Checked locally: `cargo build`, `cargo clippy --tests -D warnings`,
        `cargo doc --workspace -D warnings`, `cargo fmt --all --check`, the unit
        tests (all pass), and `cargo verus verify` with both the local Verus build and
        the pinned release (vstd 2159, spec 51, solver 1, 0 errors).
      - CI job `verify` (ubuntu) downloads the pinned release and installs its
        toolchain.
      - Not tested: the CI job itself, and the `local-z3` feature (no local Z3
        headers).
      - Caveat: the release's bundled `z3` needs glibc ≥ 2.38. On older hosts (for
        example AL2023), set `VERUS_Z3_PATH` to a Z3 4.16.0 binary.
      - Bumping Verus means changing the version in three places: both `vstd` pins
        and `VERUS_VERSION` in `build.yaml`.
- [x] P1.2 Make the spec crate a workspace member that the main crate depends on.
      (2026-11-11.) The root `Cargo.toml` has
      `[workspace] members = [".", "verification/spec"]`. `sundance-spec` (path
      dependency) has `verify = true`, so `cargo verus verify` verifies it as a
      dependency. Plain builds erase its ghost code; `unused_imports` is allowed when
      `not(verus_only)`. `cargo fmt` now also formats its non-macro lines.
- [x] P1.3 **yaspar-ir trust layer** (in-repo, `src/verified/yaspar_spec.rs` and `src/verified/view.rs`). Done 2026-11-11; user review (P0.5b) approved 2026-11-11.
      **Design approved 2026-11-11**: a *structural* view. The trusted items are listed
      in §2.1 (T-Y1–T-Y10).
      - Handles (`HConsed<…>` = `Term`, `Sort`, `Str`), `Context`, and the leaf AST types
        are opaque external types. The raw `ATerm` enum is a *transparent* external type,
        so verified code can `match` on it.
      - `repr_of` plus one-line trusted wrappers (`term_repr`, `mk_and`, …) connect
        handles to contents.
      - `view(ctx, t) -> spec::Term` is an **untrusted**, open spec function over
        `repr_of`, including the builtin-name table (`"+"` → `Arith(Add, …)`, …).

      Decisions (2026-11-11):
      1. `Real` is rejected by `theory_check`, which is now done.
      2. The fragment is *assumed* (T-F1), backed by the unverified runtime check;
         `match` is now rejected there too.
      3. The first verified configuration excludes parametric datatypes. The new flag
         `--verified-fragment` rejects `par` (with unit tests).
      4. `flat_and`/`flat_or` were to be re-implemented in `verus!`. It turns out
         Sundance does not call them (every use in `cnf.rs` is commented out; NNF uses
         plain `and`/`or`), so there is nothing to re-implement, and no flattening is
         trusted. If they are reinstated, implement them in `verus!` over
         `mk_and`/`mk_or` rather than trusting yaspar's.

      Progress: the skeleton in `src/verified/yaspar_spec.rs` verifies. It has the type
      specs, `repr_of` (T-Y1), `term_repr` (T-Y2), and `mk_and`/`mk_or`/`mk_not` (T-Y3).
      Verus accepts the generic external types (`HConsed<T>`, `alg::Term<Str, So, T>`).
      A prototype showed that verified exec code can build terms and `match` on
      `term_repr`, with postconditions over `Vec<Term>` contents.

      Completed (original scope), 2026-11-11:
      - **Type specs.** Opaque: `HConsed<T>` (`Term`, `Sort`, `Str`), `Context`,
        `RTerm`/`RSort`, `Substitution`, `Constant`, `UBig`, `PatternArm`, `Attribute`.
        Transparent: `ATerm`, `Identifier`, `Index`, `QualifiedIdentifier`, `Local`,
        `VarBinding`, and the raw `Sort`. `Constant` is opaque because a transparent spec
        pulls in dashu's float types, whose trait impls Verus rejects. It is read through
        the trusted `const_view`.
      - **`view(sig, t)`** (`view.rs`, untrusted) is defined over `repr_of` with the
        `depth` measure (T-Y5). It comes with `view_seq`, `view_child`, `sort_view`,
        `ident_sym`, the builtin table `arith_op`, `binders_view`, `subst_view`, and
        `in_fragment`. Lemmas: `lemma_view_child`, `lemma_view_seq_index`,
        `lemma_view_and` (the view of an allocated `and`), and `lemma_fresh_name` (the
        P0.6 bridge).
      - **Specs:** `term_repr`, `sort_repr`, `term_uid`, `term_sort`, `term_subst`,
        `fresh_var`, and the allocators `mk_and`, `mk_or`, `mk_not`, `mk_eq`, `mk_ite`,
        `mk_app`, `mk_global`, `mk_bool`. Each has the `ctx_frame` frame condition. All
        are `#[inline(always)]` one-liners.
      - **Axioms:** `axiom_uid_injective`, `axiom_repr_injective` (T-Y4), and
        `axiom_depth` (T-Y5). A smoke test confirmed they do not prove `false`.
      - **`ctx_sig`, `interned`, `input_ok`.** The input facts (T-F1, T-F2, T-Y6, T-Y7,
        and the base of T-Y9) are packaged as `input_ok(ctx, F)`. This is a `requires`
        of the verified entry point (P1.8), **not** an axiom: a universal "typechecked
        terms are well-sorted" axiom would be inconsistent, because verified code can
        allocate ill-sorted terms. The same reasoning is behind `term_sort` requiring
        `in_fragment` and well-sortedness.
      - **Design changes during implementation:**
        - The spec's `Sym` is now structural, which removes the trusted string-encoding
          axiom (T-Y8 shrinks to `LocalId` uniqueness).
        - yaspar's `subst` renames every binder, so T-Y10 is stated up to an explicit
          renaming ρ (`subst.rs`).
        - The pinned vstd has finite `Set`/`Map`, so the P0.6 invariant is stated as
          `names_interned(sig, interned)`; `lemma_fresh_name` then provides
          `S = sig.funs.dom() + sig.dt.funs.dom()` for `lemma_skolem_sig`.
        - `--verified-fragment` now also rejects `declare-sort` with arity > 0. The view
          keys sorts by name, and no test or benchmark declares a parametric sort.
      - **Build:** `view.rs` is ghost-only and compiled under `cfg(verus_only)`. It
        verifies with both the local Verus and the pinned release; build, clippy, rustdoc,
        fmt and the unit tests pass.
      - **Next:** done. The user approved §2.1 for this layer (P0.5b, 2026-11-11).
- [x] P1.4 **CaDiCaL trust layer** (2026-11-11; trust items T-C1 and T-P1 approved by the user 2026-11-11).
      What was done:
      - **Trust layer** (`src/verified/cadical_spec.rs`, T-C1). `CaDiCal` is an opaque
        type and `Status` a transparent one. The ghost `added(s)` holds the clauses given
        directly. `add_clause` wraps `clause6` and requires `lits_ok`; `solve` keeps
        `added` unchanged. `unsat_certificate(s, q)` wraps `status()` and ensures
        `r ⇒ prop_unsat(added(s) + q.delivered())`. The verified
        `cadical_unsat(s, q)` (requires `q.wf()`) turns that into
        `r ⇒ prop_unsat(added(s) + q.queued())`. `cdcl.rs` now adds clauses and calls
        `solve` through these wrappers (all `#[inline(always)]`); the certificate is
        wired in by P1.8.
      - **Verified clause queue** (`src/verified/clause_queue.rs`). It replaces
        `disequalities: RefCell<Vec<Vec<i32>>>` with `clause_queue: RefCell<ClauseQueue>`
        (P1.7 removes the `RefCell`). `push` (requires `lits_ok`), `is_empty`,
        `next_len`, and `next_lit` (the body of `cb_add_external_clause_lit`) are verified.
        Ghost state: `queued()` (every clause pushed), `delivered()` (the returned
        literals, split at `0`), and `emitted()` (the clause in progress). `wf()` includes
        `db_implies(queued, delivered)`, and `lemma_unsat_transfer` uses it. Each
        delivered clause contains every literal of a queued clause (it is that clause in
        reverse order; only the implication direction is proved).
      - **Behaviour change (small).** The clause being delivered is moved out of
        `pending` into `current` when delivery starts. A clause pushed mid-delivery
        therefore cannot interleave with it, so correctness does not depend on CaDiCaL's
        callback order. Delivery order and literal order are unchanged. Asking for a literal
        with nothing queued still panics (T-P1).
      - **Found during verification.** A `0` literal inside a queued clause would split
        it into two stronger clauses, which is unsound. `push` therefore requires
        `lits_ok`. Its callers are unverified until P1.8, which makes this an obligation
        at the choke point (`clause_mapped` already gives `≠ 0`; `≠ INT_MIN` must come from
        the variable bound).
      - Type invariants were tried, but Verus rejects `&mut` field calls on a type with a
        `type_invariant` unless the function is `no_unwind`. `Vec::push` may unwind, so
        `wf()` is an explicit pre- and postcondition. P1.6 folds it into the propagator
        invariant.
      - Checked: `cargo verus verify` with the local build and the pinned release (spec 62,
        solver 24, 0 errors), build, `clippy --tests -D warnings`, rustdoc, fmt, unit
        tests, and the release regression suite.
      - **Benchmark** (Verus suite, 3763 files, `--arithmetic internalincremental`, 16 jobs,
        10 s timeout), committed baseline vs P1.4: identical per-file results (3118 unsat,
        24 unknown, 620 timeout, 1 error), wall time 452.9 s vs 452.8 s. Neutral.
      - **For P1.8:** the ghost `db` must satisfy `db_includes(db, added(s) + q.queued())`.
        `lemma_db_includes_implies` and `lemma_prop_unsat_weaken` then give
        `prop_unsat(db)` for `theorem_top_level_unsat`.
- [x] P1.5 Specs for the collections used by verified code (2026-11-11; trust items
      T-L1 and T-L2 approved by the user 2026-11-11). `src/verified/collections_spec.rs`:
      - **BTree** (`DeterministicHashMap`/`Set`): vstd's `std_specs::btree` applies as-is.
        The keys Sundance uses (`u32`, `u64`, `i32`) obey `key_obeys_cmp_spec` by vstd's
        own axioms.
      - **FxHash** (`FastDeterministicHashMap`/`Set`, `CNFCache.var_map`,
        `var_map_reverse`, `nnf_cache`): vstd's `std_specs::hash` is generic in the
        hasher, but it needs `builds_valid_hashers::<S>()`. The new trusted axiom T-L1
        states it for `BuildHasherDefault<FxHasher>`. Primitive keys get
        `obeys_key_model` from vstd. Maps keyed by `Term` would also need
        `obeys_key_model::<Term>()`, but none is on the verified path (all are keyed by
        `uid`), so that is not assumed.
      - **bimap** (`SolverState::id_map`): `IdMap` is opaque. `id_map_view` is an injective
        `Map<u64, u32>` (T-L2). The trusted `#[inline(always)]` wrappers `id_map_new`,
        `id_map_insert` (relational spec `bimap_inserted`), `id_map_get_by_left` and
        `id_map_get_by_right` return copies; Sundance already `.copied()`s. They cover
        every method Sundance calls (`insert`, `get_by_left`). Call sites switch to the
        wrappers when they move into verified code (P1.6, P2.4).
      - `group_collections_axioms` bundles T-L1 and T-L2. Use it with vstd's
        `group_hash_axioms` and `group_btree_axioms`.
      - **Smoke tests** (`src/verified/collections_check.rs`, Verus only): verified exec
        code inserts into and looks up each collection at Sundance's concrete types,
        including bimap overwrite and injectivity. A temporary check confirmed that the
        new axioms do not prove `false`.
      - No solver exec code changed, so no benchmark was needed. Checked with both Verus
        builds (solver 29, 0 errors), clippy, rustdoc, fmt, and the unit tests.
- [x] P1.6 Ghost state plumbing (2026-11-11).
      - **Design change: `lits` is tied to the cache semantically, not as a mirror.**
        `var_map_reverse` (and `var_map`) entries are overwritten with *equivalent* terms:
        `preprocess.rs` re-points the literal of `NNF(t)` to `t`, and `make_eq` reuses the
        literal of `(= b a)` for `(= a b)`. A literal can also be negative: `(not t)` shares
        `t`'s variable. The ghost `lits` must only grow (`lits_extend`). So the invariant
        is: every entry `uid(t) ↔ l` in either map satisfies
        `lit_denotes(sig, lits, l, view(vsig, t))` (`verification/spec/src/denote.rs`).
        `view` and `eval` read only the datatype part of the signature, so this survives
        Skolem extension (`lemma_denotes_extend`).
      - **Verified `CNFCache`** (`src/verified/cnf_cache.rs`, moved from `cnf.rs`).
        `var_map`, `var_map_reverse` and `next_var` are private. Ghost fields: `lits`, `sig`,
        `vsig`. `inv()` covers: the variables are exactly `1..next_var`; `lits_wf`; every
        map entry is a mapped literal that denotes its term. Verified operations:
        - `new_var(t)`: it now takes the term the variable stands for, which only
          determines the ghost entry;
        - `insert`, `lookup`, `lookup_uid`, `reverse`, `new_var_for_term`, and `next_var`;
        - `eq_lit`, the lookup half of `make_eq`, including the symmetric reuse;
        - ghost-only `set_sigs` (replaced in P1.8 by the constructor `new_for(ctx)`) and
          `extend_sig`, which P3.3 turned into a real operation (it also moves `vsig` and drops
          the NNF cache);
        - `lemma_lit_ok`: a literal that denotes something is accepted by
          `ClauseQueue::push`.

        All call sites in `cnf.rs`, `solver_state.rs`, `preprocess.rs`,
        `cadical_propagator.rs`, `datatypes/axioms.rs` and `main.rs` now use this API.
      - **Global invariant** (`src/verified/ghost.rs`, ghost-only; folded into
        `src/verified/glue.rs` by P1.8).
        `glue_inv(g, ctx, cache, q, s)` = `solver_inv(sig0, F, {cache.sig, cache.lits,
        added(s) + q.queued()})` ∧ `cache.inv()` ∧ `q.wf()` ∧
        `names_interned(cache.sig, interned(ctx))`. Step lemmas, all proved:
        - `lemma_glue_init`;
        - `lemma_glue_cache_step` (cache bookkeeping and `Context` allocation);
        - `lemma_glue_add_clause` (direct clause, valid or entailed; uses
          `lemma_db_sound_sub` to reorder `added ++ queued`);
        - `lemma_glue_push` (the theory-lemma choke point, which needs `valid_clause`);
        - `lemma_glue_same_db` (`next_lit`, `solve`);
        - `theorem_glue_unsat` (the `unsat` exit).
      - **`sync_new_vars`** only observes variables and registers them with the proof
        tracer. It adds no clauses, so it has no soundness obligation. Every variable below
        `next_var` is in `lits` by `inv()`.
      - **Obligations left at unverified call sites.** These are recorded as preconditions
        that are not yet checked:
        - Tseitin `new_var` / `insert` (`wf_formula` of the term; the literal of `(not t)`
          denotes it): P2.2.
        - `preprocess.rs` re-pointing `NNF(t)`'s literal to `t`: P2.1 / P2.3.
        - `make_eq`'s `true`/`false` shortcuts: the lemmas
          `lemma_denotes_eq_true`/`_false`/`lemma_denotes_const_eq_true` are proved, but
          applying them needs `id_map` / `terms_list` facts (P2.4: done, `make_eq` is verified).
        - Calling `set_sigs` at start-up: P1.8 (done, as `CNFCache::new_for`).
      - New trusted item: `term_clone` (T-Y4, a cloned handle is the same handle).
        `too_many_vars` reuses T-P1.
      - Checked with both Verus builds (spec 71, solver 51, 0 errors), clippy, rustdoc, fmt,
        the unit tests, and the release regression suite (2/2).
      - **Benchmark** (Verus suite, same setup as P1.4): identical per-file results (3118
        unsat, 24 unknown, 620 timeout, 1 error), wall time 453.5 s vs 452.8 s. Neutral.
- [x] P1.7 Verus-friendly ownership on the verified path (2026-11-11).
      - The propagator's `clause_queue: RefCell<ClauseQueue>` is now a plain owned field,
        `glue: Glue` (P1.8), which owns the `ClauseQueue`. `queue_theory_clause` takes
        `&mut self`; `queue_external_clause` is gone (`apply_instances` pushes through the
        glue directly). No `RefCell` or `Rc` remains on the verified path.
      - `Rc<RefCell<SMTProofTracer>>` stays, but it is **off the verified path**: the proof
        tracer is called next to the verified calls (to record the proof step and register
        the clause), never from verified code, and it never adds clauses (T-C1). Removing it
        would mean reworking how CaDiCaL holds the tracer (`connect_proof_tracer1` keeps a
        raw pointer), which verification does not need.
      - **Benchmark** (Verus suite, same setup as P1.4; P1.7 and P1.8 measured together):
        see P1.8.
- [x] P1.8 End-to-end skeleton (2026-11-11). The `unsat` exit of
      `cdcl_decision_procedure` now goes through verified code, and every clause that
      reaches CaDiCaL passes a verified choke point.
      - **`src/verified/glue.rs`** (verified, exec) replaces the ghost-only `ghost.rs`.
        `Glue` owns the external-clause queue and the ghost state: the fixed `sig0`, `F`,
        and snapshots of `sig`, `lits`, the interned strings, and `base` (= `added(s)`).
        `inv()` is `solver_inv(sig0, F, {sig, lits, base + queued})` ∧ `queue.wf()` ∧
        `names_interned`. `tracks(cache)` says the cache has only grown since the last
        call (`cache.inv()`, same `sig`, `lits_extend`); every method that takes the cache
        first refreshes the `lits` snapshot (`lemma_extend_lits`). Methods:
        - `new(ctx, cache, assertions)`: requires `input_ok(ctx, assertions)`,
          `ctx_sig(ctx) == input_sig()` (T-Y4) and `cache.sig() == ctx_sig(ctx)`; ensures `inv()`, `sig0 = ctx_sig(ctx)` and
          `F = view_all(sig0, assertions)`.
        - `add_input_clause`, `add_side_clause`: wrap `cadical_spec::add_clause` and extend
          `base` (`lemma_add_entailed`/`lemma_add_valid`, then reorder `base ++ queued`).
        - `push_valid` (no admit: requires `valid_clause`), and the admitted choke points
          `push_theory`, `push_instance`, `push_skolem`: wrap `ClauseQueue::push`.
          `lits_ok` comes from `clause_mapped` and `cache.inv()`
          (`CNFCache::lemma_mapped_lit_ok`).
        - `next_lit`, `is_empty`, `next_len`, `pending`: delivery, no ghost change.
        - `unsat(s)`: `cadical_spec::cadical_unsat` + `theorem_top_level_unsat`; ensures
          `r ⇒ unsat_sound(sig0, F, Unsat)`.
      - **Wiring.** `SolverState::new` builds the cache with `CNFCache::new_for(&context)`
        (ghost `sig`/`vsig` = `ctx_sig`). `main` passes the expanded assertions to
        `cdcl_decision_procedure`, which creates CaDiCaL with `cadical_spec::new` and the
        `Glue` with `Glue::new`, adds the input CNF and the side constraints through the
        glue, and answers `UNSATISFIABLE` only if `glue.unsat(cadical)` returns `true`.
        The propagator queues theory lemmas, instances and Skolem clauses through the glue,
        and `cb_add_external_clause_lit` is `glue.next_lit()`.
      - **The resulting claim** (CaDiCaL backend): if `main` prints `unsat`, then
        `¬satisfiable(ctx_sig(ctx), view_all(ctx_sig(ctx), assertions))`, assuming
        the trusted items of §2.1 and the shim obligations S1–S18 below (no admit remains
        since P7.4).
      - **Admits** (the progress metric: **5 choke points, 6 `assume`s** when P1.8 landed; **4
        and 4** after P3.3; **1 and 1** after P6.1; **0 and 0** after P7.4), all in
        `glue.rs`, tagged `ADMIT (A…)`. Proving a producer means switching its call site
        to `push_valid` (or a `Skolem` analogue), which removes the admit for that site.

        | ID | Choke point | Assumed | Call sites | Discharged by |
        |---|---|---|---|---|
        | ~~A1~~ | ~~`add_input_clause`~~ | — | discharged by P2.1/P2.2 (2026-11-12): `Glue::encode_input` | — |
        | ~~A2~~ | ~~`add_buffered`, `push_buffered`, `push_skolem_batch`~~ | — | discharged by P6.1 (2026-11-23): the datatype axioms among the side constraints are proved (`dt_axioms.rs`), so every side buffer is proved (`side_post`); what remains is the call-site obligations S11 and S12 | — |
        | ~~A3~~ | ~~`push_theory`~~ | — | discharged by P7.1–P7.4 (2026-11-30): the partial-trail and final arithmetic conflicts are proved (`ArithTranslator::lemma_conflict_valid`) and queued with `Glue::push_proved`; `push_theory` and its `assume` are deleted. The conflicts of the arithmetic backends outside the verified configuration go through `Glue::push_unverified`, which requires `false` (S16) | — |
        | ~~A4~~ | ~~`push_instance`~~ | — | discharged by P3.1/P3.2 (2026-11-13): `Glue::push_buffered` of the verified `instance_clauses`; what remains is the call-site obligation `inst_pre` (P3.2) | — |

      - **Shim obligations.** Preconditions of verified functions at unverified call sites.
        Verus does not check them; each is discharged by an argument over the code
        structure, which is reviewed:
        - **S1** `input_ok(ctx, assertions)` at `Glue::new`: the theorem's hypothesis
          (T-F1, T-F2, T-Y6, T-Y7, T-Y9).
        - **S2** `Glue::inv()` at every `Glue` method: the fields are private, and every
          constructor and `&mut` method ensures it. The same encapsulation argument gives
          `Instance::wf()` and `InstanceTerms::wf()` (P3.2) and `Skolemization::wf()` /
          `SkolemBatch::wf()` (P3.3): private fields, built only by `Instance::new` /
          `instance_clauses` / `Skolemization::new` / `skolem_clauses`, never mutated. And
          `ProofForest::inv()` (P4.1): its fields are private, it is built by `ProofForest::new`
          (in `Egraph::new`), every `&mut` method ensures `grows_to` (which includes `inv()`), and
          the only code outside `verus!` in `proof_forest.rs` is the read-only `absorbed_since`.
          And `EufConflict::wf()` (P4.3): its fields are private, it is built only by the
          verified constructors of `conflict.rs`, and nothing mutates it (the code outside
          `verus!` there is its `Debug`). (P7.5: `SkolemBatch` has four `pub` fields,
          `quantifier`, `quantifier_lit`, `nnf_lit` and `skolem_lit`, which `wf()` does not
          mention; the clauses come from its private fields, and no batch is bound mutably.)
          **Since 2026-12-18, machine-checked for two types** (approved by the user 2026-12-19): `ClauseBuf` and `SkolemBatch`
          have `wf()` as a Verus type invariant, so Verus checks it wherever verified code
          receives one (`use_type_invariant`), and the encapsulation argument is no longer
          needed for them. `Instance`, `InstanceTerms`, `Skolemization`, `EufConflict` and
          `ProofForest` still rest on encapsulation, as above. `Glue::inv()` is
          machine-checked on Sunstone during `solve` (the shell's type invariant, §5 item 3);
          before `solve` (`main`, `cdcl.rs`), and on CaDiCaL and MiniSat throughout, it rests on
          encapsulation, as above.
        - **S3** `tracks(cache)` and `cache.sig() == input_sig()` (the T-Y4 signature anchor; and, since P2.4, the term
          table's `inv()` at `make_eq` / `get_term_from_lit`: its fields are private, it is built
          by `TermTable::new`, and every `&mut` method ensures `grows_to`): the cache passed is
          always `solver_state.cnf_cache` (for `Glue::side_constraints`, P2.3, the `SolverState`
          itself, and the hooks inside it state the growth explicitly, T-S2); it is built by `new_for(ctx)`, its fields are
          private, every `&mut` method keeps `sig()` and ensures `lits_extend` (which is
          transitive); the only caller of `extend_sig` is `skolem_clauses`, which moves the glue's
          signature in the same step (`Glue::push_skolem_batch`). The `Context` declares nothing
          after typechecking (T-Y6). Since P3.3, `Glue::encode_input`, `Glue::side_constraints`
          and `Glue::add_buffered` additionally need `sig() == sig0()`: they run from `main` and
          `cdcl.rs` before `solve()`, hence before any Skolemization. Since P3.2 the same argument covers the instance buffers:
          `process_deferred_instantiations` creates each one with `ClauseBuf::new` from the
          solver's cache right before `instance_clauses` writes it, and `apply_instances`
          pushes it (`Glue::push_buffered`) with that same, only grown, cache.
          (P7.5: `SolverState::cnf_cache` is a `pub` field, unlike `terms`; nothing assigns,
          swaps or replaces it after `SolverState::new`.)
          **On Sunstone (since 2026-12-18), the push side is not needed** (approved by the user
          2026-12-19): during `solve`, the
          shell pushes every request itself, from verified code, after checking at run time its
          signature anchor against the glue's (`SigAnchor::same`) and each literal's description
          against the shell's literal mirror. That proves the signature equalities and the
          `tracks` facts of `push_buffered`, `push_proved` and `push_skolem_batch` (the T-Y4
          anchor). What stays in every configuration: the producer side (the preconditions of
          `ClauseBuf::new`, `instance_clauses`, `skolem_clauses` and the other producers on the
          solver's cache, which the argument above discharges), and the calls before `solve`
          (`Glue::encode_input`, `Glue::side_constraints`, and the `tracks(cache)` and
          `sig() == sig0()` that `solve_sunstone` and `Glue::add_buffered_cadical` require).
        - **S4** (the `cadical` configuration only, approved by the user 2026-12-19; on Sunstone, `solve_sunstone` proves
          `clauses() == base()` itself, from S19's starting state) `added(s) == base()` at
          `add_buffered_cadical` and `unsat_cadical`: `s` is the one CaDiCaL instance, created by `cadical_spec::new` (`added = []`); only `Glue`
          calls `cadical_spec::add_clause`; `solve()` keeps `added` (T-C1). `unsat` passes
          the queue of the connected propagator (T-C1). The other `&mut` calls on the solver
          (`set("elevate")`, `connect_proof_tracer1`, `connect_terminator`,
          `connect_external_propagator`, and `add_observed_var` through the propagator's pointer)
          add no clause, which T-C1's "no other channel" covers.

        - **S5** `names_interned(cache.sig(), sk.strs())` at `skolem_clauses` (P3.3): every
          symbol of the current signature is the view of a string that was already interned when
          `sk` drew its Skolem names. The signature holds `sig0`'s symbols, which are interned
          from the start (`input_ok`), plus the constants of *earlier* Skolemizations; and
          Skolemizations are materialized in the order they were created (`VecDeque`:
          `push_back` in `instantiate_quantifiers`, `pop_front` in `materialize_next`, and a
          matching round is fully drained before the next one starts), so those names were drawn,
          and hence interned (T-Y9), before `sk`'s. The remaining preconditions of
          `Glue::push_skolem_batch` (`cache.sig() == batch.sig2()`, the `lits` extensions, and
          `sig() == batch.sig_before()`) are the S3 argument for a batch: `apply_instances` pushes
          the batch with the same, only grown, cache that `skolem_clauses` just extended.
        - **S6** (P4.2) Term registration and the e-graph. (a) `TermTable::map_id(t, eid)`
          requires that `t`'s uid has no e-graph id and that `eid` is mapped to no uid, so that
          the id map only grows. Its callers (`insert_predecessor`, `build_pattern_tree`) check
          `egraph_id(uid)` first and pass the id the e-graph just allocated (`register_term`,
          `register_constant`, `register_opaque` all take `Egraph::next_id`, which only
          increases; every mapped id came from it, the Boolean constants' included). In
          `insert_predecessor` the recursion over the subterms runs between the check and
          `map_id`; it cannot map `t`'s uid, because the subterms are smaller and
          `build_pattern_tree` maps only 0-ary terms.
          (b) `slots_link(forest.slots(), terms, vsig)` (`euf.rs`): every e-graph slot that holds
          an application of a congruence operator (`App`, `=`, `ite`) stands for a term whose
          arguments are the terms of its argument ids, in order, and two such slots with the
          same operator and arity stand for terms with the same head. It is the precondition of
          the `euf.rs` lemmas, which the conflict producers (P4.3–P4.5) cite. Argument: a
          slot with a congruence operator is written only by `insert_predecessor`, as
          `register_term(extract_op(t), ids)` where `ids` are the ids that the recursive calls
          return for `get_subterms(t)` (for `App`, `=`, `ite`: the arguments in order, the
          same terms whose views `view` takes as arguments), each of which stands for its
          subterm (a fresh mapping, or the existing id of a registered uid), followed by
          `map_id(t, id)`; `build_pattern_tree` registers only 0-ary applications. The same
          operator key means the same identifier (`identifier_key` is injective: the name, or
          the name, a `|` that no symbol name contains, and the `Debug` form of all indices),
          and `view`'s head (`ident_sym`, `qid_arith`) is a function of the identifier;
          overloading (parametric datatypes, `as` annotations) is outside the verified
          fragment. A slot never changes once written (`ProofForest::grows_to`), and by (a) an
          id never changes its term. The call-site precondition of `explanation_lits` (each
          pair's ids stand for terms, of one sort: `eq_ok`, as for `make_eq`) rests on the same
          argument and on e-graph classes being sort-homogeneous (the P2.4 `eq_ok` obligation).
          The same goes for `conflict_clause` (P4.3): `pairs_ok` for the pairs of the
          explanation, and `pair_ok(a, b)` for a conflict that ends with the equation of its
          pair (`Tail::Eq`, from the `Disequality` branch of `process_assignment`: the two sides
          of an `=`, both registered). Since P4.5 also at the Nelson–Oppen probe
          (`cb_check_found_model`): a probe merges two terms of one value class of the
          arithmetic model, both `Int` (`Real` is outside the fragment), so the probe edge keeps
          the classes sort-homogeneous; the conflict's slots and claims are the e-graph's own,
          and `slots_link` and `claims_ok` do not depend on the probe levels it backtracks.
          Since P6.3 also at the occurs check (`dt_occurs::occurs_clause`): each `Link` is built
          by `Egraph::explain_link` from the e-graph's own forest (`link_of`, which records
          `f.slots()`), right before the call, with no registration in between, so
          `slots_link` is the same invariant; the pairs of an explanation are pairs of one class,
          so `pairs_ok` is the P2.4 `eq_ok` argument, as for `conflict_clause`.
          (c) (P4.3; reviewed and approved by the user 2026-11-17) The constant half of `slots_link`: an `Op::Constant` slot stands for an
          integer or Boolean literal, and two distinct ids of constants stand for different
          literals. It is what makes a constant clash (`Tail::Clash`) a valid clause. Argument:
          `Op::Constant` slots are written only by `register_constant`, which always takes a
          fresh id, in `SolverState::new` for `true` / `false` (which `TermTable::new` maps to the
          uids of `Context::bool(true)` / `Context::bool(false)`, T-Y3) and in
          `insert_predecessor` / `build_pattern_tree` for a term with `Constant` repr whose uid has
          no e-graph id yet, followed by `map_id`. So distinct constant ids stand for distinct
          uids (the id map is injective, T-L2, and only grows, (a)), hence distinct terms (T-Y4).
          In the fragment a constant is a numeral or a Boolean (`in_fragment`), whose view is an
          `IntLit` / `BoolLit`. Two distinct constant terms have different values: every
          constant carries its sort as annotation (yaspar's `typed_constant` builds
          `Constant(c, Some(sort))`, and so do Sundance's allocators `Context::bool` and
          `mk_zero`; sorts are hash-consed), so constants with the same value are the same term,
          and different numerals have different `ubig_val`s (T-D1). (A constant built without
          its annotation would be a second term, and a second id, with the same value, and its
          clash with the annotated one a wrong `unsat`.)
        - **S7** (P4.3; reviewed and approved by the user 2026-11-17) The e-graph's disequality claims are true: every claim `(l, a, b)` in
          `ProofForest::claims` satisfies `diseq_ok` (the literal `l` implies that the terms of
          `a` and `b` differ, in every interpretation; `claims_ok`, the precondition of
          `euf::conflict_clause`). Claims are recorded only by `note_diseq` (in
          `conflict::diseq_conflict`) and `ProofForest::add_disequality`, both reached only from
          `Egraph::assert_disequal_from(t1, t2, lit, _)` with its own arguments, which is called
          (i) by `Egraph::assert_disequal`, only from the `Disequality` branch of
          `process_assignment`, with `lit` the assigned literal and `t1`, `t2` the e-graph ids
          of the two sides of the `=`: `get_term_from_lit(|lit|)` (verified `term_of_lit`)
          stands for `|lit|`, and `find_if_eq_diseq` gives `Disequality` only for `(= l r)` with
          `lit < 0` or `(not (= l r))` with `lit > 0`, so `lit` stands for `¬(= l r)`; and
          `to_egraph_id(uid(l))` is an id whose term is `l` (the term table's `inv()` and T-Y4);
          (ii) by `Egraph::assert_distinct(ids, lit)`, only from the `Distinct` branch, for each
          pair `i < j`: `lit > 0` stands for `(distinct t₁ … tₙ)`, whose value is
          `pairwise_distinct` of the arguments' values, and `ids[k]` stands for `tₖ`. In both
          cases `lit` is a mapped literal (≠ 0, ≠ `INT_MIN`). A claim, once true, stays true as
          the cache and the term table grow (`lemma_claims_ok_grow`), and backtracking does not
          matter (validity does not depend on the trail). It becomes a checked obligation if the
          classification in `process_assignment` is verified.
        - **S8** (P5.2) The arithmetic translator (`verified/translation.rs`). (a)
          `ArithTranslator::inv()` at every verified method: the fields are private to that file,
          `ArithTranslator::new` establishes it, every verified `&mut` method ensures it, and the
          code outside `verus!` there (`with_backend`, `drain_merges`, `check`,
          `translate_result`, the debug check, `check_partial_trail`, `is_exact`) only reads the
          maps, calls the backend, or calls the verified methods. (b) `tracks(ss)` at
          `on_literal`, `push_merges`, `register_model_var`, `check_backend` (from `check`) and
          `check_partial` (from `check_partial_trail`), and the cache and term table invariants
          at `with_lira`: `ss` is always the propagator's `solver_state`, the one `cdcl.rs`
          passes to `with_lira` (`with_backend` outside the verified configuration), whose cache and term table only grow (S3). A Skolemization extends the
          signature, which `tracks` allows (`sig_extends`). (c) `on_literal(lit)`: `lit ≠ 0`
          and `lit ≠ i32::MIN`: it is a literal CaDiCaL assigned (`notify_assignment`), so a
          non-zero literal of an allocated variable, and variables stay below `i32::MAX`
          (`too_many_vars`). (d) `push_merges`: every merge `(a, b)` is a pair of e-graph ids that
          stand for terms of one sort (`eq_ok`, as for `make_eq`). `drain_merges` passes the
          e-graph's `arithmetic_merge_queue`, whose pairs are written only by `union_to_eclass`
          (the two roots of a union, one of them an `Int` class) and `mark_arithmetic` (a class
          root and a member just marked `Int`). Both ids are registered terms, and they are in
          one class, which is sort-homogeneous (the P2.4 `eq_ok` argument, S6).
        - **S9** (P5.4, extended by P5.5 and P5.7) The simplex basis (`verified/basis.rs`). (a)
          `Basis::inv()` at every verified method: the fields are private to that file,
          `Basis::from_eqs` establishes it for the sparse tableau (the incremental backend's
          seed), and every `&mut` method keeps it; `LRASolver` reaches the rows, the variable
          records (values, bounds, owners), the bounds' reasons and trail, and the assignment
          only through these methods and the read-only accessors (`tableau()`, `basic()`,
          `non_basic()`, `variables()`, `last_conflict()`, `bound_lit()`, `snapshot()`,
          `row_value()`, `branch_depth()`, `num_forms()`). (P5.7: `NormRel` and
          `Refutation` need no such argument: their invariants are Verus type invariants,
          checked wherever one is built.) (b)
          `Basis::restore`: `LRASolver::try_unit_cube_test` restores (`restore_tableau`) only the
          `Snapshot` it took at its start, of the same solver, and in between only asserts
          bounds (`assert_untracked`), pivots (`pivot_and_update`) and records conflicts
          (`conflict_at_root`), which keep the variables and definitions; every exit restores
          first and only then backtracks. It adds no relation or variable. So the variables and definitions of the snapshot are a
          prefix of the current ones. (Nothing is assumed about the assignment after a restore:
          the basis marks it stale until `backtrack` recomputes it, and a conflict in between
          is an error.)
        - **S10** (P5.9) The trichotomy pair (`trichotomy::trichotomy_clause`, from
          `nelsonoppen::nelson_oppen_trichotomy` in `emit_trichotomy_for_pair`). `ss_ok` and the
          term table's `inv()`: the propagator's `solver_state`, as in S3 (its `Context` declares
          nothing after typechecking, and the cache's viewing signature only adds Skolem
          constants to it). `tri_ok(x, y)`: both uids are stored terms and both are closed terms
          of the fragment (`closed_term`: in the fragment, well-sorted). The uids are two terms of
          one value class of the arithmetic model (`arith_violations` and `probe_pair_uids` in
          `cb_check_found_model`), i.e. `var_to_solver_uid` of model variables, which
          `ArithTranslator::check` registers for `solver_state.arithmetic_terms`: registered
          terms whose sort is `Int` (`register_arithmetic_and_quantifier`). Every registered term
          is a subterm of an input assertion (in the fragment and well-sorted, T-F1 and the
          typechecker), or a term the solver built from closed terms (NNFs, side-constraint and
          axiom terms, instances, Skolem constants, trichotomy atoms, the equations `make_eq`
          builds), as in S6. That the two
          terms are `Int`s is *not* assumed: it is checked (`term_sort`, T-Y7).
        - **S11** (P6.1) `lazy_dt` at `Glue::side_constraints`, `instance_side` and
          `skolem_clauses` (and so at the verified `side::side_constraints`). `main` passes
          `args.lazy_dt`, and the quantifier code passes `SolverState::lazy_dt`, which
          `SolverState::new` sets from `args.lazy_dt`. `--lazy-dt` is a clap `bool` flag
          (clap's default action for a `bool`, `SetTrue`) with `default_value_t = true`, so it is always `true`: passing
          the flag sets it to `true`, it takes no value, and there is no negated form, so it cannot
          be set to `false`. Without it, the eager `(=> ((_ is C) t) (= t (C (sel_1 t) …)))` axioms
          (`ss_eager_ctor_selectors`, unverified, `requires false`) would be added. (P7.6: under
          `--verified-fragment`, `Args::reject_outside_verified_configuration` also rejects
          `lazy_dt == false` at run time, should clap ever allow it.)
        - **S12** (P6.1) `b.proved()[j]` at `Glue::push_buffered` (`apply_instances`). The
          buffer of a `QuantifierInstance::Instantiation` is built only in
          `process_deferred_instantiations`: `ClauseBuf::new`, then `instance_clauses` (ensures
          `proved_from` of what it appends) and `instance_side` (`side_post`, the same), so every
          clause is proved. The one exception is the `--ddsmt` branch (`extend_unproved` of
          `check_for_function_bool`), outside the verified configuration (P7.6: `--ddsmt` is an
          error under `--verified-fragment`; `main` used to pass `args.ddsmt` to
          `Glue::side_constraints`, which requires `!ddsmt`, unchecked). `ClauseBuf`'s fields
          are private, and nothing else writes the buffer before it is pushed.
        - **S13** (P6.2) The lazy datatype lemmas (`dt_lazy.rs`) read their terms back from the
          solver: `tester_exclusion` and `ctor_selector_axiom` take the tester term of the
          literal just assigned (`process_assignment`: `get_term_from_lit`, i.e. the verified
          `term_of_lit`, which reads the term table), and `deferred_split` the stored term of a
          `term_constructors` key (`stored_closed`). The obligation is that this term is a
          closed term of the fragment (`closed_term`: in the fragment, well-sorted). It is the
          argument of S10: a term that has an e-graph id, a literal or a model variable is
          registered only by `insert_predecessor` (and `build_pattern_tree`, for 0-ary terms), on
          the NNF of an input assertion, of a side-constraint or axiom term, of an instance or a
          Skolemization, a trichotomy atom or a `make_eq` equation, all closed terms of the
          fragment, or their subterms. Quantifiers are registered opaquely: the body of a
          quantifier, which may contain a bound variable, is stored (`Uninitialized`, by
          `register_arithmetic_and_quantifier`), but none of its subterms is, and the body gets
          no e-graph id, literal or model variable and is never a `term_constructors` key (P7.5
          correction: the keys are closed datatype terms, from `ss_note_constructor`, whose
          precondition is `closed_term`, and from the argument of an assigned tester, and a body
          is a `Bool`; `deferred_split` also skips `Uninitialized` entries). So the argument goes
          by where the uid comes from, not by "every stored term is closed". The rest is checked, not assumed: the term is a tester `((_ is C) x)` (one
          symbol index, one argument), `x`'s sort is a declared datatype with constructor `C`
          (`ss_datatype_dec`, T-S3), and for the exclusion the earlier tester (from
          `term_constructors`) is a tester of the same `x` with a different constructor. The
          other preconditions are S3 (`glue.tracks`, `ss_ok`) and, for
          `ctor_selector_axiom`, S11 (`lazy_dt`, the `if lazy_dt` branch) and `!ddsmt`
          (outside the verified configuration). The buffers are pushed (`Glue::push_proved`,
          after `euf::dedup_proved` for the `process_assignment` lemmas) with the same, only
          grown, cache, as in S3. Since P6.3 also for the occurs check (`eid_closed`): the term
          of each cycle edge's parent, an e-graph id of a `term_constructors` key, is a stored
          term (the same argument). The rest is checked: that the child is a field of the
          parent, the tester's shape, and the declaration of the parent's sort.
        - **S14** (P7.2) The backend's forms (`verified/lira_forms.rs`). `Forms::inv()` at every
          verified method: the fields are private to that file, `Forms::new` establishes it, and
          every `&mut` method (`register`, `relation`, `fresh_slack`) keeps it, on every exit;
          `LiraIncrementalState` (`verified/lira_state.rs`, since P7.4) reaches the forms only through these methods and the
          read-only `form` / `is_exact` (the model path). The caches (`Caches`) are opaque and
          claim nothing: a variable they return is checked against the allocator's record.
          Nothing else is assumed here; what P7.4 must add is that the backend's calls *are*
          these: that `relation`'s result is the relation `prepare` receives for the same literal,
          and that the translator's registrations and pushes reach `register` / `relation`
          unchanged (today through the opaque `dyn IncrementalArithSolver`). Since P7.3 also
          `rows_ok` at `register` / `relation`: `lira.rs` passes a new, empty `Vec` each time.
          A `QuotRow`'s fields are private to that file; it is built only by `Forms::quotient`
          and never mutated (`lira.rs` keeps it in a `PermanentRow` and reads it through
          `slack`, `terms` and `bound_rels`). What P7.4 must add for the permanent relations:
          every permanent bound the basis receives is one of `bound_rels` of a row of the same
          `Forms` (`Basis::perms() ⊆ Forms::perms()`). (P7.4: both are now verified, not
          assumed: the translator reaches the forms through `LiraIncrementalState`'s verified
          methods, and `LiraIncrementalState::inv` includes `Basis::perms() ⊆ Forms::perms()`. What
          remains of S14 is its first half: `Forms::inv()` by encapsulation, now with
          `LiraIncrementalState` as the only owner. The `rows_ok` call sites and `PermanentRow`
          moved with it into `verified/lira_state.rs`, so they are verified code, no longer
          obligations; the mentions of `lira.rs` above are historical.)
        - **S15** (P7.4) The simplex solver hooks (T-A2) and the backend's invariant
          (`LiraIncrementalState::inv()`, `verified/lira_state.rs`). (a) `inv()` at every verified
          method: the fields are private to that file, `with_config` establishes it, and every
          `&mut` method keeps it, on every exit; `lira.rs` reaches the state only through these
          methods and the read-only `model_buckets` / `is_exact` (and the unit tests through
          `#[cfg(test)]` accessors). The translator owns the state (`Backend::Lira`), built by
          `ArithTranslator::with_lira`, and reaches it only through the verified backend
          wrappers. (b) What T-A2 claims of the basis: `Basis`'s fields are private to
          `basis.rs`; outside tests, `Basis::assert_rel` is called only by
          `verified/lira_state.rs`, `Basis::add_row` only by `LRASolver::add_relation` (wrapped by
          `lra_add_relation`) and `Basis::from_eqs` only by the constructors (`LRASolver::from_eqs`,
          for the from-scratch front end, and `LiraIncrementalState::with_config`); every other
          `&mut` method of `Basis` ensures `inv()`, the same definitions and `claims_kept`
          (Verus-checked); `LIRASolver::solve` and `LRASolver::solve` reach the basis only through
          those (grep: `LRASolver::assert_rel` and `LRASolver::explain_conflict` are
          `#[cfg(test)]`). Their preconditions at the unverified call sites are the S9
          encapsulation argument. (c) `lra_index` and `lra_level` promise nothing; a wrong index is
          an error of `Basis::assert_rel` (`stands_for`) or `Basis::explain` (the hints are
          checked), not a wrong bound.
        - **S16** (P7.4) `Glue::push_unverified` requires `false`. Its only caller,
          `queue_unverified_clause`, is reached only with an arithmetic backend outside the
          verified configuration: the eager path of `cb_check_found_model` (`self.arith` is
          `None`: `--arithmetic internal`, `z3` or `none`) and `Backend::Other` (the Z3
          incremental backend, `--arithmetic z3incremental`, only with the `z3-solver` feature).
          With the default `--arithmetic internalincremental`, `cdcl.rs` builds the translator with
          `ArithTranslator::with_lira`, whose conflicts are `PartialOutcome::Proved` /
          `CheckOutcome::Proved`: its other outcomes are built only by the four `external_body`
          constructors `lira_sat`, `arith_unknown`, `partial_sat` and `partial_unchanged`
          (`translation.rs`), which claim nothing and build `Sat`, `Unknown`, `Sat` and
          `Unchanged`, never an `Unsat` that would reach `queue_unverified_clause` (checked by
          review, P7.5). Since P7.6 the other values of `--arithmetic` are an error under
          `--verified-fragment` (`Args::reject_outside_verified_configuration`, before the input
          is read), so with it the only remaining argument is that `main` passes `args.arithmetic`
          to `cdcl_decision_procedure` unchanged.
        - **S17** (P7.5; the call-site obligation `inst_pre` of P3.2, not listed here before)
          `inst_pre(vsig, q, s)` at `Instance::new`, from `instantiate_quantifiers`
          (`quantifiers/quantifier.rs`). (a) `q` is a registered quantifier
          (`solver_state.quantifiers`, pushed only by `register_arithmetic_and_quantifier`, on a
          term `insert_predecessor` registers): a closed formula of the fragment, well-sorted
          (`fwf`), by the argument of S13 (a quantifier body is registered opaquely, so a nested
          quantifier is registered only once an instance or Skolemization has made it closed).
          Its body is capture-free (`no_capture`, T-Y8): every binder of a typechecked or
          substituted term has its own `LocalId` (`new_local`; yaspar rejects a repeated binder
          name, "duplicated local identifier"). (b) `inst_ok`: the substitution's domain is the
          binders of `q` that occur in its body (`bound_in_body`), so it lies within the binders
          and, `q` being closed, covers the body's free variables; every one of them is matched;
          and each matched term has its binder's sort (`get_sort` against the binder's sort: T-Y7,
          for a closed well-sorted term of the fragment). The last two are checked at run time
          since P7.5, and a match that fails them is skipped: before, a pattern that does not
          mention a bound variable left it free in the instance, and a pattern under a
          polymorphic head (`=`, `distinct`, `ite`) matched terms of any sort, so that
          `(forall ((x U) (y U)) (! (=> (= x y) (= x c)) :pattern ((= x y))))` was instantiated
          with `Int` equations and gave a wrong `unsat`
          (`edge_cases_quantifiers/ill_sorted_equality_pattern.smt2`). The matched terms are
          terms of e-graph ids, which only closed terms of the fragment get (S13; a bound variable
          in a pattern is a pattern variable, `build_pattern_tree`, and gets no id), so they are
          closed and in the fragment.
        - **S18** (P7.5; the call-site obligation `skolem_pre` of P3.3, not listed here before)
          `skolem_pre(vsig, q)` at `Skolemization::new`, from `instantiate_quantifiers`: `q` is
          a registered quantifier, so a closed `fwf` formula with a capture-free body, as in S17
          (a), and its binders are pairwise distinct (`binders_distinct`: each has its own
          `LocalId`, as in S17 (a)).
        - **S19** (Sunstone backend; approved by the user on 2026-12-19) The connected solver at `solve_sunstone`: `cdcl.rs` passes a
          `sunstone::Solver` that satisfies `solver_invariant()`, has no propagator connected, no
          assumptions, and `clauses() == glue.base()` (empty, by the driver's own precondition on
          the glue). It is built by `Solver::new(&[])`, which ensures the invariant, no clauses,
          no assumptions and no propagator. Then only `connect_proof_tracer` (whose `requires`,
          an empty proof and a tracer with nothing received, hold: the solver is new, and
          `SunstoneTracer::new` ensures `received().len() == 0`) and, with a timeout,
          `connect_terminator` are called on it. Both ensure the invariant and keep the clauses
          and the assumptions. The tracer's `Event::ConnectTracer` keeps the propagator
          disconnected, and the terminator keeps `control()`. These calls are made in unverified
          code because Verus rejects a `dyn` of a trait from another crate ("trait … not declared
          to Verus": its delayed dyn-compatibility check looks only at the local crate's traits),
          and both methods take one.
          **The glue at `solve_sunstone`** (added and approved by the user on 2026-12-19): besides
          `inv()` (S2) and `tracks(cache)` and `sig() == sig0()` (S3), the driver requires that
          nothing has been given to the solver or queued yet: `base()` empty, the queue idle,
          and nothing delivered or emitted. `Glue::new` ensures all four (since 2026-12-19 also
          the last two). `main` then calls only `encode_input` and `side_constraints`, which
          keep `base()` and the queue, and read-only methods, and moves the glue into
          `cdcl_decision_procedure`, which on Sunstone reads the side buffer for the statistics
          and passes it to `solve_sunstone`.

        The P1.6 preconditions of `CNFCache` methods at unverified call sites (Tseitin,
        preprocessing, `make_eq`) remain as listed there; they are needed for the *cache*
        invariant, which `tracks` assumes.
      - Not covered: the MiniSat backend (excluded from verified configurations, §2.1) adds
        clauses directly and can still answer `unsat`. (P7.6: `--sat-backend minisat` is an error under
        `--verified-fragment`.)
      - Checked with both Verus builds (pinned release: vstd 2159, spec 71, solver 64, 0
        errors), build (also `--features minisat`), `clippy --tests -D warnings`, rustdoc,
        fmt, the unit tests, and the release regression suite. A temporary `assert(false)` in `glue.rs` is rejected, so
        the module is really checked.
      - **Benchmark** (P1.7 + P1.8, Verus suite, same setup as P1.4), the working tree before
        P1.7 vs after P1.8: identical per-file results (3118 unsat, 24 unknown, 620 timeout,
        1 error), wall time 453.1 s vs 452.8 s. Neutral.

### Phase 2: Front end (M)

- [x] P2.1 NNF (2026-11-12). `src/verified/nnf.rs`: the NNF (formerly `cnf.rs::nnf_impl`) is in
      `verus!`, with postcondition `nnf_rel(vsig, t, r, pol)` (`view.rs`): if `t` is a closed,
      well-sorted formula in the fragment (`fwf`), so is `r`, and in every well-formed
      interpretation `r` has the truth value of `t` (`pol`) or of `(not t)`. Covers Boolean
      `=` → ↔, `distinct`, `xor` (left fold), `=>`, `ite`, chained comparisons, constants,
      annotations; quantifiers are atoms. The NNF cache is now a private field of `CNFCache`
      (`nnf_lookup`/`nnf_store`), and `CNFCache::inv` says every entry satisfies `nnf_rel`
      (including the "NNF is idempotent" entry). `inv` also gained `sig_extends(vsig, sig)`.
      - The translation and the term allocation order are unchanged. Degenerate cases that used
        to panic or were wrong (`(distinct)`/`(xor)` with 0 arguments → atom; Boolean
        `(distinct x)` → `true`, was `false`) are unreachable: yaspar's parser requires ≥ 2
        arguments.
      - Recursion on allocated terms has no measure: `#[verifier::exec_allows_no_decreases_clause]`
        (termination is out of scope, §1).
      - Generic Boolean lemmas (`mk_andor`, `lemma_holds_andor`, `lemma_wf_andor`) are in the new
        spec module `verification/spec/src/tseitin.rs`.
- [x] P2.2 Tseitin (2026-11-12). `src/verified/tseitin.rs`: `tseitin` (formerly
      `cnf_nnf_tseitin`) requires `wf_formula(cache.sig(), view(t))`, returns a literal that
      denotes `t`, and appends its definitional clauses to a `ClauseBuf`
      (`src/verified/clause_buf.rs`: clauses plus a ghost "proved" flag per clause, proved =
      entailed by `hyps()` under an older cache snapshot, `tracks(cache)`). Clause lemmas
      (`lemma_tseitin_and_fwd/_bwd`, `_or_fwd/_bwd`, `_false`, `lemma_unit_valid/_entailed`,
      monotonicity under `lits_extend`) are in `verification/spec/src/tseitin.rs`.
      `cnf_valid` = NNF + Tseitin + unit for valid axioms (used by P2.3).
      - **A1 is discharged.** `Glue` is now created in `main` (`Glue::new(ctx, cache,
        expanded_terms)`), owns the assertions and two `ClauseBuf`s (`input`, `side`), and
        `Glue::encode_input(ctx, cache, i)` encodes assertion `i` (NNF cache hit, Tseitin, top
        unit entailed via P2.1). `cdcl_decision_procedure` takes the `Glue` and adds buffered
        clauses with `Glue::add_buffered(s, cache, side, j)` (input clauses: no admit). Clause and
        variable order are unchanged.
      - `Glue::tracks` now also requires `cache.vsig() == sig0`.
      - New trusted wrappers in `yaspar_spec.rs` (approved by the user 2026-11-12, P0.5b): `mk_implies`,
        `mk_bool_sort`, `mk_int_sort`, `mk_zero`, `mk_qid_ge`, `mk_qid_minus` (T-Y3; the last three
        are for P2.3), `sort_eq`, `sort_clone`, `qid_clone` (T-Y4), `const_bool`, `qid_cmp`
        (`get_kind` ⇒ unindexed `<`/`<=`/`>`/`>=`), `qid_is_abs` (T-Y1). `term_sort` (T-Y7)
        now states its condition in the postcondition instead of a `requires` (same claim).
      - Checked: `cargo verus verify` (local build: spec 86, solver 136, 0 errors), build, unit
        tests (243 pass). The pinned release, clippy, fmt, rustdoc, the regression suite and the
        benchmark were run together with P2.3 (see there).
      - Remaining obligations at unverified callers of `tseitin`/`cnf_tseitin`
        (`datatypes/axioms.rs`, `quantifiers/`): `wf_formula` of the encoded term (P3, P6).
- [x] P2.3 `preprocess::check_for_function_bool` (2026-11-12): the `ite` axioms
      `b ⇒ t = t1` / `¬b ⇒ t = t2`, the `abs` axioms, and the Tseitin definitions of Boolean
      subterms under functions are now produced by verified code and **proved valid**.
      - **`src/verified/side.rs`** (verified): `side_constraints(ss, t, from_q, ddsmt, lazy_dt,
        out: &mut ClauseBuf)` requires `closed_term(vsig, t)` and `!ddsmt`, and ensures
        `side_post` (the solver state only grew, `out` extends the old buffer and tracks the
        cache). Per subterm, in the old order: `process_ite` / `process_abs` build the axiom,
        `lemma_ite_axiom` / `lemma_abs_axiom` prove it is a valid formula, and `axiom_cnf` (NNF,
        `insert_predecessor`, `cnf_valid`) encodes it; `bool_subterm` adds the Tseitin
        definitions of a Boolean subterm without a literal (no top unit) and registers its literal
        with `cache.insert(t, v)`, whose `denotes` obligation (left open in P1.6) is now proved
        from P2.1 (`lemma_denotes_equiv`); the datatype axioms are appended unproved
        (`ClauseBuf::extend_unproved`). The recursion covers `App`/`and`/`or`/`xor`/`distinct`
        (`lemma_args_closed`), `=`, `not`, annotations, `=>` and `ite`; quantifier bodies are
        not entered.
      - **`src/verified/solver_state_spec.rs`** (trusted, **T-S1, T-S2**, approved by the user 2026-11-12):
        `SolverState` as an opaque type, field access (`ss_parts`, `ss_cache_ref`), and the hooks
        `ss_insert_predecessor` and `ss_datatype_axioms` with postcondition `ss_grows`.
        `ss_ddsmt_quantifier` has `requires false`: it is reachable only under `--ddsmt`, which is
        outside the verified configuration (`side_constraints` requires `!ddsmt`).
      - **Wiring.** `Glue::side_constraints(ss, i, ddsmt, lazy_dt)` takes the NNF of assertion `i`
        (a cache hit), runs the traversal into the side buffer, and resyncs. `main` calls it for
        every assertion, after the input CNF loop (as before), instead of
        `check_for_function_bool` + `push_side_unproved` (removed). `check_for_function_bool`
        is now a thin unverified wrapper (`ClauseBuf::new`, the verified traversal, `into_vec`)
        kept for its unverified callers (`datatypes/axioms.rs`, `quantifiers/quantifier.rs`); the
        old `process_ite`/`process_abs` are deleted, and the `--ddsmt` quantifier branch moved
        to `preprocess::ddsmt_quantifier_constraints`. Clause order, variable order and term
        allocation order are unchanged.
      - **A2 narrowed:** `Glue::add_buffered` now admits only the datatype axioms (P6.1).
      - The `verified` module allows a few clippy style lints (`assign_op_pattern`, `len_zero`,
        `manual_map`, `collapsible_if`, `ptr_arg`, …) that would rewrite Verus-friendly code
        (`src/verified/mod.rs`). Broken rustdoc links to ghost items (`glue.rs`,
        `collections_spec.rs`) are fixed.
      - Checked (P2.1–P2.3 together): `cargo verus verify` with the local build and the pinned
        release (spec 86, solver 153, 0 errors; a temporary `assert(false)` in `side.rs` and in
        `Glue::side_constraints` is rejected), build (also `--features minisat`),
        `clippy --tests -D warnings` (also `--features minisat`), rustdoc
        (`--document-private-items -D warnings`), fmt, the unit tests (243 pass), the release
        regression suite (474 files pass), and `--ddsmt` on 80 quantifier/datatype regression
        files (same answers as the committed baseline).
      - **Benchmark** (P2.1–P2.3, Verus suite, same setup as P1.4), committed baseline vs the
        working tree: identical per-file results (3118 unsat, 24 unknown, 620 timeout, 1 error),
        wall time 453.6 s vs 452.6 s. Neutral.
      - Remaining obligations at unverified callers of `check_for_function_bool`
        (`datatypes/axioms.rs`, `quantifiers/`): `closed_term` of the term (P3, P6). The
        clauses they produce are not added through `Glue::side_constraints`; they reach CaDiCaL
        through the admitted choke points A2 and A3.
- [x] P2.4 `insert_predecessor` / term registration (2026-11-12): the bookkeeping invariants
      that later phases rely on, and the `make_eq` shortcuts left open by P1.6.
      - **`src/verified/term_table.rs`** (verified): `SolverState`'s `terms_list`, `id_map`,
        `true_uid` and `false_uid` are now the private fields of `TermTable`, held in the private
        field `SolverState::terms`. `inv()`: every stored entry (`Some(t)` or `Uninitialized(t)`)
        is the term with that uid (`uid_of(t) == u`; so an entry never changes once set), every
        uid in the id map has a stored entry, and `true_uid` / `false_uid` hold the constants
        `true` / `false`. `eterm(e)` is the term the e-graph id `e` stands for (the id map is
        injective, T-L2); `grows_to` says stored terms stay. Methods: `new` (formerly
        `register_bool_constants`, now called from `SolverState::new`, which registers the two
        constants in the e-graph first, as `main` did right after creating the state),
        `set_term`, `set_uninit_if_none`, `map_id` (all ensure `grows_to`), and the lookups
        `is_registered`, `egraph_id`, `solver_uid`, `get`, `get_term`, `get_ref`. The id map is
        *not* append-only (bimap's `insert` drops a pair with the same e-graph id), so `inv()`
        does not say which uids are mapped; lookups panic on a missing id, as before.
      - **`src/verified/term_lits.rs`** (verified): `make_eq(ss, x, y)` (formerly
        `SolverState::make_eq`) requires `eq_ok` (if both ids stand for terms, their equation is
        a well-sorted formula) and ensures `denotes_eq`: the literal denotes
        `(= eterm(x) eterm(y))` of the *old* table, read through the new cache. All six
        `true`/`false` shortcuts are proved (`lemma_denotes_const_eq`, `lemma_denotes_eq_bool`,
        new in `denote.rs`); the general case reuses `CNFCache::eq_lit`, registers the equation
        (`ss_insert_predecessor`) and allocates its literal (`new_var_for_term`, whose
        `wf_formula` obligation `eq_ok` discharges). `term_of_lit` / `term_of_lit_opt`
        (`get_term_from_lit` / `_safe`) ensure the term denotes the literal (`(not t)` for a
        negative literal), and `to_egraph_id` / `to_solver_uid` are verified too.
      - `insert_predecessor`, `build_pattern_tree` and `register_arithmetic_and_quantifier`
        stay unverified, but now change the table only through its verified methods, so
        `inv()` holds by encapsulation (T-S2 extension). The growth step (doubling, formerly
        `Vec::resize(len * 2, None)`) is a verified `reserve` + `push` loop. The lookups and
        registrations, their order, and the e-graph calls are unchanged. `occurs_check.rs` reads
        a term with `get_term_safe` (an out-of-range uid is now skipped instead of panicking).
      - Trust changes (**pending review**, P0.5b): T-S1 (`ss_terms`, `ss_terms_ref`, `ss_parts`
        leaves the table unchanged), T-S2 (`ss_terms_grow` on the two hooks), T-P1 (five panic
        helpers). `TermOption` gets a transparent type specification (checked by Verus, no
        trust). `term_table.rs` declares `global size_of usize == 8` (checked at compile time).
      - Checked: `cargo verus verify` with the local build and the pinned release (vstd 2159,
        spec 89, solver 187, 0 errors; a temporary `assert(false)` in `make_eq` and in
        `TermTable::set_term` is rejected), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (243 pass), and the release regression suite.
      - **Benchmark** (Verus suite, same setup as P1.4), committed baseline vs the working tree,
        run back to back: identical per-file results (3118 unsat, 24 unknown, 620 timeout, 1
        error; also identical to the P2.3 run), wall time 453.1 s vs 453.0 s. Neutral.
      - Remaining obligations at unverified callers: `eq_ok` at every `make_eq` call
        (arithmetic, e-graph conflicts, Nelson–Oppen, occurs check; P4, P5, P6 discharge it from
        "e-graph classes are sort-homogeneous"), and `lit != i32::MIN` at `get_term_from_lit`
        (CaDiCaL literals; `-i32::MIN` already overflowed before). Both are stated as
        `requires`, so they become checked obligations once the callers are verified.

### Phase 3: Quantifiers (M–L)

- [x] P3.1 **Substitution lemma** (2026-11-13, spec only, `verification/spec/src/subst.rs`).
      - **`lemma_subst_eval`**: if `rename_ok(t, σ, ρ)` and `no_capture(t)`, then
        `eval(dt, I, env, subst(t, σ, ρ)) == eval(dt, I, subst_env(dt, I, env, σ), t)`, where
        `subst_env` binds each `x ∈ dom(σ)` to the value of the closed term `σ[x]`. It holds for
        every interpretation, not just well-formed ones.
      - **`lemma_instance`** (the form P3.2 uses; P3.2 moved it to `instance.rs` and relaxed
        `inst_ok` to partial σ): for `Q x̄. body` with `inst_ok(sig, x̄, σ)`
        (`dom(σ)` is exactly the binders, and each `σ[xᵢ]` is well-sorted with `xᵢ`'s sort),
        `rename_ok(body, σ, ρ)` (which makes the `σ[xᵢ]` closed), `no_capture(body)`, and a wf
        interpretation: the values of the substituted terms have the binders' sorts, and
        `body[σ]` holds iff `body` holds with `x̄` bound to them. So
        `(forall x̄ body) ⇒ body[σ]` and `body[σ] ⇒ (exists x̄ body)`. The quantifier need not be
        closed. Duplicate binders are allowed: the later one wins in `bind`, and `inst_ok`
        forces them to have the same sort.
      - Proof: a generalized induction, `lemma_subst_eval_gen`, over two environments related
        by `subst_rel`: a renamed variable has the same value under its new name, a substituted
        one has the value of its term, and any other has the same value. Its side conditions are
        `scope_ok` (every bound variable is renamed; every free variable is renamed or free in
        the whole term) and `renaming_ok` (ρ is injective and never renames to a free variable of
        the whole term; σ's terms are closed). The binder case uses `lemma_bind_rel`, about two
        `bind`s whose binders agree on whether they bind `y1` / `y2`. `lemma_eval_env_agree` (a
        term's value depends only on its free variables) and `lemma_eval_closed` handle the
        substituted terms under binders. The conjunct of `rename_ok` saying the new names are
        not bound in `t` turns out not to be needed.
      - **Extra hypothesis `no_capture(t)`** (`free_vars(t)` and `bound_vars(t)` are disjoint).
        The spec `subst` renames every occurrence of a variable in `dom(ρ) = bound_vars(t)`,
        including a free one, so without it the lemma is false, e.g. for
        `(and (p x) (forall ((x Int)) (q x)))`. yaspar's terms satisfy it because `LocalId`s are
        unique per binder, so P3.2 must discharge it from T-Y8 (a view-level "binders are
        unique" predicate). No new trusted items.
      - `sanity_instance` instantiates `x := 3` in
        `(forall ((x Int)) (exists ((y Int)) (= y x)))` with `y` renamed to `z`. This shows the
        preconditions are satisfiable with a non-trivial ρ. A temporary `assert(false)` at the
        end of `lemma_subst_eval` and of `lemma_instance` is rejected.
      - Checked: `verification/verify.sh` (spec 107, 0 errors), `cargo verus verify` for the
        workspace (spec 107, solver 187, 0 errors), `cargo build`, fmt, and rustdoc. No exec
        code changed, so no benchmark was needed.
- [x] P3.2 Instance construction (2026-11-13). Quantifier instances are now built by verified code
      (`src/verified/instance.rs`), and **A4 is discharged**: every instance clause is proved
      valid, except the datatype axioms among its side constraints (A2).
      - **Spec** (`verification/spec/src/instance.rs`): `lemma_subst_sort` in general form
        (`lemma_subst_sort_gen`, mirroring `lemma_subst_eval_gen`: substitution preserves sorts),
        and its instance form `lemma_instance_sort` (an instance of a well-sorted quantifier is a
        well-sorted formula). `lemma_instance` (moved from `subst.rs`) now allows a *partial* σ:
        `inst_ok(sig, x̄, body, σ)` says σ maps only binders, covers the free variables of the
        body, and maps each to a closed term of its binder's sort. Sundance drops the bound
        variables that do not occur in the body (`body_locals`), and those get an arbitrary
        value of their sort (`inhabitant`, so `wf_sig` is needed). `lemma_instance_clause`: for
        `lq` denoting `Q x̄. body` and `lv` denoting a formula with the truth value of `body[σ]`
        (`forall`) or of its negation (`exists`), the clause `¬lq ∨ lv` (`forall`) or `lq ∨ lv`
        (`exists`) is valid.
      - **`Instance::new(ctx, q, s)`** (at matching time, in `instantiate_quantifiers`): takes the
        body of `q` exactly as the quantifier registration does (de-annotated once), calls
        `term_subst` (T-Y10), and records `rename_ok`, the view of the result, `inst_ok` and
        `no_capture` as ghost state (`Instance::wf`, by encapsulation, S2).
      - **`instance_clauses(glue, ss, inst, out)`** (formerly the body of
        `process_deferred_instantiations`): `t = body[σ]` (or `(not body[σ])` for `exists`), its NNF
        (P2.1), `insert_predecessor` (T-S2), the NNF again and its Tseitin definitions (P2.2), the
        literal of `t` for proof output, the literals of the NNF and of the quantifier (cache
        lookups), and the guarded top clause `[-q, nnf_lit]`, proved by `lemma_instance_clause`.
        `glue` (read-only) supplies `wf_sig` (`Glue::lemma_wf_sig`). **`instance_side`** adds the
        side constraints of the NNF (P2.3's `side_constraints`, `from_quantifier = true`).
        Clauses go into a `ClauseBuf` with no hypotheses (proved = valid), and
        `apply_instances` queues them with the new `Glue::push_buffered` (proved: `lemma_add_valid`;
        unproved: A2). `Glue::push_instance` is removed.
      - **The call-site obligation `inst_pre(ctx_sig, q, s)`** at `Instance::new` (unverified
        caller `instantiate_quantifiers`; it replaces A4): `q` is a quantifier and a closed,
        well-sorted formula in the fragment (`fwf`); its body is capture-free (`no_capture`, from
        T-Y8); and σ = `subst_view(s)` satisfies `inst_ok` with closed matched terms in the
        fragment. Discharging it needs (a) an invariant of quantifier registration
        (`insert_predecessor`, unverified): registered quantifiers are closed `fwf` subterms of
        NNFs, with unique binders (T-Y8); and (b) an e-graph invariant (P4): every e-graph term is a
        closed term in the fragment, and e-matching only binds a variable to a term of its sort,
        with every bound variable of the body matched. Both are stated as `requires`, so they
        become checked once those callers are verified.
      - **New trust (pending review, P0.5b):** T-Y10 extension (substitution stays in the fragment)
        and a T-P1 use (`no_literal_for`).
      - **Behaviour.** Clause order, variable allocation order, term allocation order and the proof
        output are unchanged. The two literal lookups that the old code did at matching time (the
        quantifier) and after Tseitin (the NNF) are now both done after Tseitin; they are pure. The
        `let_elim` of the instance is dropped: the instance has no `let`, and yaspar's `let_elim`
        returns a let-free term itself without allocating. Under `--ddsmt` the side constraints
        still come from the unverified `check_for_function_bool` and are pushed unproved.
      - Checked: `cargo verus verify` with the local build (spec 120, solver 195, 0 errors; a
        temporary `assert(false)` in `Instance::new`, `instance_clauses` and `Glue::push_buffered`
        is rejected), build, `clippy --tests -D warnings` (also `--features minisat`), rustdoc
        (`--document-private-items -D warnings`), fmt, the unit tests (243 pass), the release
        regression suite, and `--ddsmt` on 60 quantified regression files (all answer). Not run:
        the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), committed baseline vs the working tree, run
        back to back: identical per-file results (3118 unsat, 24 unknown, 620 timeout, 1 error),
        wall time 452.8 s vs 452.8 s. Neutral.
      - The viewing signature is no longer fixed at `sig0`: P3.3 lets it follow the Skolem
        extension, so `Instance::new` records the signature of the round it ran in and
        `instance_clauses` transfers its facts forward (`lemma_inst_extend`).
- [x] P3.3 Skolemization (2026-11-13). Skolemizations are now built by verified code
      (`src/verified/skolem.rs`), and **A5 is discharged**: `lemma_add_skolem` is applied at the
      new choke point `Glue::push_skolem_batch`, so the only clauses of a Skolemization that are
      still admitted are the datatype axioms among its side constraints (A2).
      - **Spec** (`verification/spec/src/skolem.rs`): `skolem_clause(is_exists, lq, lv)` is the
        clause Sundance adds (`¬lq ∨ lv` for an `exists`, `lq ∨ lv` for a `forall`, matching the
        polarity XOR in `quantifier.rs`), `skolem_cond_clause` says a clause holds in every
        well-formed interpretation in which the constants are witnesses (`skolem_chosen`), and
        **`lemma_skolem_clause`** proves the guarded clause from P3.1 (via `lemma_instance`, with
        `inst_vals = skolem_vals`). It needs the Skolem symbols not to be datatype symbols —
        otherwise `eval` would read `k()` as a constructor value rather than through `I.fun`, and
        the lemma would be false; `skolem_extends` supplies that at the call site. Helpers:
        `lemma_skolem_const_sort` (a constant has its binder's sort), `lemma_skolem_cond_extend`,
        `lemma_valid_skolem_cond`, `lemma_valid_weaken`. `sanity_skolem` instantiates the whole
        hypothesis set on `(exists ((x Int)) (= x 3))`.
      - **Design: the viewing signature follows the Skolem extension.** The skolemized body
        mentions the fresh constants, so it is well-sorted only under the extended signature, and
        the front end has to run there. `CNFCache::extend_sig` therefore moves `vsig` as well as
        `sig`. That is harmless for the literal map, because `view` reads only the datatype part
        of a signature, which the extension leaves alone (`view.rs::lemma_view_dt`, new). It does
        *not* carry over to the NNF cache: an entry claims its result is a correct NNF *of a term
        that is well-sorted under the signature the entry was made under*, and a term can be
        well-sorted under the extension and not under the original. `extend_sig` therefore drops
        the NNF cache; that costs only recomputation (the NNF is a function of the term) and
        happens at most once per Skolemization.
      - **`Skolemization::new(ctx, cache, q, is_exists)`** (at matching time, in
        `instantiate_quantifiers`): one fresh name per bound variable (`fresh_var`), the constants
        (`mk_skolem_const`), the substitution (`subst_empty` / `subst_push`), `term_subst`
        (T-Y10), and `mk_not` for a `forall`. It records as ghost state that the names were not
        interned before and are pairwise distinct, and that the substitution maps each binder to
        its constant (`Skolemization::wf`, by encapsulation, S2).
      - **`skolem_clauses(glue, ss, sk, ddsmt, lazy_dt)`** (formerly the body of
        `process_deferred_skolemizations`): `skolem_sig` plus `lemma_skolem_sig` give the
        signature extension, which `CNFCache::extend_sig` installs; then the NNF of the
        skolemized body (P2.1), its side constraints (P2.3), `insert_predecessor` (T-S2), the NNF
        again and its Tseitin definitions (P2.2), the literals, and the batch: the guarded clause
        first, then every definitional clause with the body's negated literal appended
        (`ClauseBuf::extend_guarded`, which drops the ones that become tautologies, as
        `push_literal_if_not_tautology` did). `Glue::push_skolem_batch` queues the batch: it
        applies `lemma_add_skolem` to the whole batch at once — the witnesses are chosen when the
        batch goes in — and then pushes the clauses one at a time, which only ever shrinks the
        ghost database (`lemma_db_sound_sub`).
      - **The call-site obligations.** `skolem_pre(vsig, q, is_exists)` at `Skolemization::new`:
        `q` is a closed, well-sorted quantifier in the fragment of the given kind, its body is
        capture-free, and its binders are pairwise distinct (the last two from T-Y8). Discharging
        it needs the same invariant of quantifier registration as `inst_pre` (P3.2). The freshness
        obligation at `skolem_clauses` is the new shim obligation S5.
      - **Behaviour.** Clause order, clause content, variable allocation order, term allocation
        order and the proof output are unchanged. The quantifier's literal is now looked up at
        materialization time rather than at matching time (a pure lookup, as in P3.2). The
        `let_elim` of the skolemized body is dropped, for the reason given in P3.2. Under
        `--ddsmt` the side constraints still come from the unverified `check_for_function_bool`
        (`ss_unverified_side`, `requires false`), so that configuration behaves exactly as before.
      - Checked: `cargo verus verify` with the local build (spec 126, solver 240, 0 errors; a
        temporary `assert(false)` in `Skolemization::new`, `skolem_clauses` and
        `Glue::push_skolem_batch` is rejected), build (also `--features minisat`),
        `clippy --tests -D warnings` (also `--features minisat`), rustdoc
        (`--document-private-items -D warnings`), fmt, the unit tests (243 pass), the release
        regression suite, and `--ddsmt` on 201 skolemization/quantifier/datatype regression files
        (identical answers to the committed baseline). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), committed baseline vs the working tree,
        run back to back: identical per-file results (3118 unsat, 24 unknown, 620 timeout, 1
        error; byte-identical result files), wall time 454.1 s vs 453.3 s. Neutral.
- [x] P3.4 Mode selection (2026-11-13). The polarity XOR (kind × literal sign × assignment) in
      `instantiate_quantifiers` selects instantiation vs. skolemization. It is now **entirely a
      heuristic**: no verified function's precondition mentions it, so the search can pick either
      mode for either kind of quantifier without a soundness obligation.
      - **What was left.** `Skolemization::new` used to *take* the quantifier's kind as a
        parameter, and `skolem_pre` required it to be the term's kind
        (`(repr_of(q) is Exists) == is_exists`). That made the unverified
        `quantifier.polarity` field part of the trusted call-site obligation, because the kind
        decides both the sign of the guard (`skolem_clause`) and whether the skolemized body is
        negated. A wrong kind would break `skolem_chosen` and so `lemma_add_skolem`.
      - **The change.** `Skolemization::new(ctx, cache, q)` reads the kind off `term_repr(q)`, as
        `Instance::new` already did, and `skolem_pre(vsig, q)` drops the kind conjunct. Neither
        `skolem_pre` nor `inst_pre` now says anything about which mode the caller chose, and
        neither reads `quantifier.polarity`. The guard literal is in both cases looked up for the
        quantifier term itself (`CNFCache::lookup`), so its sign comes from the cache invariant
        (`lit_denotes`), not from the caller.
      - **The resulting claim.** Both producers are proved for either kind
        (`lemma_instance_clause`, `lemma_skolem_clause`), so skolemizing a universal-force
        quantifier (what `--eager-skolem` does), instantiating an `exists`, or picking the mode
        from a stale assignment costs completeness and search time, never soundness. The XOR, the
        `quantifier_literal` lookup, the assignment read, `allow_skolemization`,
        `quantifier.skolemized` and the `added_instantiations` dedup are therefore all in the
        "can stay unverified" class.
      - **Behaviour.** Unchanged. `quantifier.polarity` is computed at registration from
        `term.repr()` being `Forall`, and `get_term(quantifier.id)` returns the term with that uid
        (`TermTable::inv`), so the value read is the one that was passed before. Clause content,
        clause order, variable and term allocation order and the proof output are unchanged.
      - Checked: `cargo verus verify` with the local build (spec 126, solver 240, 0 errors; a
        temporary `assert(false)` in `Skolemization::new` is rejected), build (also
        `--features minisat`), `clippy --tests -D warnings`, rustdoc
        (`--document-private-items`), fmt, the unit tests (243 pass), the release regression
        suite, and `--ddsmt` on the same 201 skolemization/quantifier/datatype regression files as
        P3.3 (byte-identical answers to the pre-change build). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), pre-change build vs the working tree, run
        back to back: identical per-file results (3118 unsat, 24 unknown, 620 timeout, 1 error;
        the result files agree file by file, differing only in the parallel completion order in
        which they are listed), wall time 453.3 s vs 453.4 s. Neutral.

### Phase 4: E-graph conflicts (L)

The goal is *not* congruence-closure correctness. It is: **every conflict clause is
EUF-valid.**

- [x] P4.1 Proof-forest invariant (2026-11-14). The e-graph's term slots, proof-forest edges and
      backtrack stack are now the private fields of the verified `ProofForest`
      (`src/verified/proof_forest.rs`), held in `Egraph::forest`, and every change goes through its
      verified methods.
      - **What the invariant is, and what it is not.** An explanation reports the pair `(a, b)` of
        each equality edge on the path, and the solver turns it into `¬make_eq(a, b)`, a literal
        that denotes `(= eterm(a) eterm(b))` (P2.4) whatever the trail says. So the conflict
        clause is valid as soon as the edges are *labelled* correctly; no edge needs to carry an
        asserted literal (the original wording of this task). `inv()` (`edge_ok` per node) says:
        every non-root edge stored at `n` has `child == n` and its parent `p` in range; an
        equality edge carries the pair `{n, p}`; a congruence edge joins two registered
        applications of the same congruence operator (`App`, `=`, `ite`) with the same arity, and
        carries their argument pairs in order (`cong_pairs`, in one of the two orientations: the
        pairs are not flipped when re-rooting reverses the edge). Every backtrack-stack entry
        holds a non-root edge between nodes in range and a *root* edge for the class root it
        restores (`stack_entry_ok`). A registered slot never changes, so labels stay true
        (`grows_to`: `inv()` plus `slots_grow`).
        The invariant deliberately does **not** say that the forest is acyclic, nor that the
        arguments of a congruence edge are in one class (the second half of the original wording).
        Soundness needs neither: `leastcommonancestor` already panics if a congruence pair is not
        in one class ("Unexplained congruence") or an explanation needs itself, and a cycle can
        only make a walk diverge (termination is out of scope). Both are completeness / panic
        freedom facts (P8.2).
      - **Verified operations.** `new`, `grow` (the `ensure_capacity` doubling), `try_register`
        (writes a slot only if it is empty, so a registered slot never changes), `find` /
        `find_with_level` (ensure the result is a root), `take_diseqs` / `put_diseqs` (the
        disequality maps carry no claim; they are moved out and back so that the unverified
        bookkeeping can edit them in place), `congruence_pairs`, **`link`** (the union step of
        `cc_union`: it builds the edge itself from the `UnionReason` — `Equality(t1, t2)` or
        `Congruence(a, b)` — so an equality edge's pair is right by construction, logs the union
        above level 0, and re-roots), `make_root` (re-rooting: each reversed edge keeps its label,
        which is symmetric), and **`pop_union_above`** / `undo_union` (the body of
        `proof_forest_backtrack`: cut the logged edge wherever re-rooting left it, re-root the
        restored class at its saved root edge). `same_edge` is the old `PartialEq` of edges.
      - **The call-site obligation `cong_ok(a, b)`** at `link` for a congruence (unverified caller
        `cc_union`, via `congruence_merge`): `a` and `b` are registered applications of the same
        congruence operator with the same arity. It comes from the signature table: every caller
        of `congruence_merge` found `a` in the table under `b`'s signature, a table entry `k -> t`
        is only ever inserted with `k = compute_signature(t)` (which records `t`'s operator and
        arity), backtracking only removes entries, and a registered slot never changes. It is
        stated as a `requires`, so it becomes checked once the signature table is verified.
        Everything else `link` needs (ids in range, the stack entry's root edge) is either checked
        or established by the forest itself; `root_snapshot` saves a root edge whatever it is
        given.
      - **New trust (approved by the user 2026-11-16, P0.5b):** two T-P1 uses (`no_node`, `bad_backtrack`).
        `DisequalTerm` is an opaque type (it carries no claim); `ProofForestEdge`, `TermSlot`,
        `TermEntry`, `Op`, `Children` and `UnionReason` get transparent type specifications
        (checked by Verus, no trust). `valid_diseqs` is `external_body` with no postcondition (it
        only filters the disequality map, which no claim depends on).
      - **Behaviour.** Unions, edge contents, edge orientation, backtracking, disequalities and
        conflicts are unchanged. Small differences: `make_root` moves the old edge out instead of
        cloning it (it is never read again in an acyclic forest; with a cycle the old code
        recursed forever); a congruence merge builds its argument pairs only when it links (the
        old `congruence_merge` built them before `cc_union`, which may return early); a few
        `debug_println!`s inside the old `make_root` / `proof_forest_backtrack` are gone (the
        Display of the whole e-graph at level 10 among them); the old `assert_eq!(child, vertex)`
        in `make_root` is now proved instead of checked; an out-of-range id panics with a message
        instead of an index panic; `register_opaque_term` no longer overwrites a registered slot
        (its id is fresh, so it never did).
      - Checked: `cargo verus verify` with the local build (spec 126, solver 276, 0 errors; a
        temporary `assert(false)` in `undo_union` is rejected), build (also `--features minisat`),
        `clippy --tests -D warnings` (also `--features minisat`), rustdoc
        (`--document-private-items -D warnings`), fmt, the unit tests (243 pass), and the release
        regression suite. Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), committed baseline vs the working tree, run
        back to back: identical per-file results (3118 unsat, 24 unknown, 620 timeout, 1 error;
        the sorted result files are identical), wall time 453.5 s vs 453.0 s. Neutral.
      - **For P4.2.** The forest gives the labels at the level of e-graph ids. Reading an
        explanation as a clause about terms also needs the link between an e-graph id's slot and
        its term: if `slot(e) = Term(op, c̄)`, then `eterm(e)` is the application of the symbol
        `op` to `eterm(c̄)` (registration in `insert_predecessor` / `build_pattern_tree`, through
        `extract_op`). Points to check there: `extract_op` maps a `Global` to `App(name)` without
        its indices or sort annotation, keys indexed `App`s by their first index only, and names
        a constant by its `Debug` string; and the id map must not re-map an e-graph id
        (`TermTable` does not promise that today). (Done in P4.2: the first point was a
        soundness bug, now fixed; the link is `slots_link`, obligation S6; the id map only
        grows.)
- [x] P4.2 `explain_equality` / `leastcommonancestor` (2026-11-16): the returned literal set
      implies `s = t`, and the `make_eq` literals of an explanation keep their meaning while
      they are allocated.
      - **`src/verified/explain.rs`** (verified): `explain(forest, u, v)` is the body of
        `Egraph::leastcommonancestor` (the depth-first search over the pairs to explain), and
        `path_explanation` the body of the former `leastcommonancestor_helper` (the walk to the
        lowest common ancestor). `explain` returns `Equal(eqs)`, `Unrelated` (not in one class:
        `None`, as before), or `Circular(a, b)` / `Unexplained(a, b)`, on which the e-graph
        panics with the old messages. `Equal(eqs)` ensures `implied(slots, eqs, u, v)`: every
        valuation of the e-graph ids that respects congruence over the term slots
        (`congruent`: two applications with `cong_ok` and equal arguments are equal) and makes
        each pair of `eqs` equal makes `u` and `v` equal. The proof needs only `ProofForest::inv`
        (P4.1): an edge whose label is among the hypotheses joins its endpoints (`lemma_step`),
        so a path does (`lemma_chain`), and the two paths meet at the ancestor. The search
        invariant (`close_ok`) is that a pair is closed only after the argument pairs it needs:
        each is implied by the proof so far, or still has a step above it on the stack
        (`has_pending`); a pair is implied by the proof plus its own argument pairs
        (`lemma_implied_cut` closes it). So no well-foundedness argument is needed, and the
        `open` set (circularity check) carries no claim: a circular forest is reported, or the
        search does not terminate (termination is out of scope).
      - **`src/verified/euf.rs`** (verified): the same claim about terms. `slots_link(slots,
        terms, vsig)` says that every e-graph slot of a congruence operator stands for a term
        whose arguments are the terms of its argument ids, and that two such slots with the same
        operator and arity have the same head (`same_head`). Under it, an interpretation's
        valuation (`eval_val`: an id is worth the value of its term) is `congruent`
        (`lemma_congruent_eval`), so `lemma_explanation_holds`: in every interpretation in which
        the equations of `eqs` hold, `(= u v)` holds; and `lemma_explanation_clause`: if `ls[i]`
        denotes the equation of pair `i` and `l` denotes `(= u v)`, the clause
        `¬ls[0] ∨ … ∨ ¬ls[k-1] ∨ l` is `valid_clause`. `explanation_lits(ss, eqs)` (new
        `SolverState::explanation_lits`) returns the literals `-make_eq(a, b)` in order; each
        still denotes its pair's equation in the final cache and table (`lemma_denotes_eq_grow`:
        `lemma_denotes_extend` for the cache, `TermTable::lemma_eterm_stable` for the table).
        The seven places that built conflict and explanation clauses with
        `.map(|(a, b)| -make_eq(a, b))` now call it (five e-graph conflicts in `solver_state.rs`, the
        Nelson–Oppen probe conflicts in `cadical_propagator.rs`, the occurs check); the order of `make_eq` calls is unchanged. The clauses still go through
        the admitted `push_theory` (A3): wiring the lemma into them is P4.3–P4.5.
      - **`TermTable` (P2.4 module):** `grows_to` now also says the id map only grows, so an
        e-graph id keeps its term (the P4.1 note "the id map must not re-map an e-graph id").
        `map_id` requires a uid without an e-graph id and a fresh e-graph id (S6 (a)), which
        both callers meet. This strengthens T-S2 (pending review).
      - **Soundness bug found and fixed** (`SolverState::extract_op`, now `identifier_key`). An
        indexed identifier was keyed `({name} {first index})`, so `(_ is C)` had the key
        `(is C)`, the name of the quoted symbol `|(is C)|`; congruence then merged
        `((_ is C) x)` with `(|(is C)| y)` once `x = y`, and Sundance answered `unsat` on a
        satisfiable input, also with `--verified-fragment` (new regression tests
        `datatypes/tester_key_collision_sat.smt2`, `tester_key_collision2_sat.smt2`). The key
        of an indexed identifier is now `{name}|{Debug of all indices}` (no symbol name contains
        a `|`), for applications and constants (`Global`, which ignored its indices) alike. This
        is what makes the "same key, same head" half of `slots_link` true.
      - **New obligation S6** (P1.8 shim obligations): (a) the `map_id` freshness
        precondition; (b) `slots_link` as an invariant of term registration (unverified
        `insert_predecessor` / `build_pattern_tree`), argued from the code. It becomes a checked
        obligation if registration is verified. No new trusted assumption: `explain.rs` and
        `euf.rs` add no `external_body`, `assume` or T-P1 use (the two panics stay in the
        unverified e-graph wrapper, on the `Circular` / `Unexplained` results). The hash sets of
        pairs (`explained`, `in_proof`) are keyed by `u64` (`(a << 32) | b`, injective by a
        `bit_vector` proof) so that vstd's hash-set specification applies without a new
        key-model assumption for tuples.
      - **Behaviour.** The equalities, their order and the panics are unchanged. Small
        differences: the debug prints inside the old helper (levels 16 and 20) are gone, and
        `leastcommonancestor` prints the result at level 11; the `assert!` that the ancestor was
        visited and the `exit(1)` on a root inside a path are now proved unreachable; the close
        step of a pair is pushed after its path is walked (the walk is read-only, and it returns
        early only when the search returns); `ProofForestEdge::get_parent` (now unused) is gone;
        the operator key of indexed identifiers (bug fix above; it also shows in debug output).
      - Checked: `cargo verus verify` with the local build (spec 126, solver 317, 0 errors; a
        temporary `assert(false)` at the end of `explain` and in `lemma_explanation_holds` is
        rejected), build, `clippy --tests -D warnings` (also `--features minisat`), rustdoc
        (`--document-private-items -D warnings`), fmt, the unit tests (243 pass), and the release
        regression suite (476 of 484 correct, 0 incorrect, 6 timeouts; the committed baseline:
        474 of 482, the same 6 timeouts). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), committed baseline vs the working tree, run
        back to back: identical per-file results (3118 unsat, 24 unknown, 620 timeout, 1 error;
        the sorted result files are identical), wall time 453.0 s vs 452.3 s. Neutral.
      - **For P4.3.** A conflict clause is `explanation_lits(eqs) ++ [-diseq_lit]` (or a
        constant clash): with `l` the equation literal of the violated disequality,
        `lemma_explanation_clause` gives the clause once `diseq_lit` is shown to denote
        `(= t1 t2)` of the explained pair (or, for a constant clash, the equation of two distinct
        constants is false). The explanation's `u`, `v` must be the endpoints of the
        disequality, and the `slots` / table / cache passed must be the ones the clause is read
        through (S6 (b) at that point). Points found in the code (2026-11-17):
        - **Three clause shapes, not one.** `assert_disequal` (an asserted disequality whose
          sides are already in one class) returns `diseq_lit: None`, and the caller appends the
          *positive* `make_eq(et1, et2)`: this is `lemma_explanation_clause` with `l =
          make_eq(et1, et2)` as it stands. A violation found by `cc_union` after a merge
          appends `-diseq_lit`, the literal stored with the disequality. `assert_distinct`
          stores the literal of the `distinct` atom as the `diseq_lit` of every pair, and its
          caller also appends `-lit`. So the claim a stored literal needs is "the clause
          `¬diseq_lit ∨ (= o.0 o.1)` is valid" (`o` the `original_disequality`), not
          "`diseq_lit` is the negated equation"; for `distinct` it needs that `eval` of
          `Distinct` gives `pairwise_distinct`.
        - **`DisequalTerm` must now carry a claim.** P4.1 made it opaque (no claim) and
          `valid_diseqs` an `external_body` with no postcondition. P4.3 needs the claim above
          on every entry: `take_diseqs` / `put_diseqs` get a requirement on the entries, and
          the unverified copy loop in `cc_union` (which rebuilds each entry with a new level and
          hash) must keep `diseq_lit` and `original_disequality` together. It does today; this
          is a new obligation unless the loop is verified. The claim survives cache and table
          growth (`lemma_denotes_eq_grow`). The level / hash staleness filtering is irrelevant
          to soundness: validity does not depend on the trail, so a stale entry still gives a
          valid clause.
        - **The constant clash is not one `explain(u, v)`.** `cc_union` builds it before `link`
          from three parts: the path from `x` to its root, the merge reason (the pair itself for
          an `Equality`, the explanations of `congruence_pairs` for a `Congruence`), and the
          path from `y` to its root. This needs a composition lemma for `implied` (transitivity,
          plus one congruence step for a `Congruence` reason). Each part is added under
          `if let Some(path) = ...`, so a `None` is silently dropped and the clause would miss
          hypotheses: verification must show each part is `Some`, or the `None` must panic.
        - **Constant distinctness is about e-graph ids, not the `Debug` key.** `is_constant`
          only checks for `Op::Constant`, and `register_constant` always allocates a fresh id,
          so the obligation is: two distinct constant ids stand for terms with distinct values.
          That needs `eval` to be injective on `Numeral` and `Bool` constants (`const_view`),
          no two uids for the same constant value (the same numeral with and without a sort
          annotation would give a spurious clash, and a wrong `unsat`), and the pre-registered
          `"true"` / `"false"` ids being the ones `TermTable::new` maps the `true` / `false`
          terms to. A natural home is S6, next to `slots_link`. The `true` / `false` clash is
          the `Bool` instance of the constant clash (both are `Op::Constant`), not a separate
          path; the `debug_assert!` at the end of `process_assignment` relies on that.
        - **Wiring.** The A3 row lists 7 callers of `push_theory`; P4.3 discharges the
          `process_assignment` e-graph conflicts, P4.5 the probe conflicts, and the rest stay
          admitted until P5 / P6. This suggests a checked entry point that takes a clause
          already proved `valid_clause`, beside the admitted one. The occurs check (P4.6)
          already goes through `explanation_lits`.
        (Done in P4.3: the claims are a ghost set of the proof forest and every writer of the
        disequality maps is verified, so the copy loop is no obligation; the constant clash is
        composed in `clash_conflict`; constant distinctness is S6 (c); the checked entry point
        is `Glue::push_proved`.)
- [x] P4.3 Conflict detection (2026-11-17): disequality violations (`diseq_lit`), the
      `true`/`false` clash, distinct-constant clashes, and `distinct` atoms. Every e-graph
      conflict of `process_assignment` (the merges with `true` / `false`, `Equality`,
      `Disequality`, `Distinct`) is now built by verified code, turned into a clause that is
      proved `valid_clause`, and queued with the new `Glue::push_proved`, which has no admit.
      - **`src/verified/conflict.rs`** (verified): `EufConflict` replaces the e-graph's
        `Conflict<T>` (`egraphs::traits::Conflict` is now an alias). It holds an explanation
        `eqs` of `a = b` (`implied` over a ghost snapshot of the term slots) and a `Tail`, which
        says how the clause ends: `Eq` (an asserted disequality whose sides are already in one
        class: `make_eq(a, b)`), `Lit(l)` (a disequality asserted by `l`, which the e-graph
        recorded as the claim `(l, a, b)`: a stored disequality violated by a merge, or a pair
        of a `distinct` atom that is already equal: `¬l`), or `Clash` (two distinct constant
        ids, the `true` / `false` clash included: nothing). Its fields are private and it is
        built only by the three verified constructors, so `wf()` holds of every value (S2):
        `diseq_conflict` (`Egraph::assert_disequal` / `assert_distinct`, through the new
        `assert_disequal_from`), `stored_conflict` (`cc_union`: the unverified
        `check_self_disequality` now returns the key of the violated entry, and the verified
        `ProofForest::diseq_claim` reads its literal and pair back), and `clash_conflict`
        (`cc_union`, before the union: the path from `x` to its root, the reason — the pair, or
        each argument pair explained and then one congruence step, `lemma_implied_cong` — and
        the path from `y` to its root, composed with `lemma_implied_mono` / `_symm` / `_trans`).
        An explanation that fails is reported (`Check::Failed`) and the e-graph panics, with
        the old messages; the old `if let Some(path) = …` that silently dropped a missing part
        of a clash explanation is gone (it could not happen: `x` and its root are in one tree,
        and the arguments of a congruence are in one class).
      - **Disequality claims in the proof forest.** `DisequalTerm` is now transparent (checked,
        no trust). `ProofForest` has a ghost set `claims` of triples `(l, a, b)`; `inv()` gains
        `diseqs_claimed` (every stored entry's literal and pair is a claim) and `grows_to` says
        that the claims only grow. Every writer of the disequality maps is now verified:
        `add_disequality` (the old `take_diseqs` / `add_disequality_to` / `put_diseqs` of
        `Egraph::add_disequality`), `copy_diseq` (the class merge of `cc_union`: the
        unverified loop only decides which entries are copied and with what level and hash,
        then the verified method copies the literal with its pair), re-rooting (`make_root`,
        unchanged: each node keeps its own map), and the cut of `undo_union` (it moves the cut
        edge's map out and drops the stale keys, `drop_stale`, instead of the old
        `external_body` copy `valid_diseqs`). `take_diseqs` / `put_diseqs` are gone. No new
        trust: `hash_valid` (`valid_hash`) and `stale_keys` are `external_body` without a
        postcondition (which entries are kept carries no claim).
      - **`src/verified/euf.rs`**: `conflict_clause(ss, c)` (new `SolverState::conflict_clause`)
        is `explanation_lits(eqs)` followed by the tail, without repeated literals
        (`dedup_lits`, the shrinking of P4.4), in a `ClauseBuf` with one proved clause.
        `lemma_conflict_valid`: in an interpretation where every negated equation is false, the
        explanation's equations hold, so `(= a b)` holds (`lemma_explanation_holds`); then the
        `make_eq` literal is true, or `¬l` is (`diseq_ok`: `l` implies the terms differ), or,
        for a clash, two different literals have the same value, which is impossible
        (`lemma_const_lits_differ`). `slots_link` gains its constant half (S6 (c)); the claims
        and `slots_link` survive the growth of the cache and the term table
        (`lemma_claims_ok_grow`, `lemma_slots_link_grow`).
      - **Wiring.** `process_assignment` returns `AssignmentLemmas::Conflict(ClauseBuf)` for an
        e-graph conflict and `AssignmentLemmas::Lemmas` for the datatype lemmas, which still go
        through the admitted `push_theory` (A3). `notify_assignment` queues the conflict with
        `queue_proved_clause` (proof tracer, then `Glue::push_proved`, which requires the clause
        to be proved; the buffer was written with an older snapshot of the cache, S3). The
        Nelson–Oppen probe conflicts read `equalities()` / `diseq_lit()` and stay admitted
        (P4.5). (Done in P4.5.)
      - **Obligations.** New: S7 (the e-graph's disequality claims are true) and S6 (c) (the
        constants), both at `conflict_clause`'s unverified caller (both reviewed and approved
        by the user 2026-11-17); S6 (b) and the `eq_ok`
        argument now also cover `conflict_clause`. `clash_conflict` has the same call-site
        obligation `cong_ok(a, b)` as `link`. No new trusted assumption, `assume` or T-P1 use.
      - **Behaviour.** The clauses, the order of their literals, the order of `make_eq` calls,
        the disequality maps and the panics are unchanged. Small differences: the shrinking
        happens in `process_assignment` (inside `conflict_clause`) instead of the propagator;
        the debug prints of `add_disequality_to` (level 5) and the edge display in the
        backtracking debug print (level 11) are gone, and a few others print slightly
        different text; a missing part of a clash explanation panics instead of being dropped
        (unreachable); the disequality copy of `cc_union` collects the keys first, then copies
        (one extra lookup per copied entry).
      - Checked: `cargo verus verify` with the local build (spec 126, solver 350, 0 errors; a
        temporary `assert(false)` is rejected in `clash_conflict`,
        `ProofForest::add_disequality`, `lemma_conflict_valid`, `conflict_clause` and
        `Glue::push_proved`), build, `clippy --tests -D warnings` (also `--features minisat`),
        rustdoc (`--document-private-items -D warnings`), fmt, the unit tests (244 pass; the two
        `add_disequality_to` tests now test `ProofForest::add_disequality`, plus one for
        `copy_diseq`), and the release regression suite (476 of 484 correct, 0 incorrect, the
        same 6 timeouts as P4.2). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the committed baseline (without the
        uncommitted P4.2) vs the working tree, run back to back: identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error; the sorted result files are identical),
        wall time 452.6 s vs 452.0 s. Neutral.
      - **For P4.5.** A probe conflict is an `EufConflict` from `assert_equal`, and the probe
        merge is an `Equality` edge, so its pair is among the explanation's pairs and its
        `make_eq` literal is in the clause: `conflict_clause` already proves it valid. Wiring
        it means queuing `conflict_clause(conflict)` with `push_proved` instead of the
        unverified `explanation_lits` + `diseq_lit` clause (which also gains the shrinking, a
        small behaviour change), keeping the trichotomy choice that reads `equalities()`.
- [x] P4.4 The conflict-shrinking step at `cadical_propagator.rs:530` keeps validity
      (dropping literals is fine only if the subset still implies the conflict; check
      what "shrunk" means). Done in P4.3 (2026-11-17) for the e-graph conflicts: the step is
      the verified `euf::dedup_lits` inside `conflict_clause`, with `lemma_valid_same_lits`
      (validity depends only on which literals occur). The propagator's own shrinking loop now
      only sees the datatype lemmas, which are admitted (A3), so it carries no obligation.
      - **What "shrunk" means (checked 2026-11-17).** The step only drops repeated literals
        (keeping the first occurrence, so the order of the rest is unchanged); it drops no
        distinct literal. The repeats come from an explanation that has both a pair and its
        `true` merge, e.g. `(= x y)` merged with `true` and `x` merged with `y`, which give the
        same `make_eq` literal. A clause is a disjunction, so removing duplicates gives the same
        clause semantically and validity is kept trivially. `clause_of` is a sequence, not a
        set, so the proof obligation is a small lemma: `valid_clause` of a sequence depends only
        on the set of its literals (here both sequences have the same literals). The step could
        also move into `explanation_lits` or a small verified helper.
- [x] P4.5 Nelson–Oppen probe conflicts (2026-11-17): probe merges are hypothetical, so the
      emitted clause must include the probe equality as a literal. Every probe conflict of
      `cb_check_found_model` is now turned into a clause by the verified
      `SolverState::conflict_clause` (`euf::conflict_clause`) and queued with
      `queue_proved_clause` (`Glue::push_proved`, no admit), as the `process_assignment`
      conflicts are since P4.3. The A3 choke point `push_theory` loses this caller (6 left).
      - **Why no new proof is needed.** A probe calls `Egraph::assert_equal(x, y)` on the e-graph
        ids of two terms with the same arithmetic model value, which links an `Equality(x, y)`
        edge. Its conflict is an `EufConflict` like any other (`Tail::Lit` for a stored
        disequality the merge violates, `Tail::Clash` for two constants; `Tail::Eq` comes only
        from `assert_disequal`). Validity does not depend on the trail, so the hypothetical
        merge needs no special case: `implied` holds only for valuations that make *every* pair
        of the explanation equal, so if the explanation walks the probe edge, its pair is among
        the pairs, and `explanation_lits` puts `-make_eq(x, y)` (the probe equality, negated)
        in the clause. If it does not walk it, the clause does not need it.
        `lemma_conflict_valid` covers both. The conflict is read after `backtrack_to` has undone
        the probe level, which is fine: the conflict carries its own ghost snapshot of the
        slots, a registered slot never changes, and the claims only grow.
      - **Obligations.** The `conflict_clause` call-site obligations (S6 (b), (c), S7, `pairs_ok`)
        now also cover the probe; S6 records why the probe keeps the classes sort-homogeneous
        (both sides are `Int`). No new trusted assumption, `assume`, T-P1 use or shim
        obligation. `Glue::push_proved`'s `sig()` precondition is the S3 argument: no
        Skolemization happens inside `cb_check_found_model`.
      - **Behaviour.** The clause has the same literals in the same order, and the `make_eq`
        calls happen in the same order; the trichotomy choice still reads `equalities()` before
        the clause is built. One difference: repeated literals are dropped (`dedup_lits`), as for
        the other e-graph conflicts; before, the propagator's shrinking loop never saw the probe
        clauses, so a probe clause could repeat a literal. `EufConflict::diseq_lit` (its only
        reader was the old probe code) is gone.
      - Checked: `cargo verus verify` with the local build (solver 349, 0 errors; one fewer than
        P4.3 because `diseq_lit` is gone), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (244 pass), and the release regression suite (476 of 484 correct, 0 incorrect, the
        same 6 timeouts as P4.3). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the committed baseline vs the working
        tree, run back to back: identical per-file results (3118 unsat, 24 unknown, 620 timeout,
        1 error; the sorted result files are identical), wall time 454.5 s vs 455.6 s. Neutral.
      - **For P4.6.** The occurs check (`occurs_check.rs::build_conflict_clause`) already builds
        its equations with `explanation_lits` (one `explain_equality` per cycle edge, from the
        child to the next parent); what it adds are the negated tester literals that guard each
        constructor edge, and its claim (a cycle of constructor applications is impossible over
        finite trees) is the P6.3 lemma. As the clash explanation did before P4.3, it drops an
        explanation that is `None` (`if let Some(...)`) instead of panicking, so verifying it
        must show each one is `Some`. It stays on `push_theory` (A3) until then. (Done in
        P4.6: a `None` now panics.)
- [x] P4.6 Datatype-related e-graph reasoning, where constructor clash or injectivity
      flows through the e-graph rather than through axiom clauses (check whether it
      does). Checked 2026-11-17: **it does not.** No new proof obligation arises for phase 4;
      what is left is datatype axioms (P6.1/P6.2) and the occurs check (P6.3).
      - **The e-graph knows nothing about datatypes.** `src/egraphs/` has no constructor,
        selector or tester logic. Constructors, selectors and testers are registered by
        `insert_predecessor` / `build_pattern_tree` as `Op::App` (`identifier_key`; a nullary
        constructor is a 0-ary `App` from its `Global`), so they are ordinary congruence
        operators under `slots_link` (S6 (b)). None is an `Op::Constant`, so there is no
        constant clash between constructors (`Op::Constant` is only for `Constant` reprs:
        numerals and Booleans, S6 (c)). The only callers of `assert_equal` /
        `assert_disequal` / `assert_distinct` are the `process_assignment` branches (asserted
        literals and the `true` / `false` merges of atoms, tester atoms included) and the
        Nelson–Oppen probe (P4.5). No datatype code merges classes or records disequalities.
      - **Clash and injectivity come from axiom clauses.** Clash: `(_ is C) (C ā)` is an
        axiom (`learn_tester_for_ctor_app`), and the tester exclusion
        `¬(_ is C) t ∨ ¬(_ is D) t` and the ctor-selector clauses are lemmas
        (`process_assignment`'s `Tester` branch, `learn_or_not_term_tester_term`,
        `learn_ctor_selector_clauses`). Once `(C ā) = (D b̄)` is merged, congruence equates
        their testers, and the SAT solver or the `true` / `false` clash (P4.3) finishes the
        job. Injectivity: the axioms `sel_i (C ā) = a_i` plus congruence on `sel_i`. In both
        cases, the e-graph conflicts are the P4.3 ones, proved valid whatever caused the merges
        (an axiom's equation is an `Equality` edge, and its `make_eq` literal is among the
        clause's hypotheses). The axioms themselves are A2 (input, instance and Skolem side
        constraints) or A3 (`process_assignment`'s `Lemmas`, deferred tester splits): P6.1 and P6.2.
        `term_constructors` (which constructor a term has, keyed by term uid, with a
        level/hash staleness check) only decides which lemmas to emit. It carries no claim,
        because every lemma is guarded by its tester literals.
      - **The one datatype check that reads the e-graph is the occurs check**
        (`occurs_check.rs`, P6.3). It reads `find` (to build the constructor graph over class
        roots) and `explain_equality` (the equalities linking a cycle edge's child to the next
        parent), whose literals come from `explanation_lits` (P4.2: each denotes its pair's
        equation). What P6.3 must prove is the claim of an edge `(p, c, g)`: in every
        interpretation where the guard `g` holds (unconditionally if `g` is `None`), the value
        of `c` is a proper subterm of the value of `p`. There are two kinds of edge.
        (i) `p` is syntactically `C(ā)`, `c` is a recursive argument `a_i`, and `g` is the
        literal of `(_ is C) p` if it has one (`add_to_term_constructors`). The claim holds
        without the guard. (ii) `p` got constructor `C` from an asserted tester
        (`process_assignment`), `c` is `sel_i p` (`learn_ctor_selector_clauses`), and `g` is
        that tester's literal, which exists because it was assigned. If `g` were `None` here,
        the clause would be unguarded and invalid, so P6.3 must show it never is. (A
        syntactic `C(ā)` whose children `learn_ctor_selector_clauses` replaces by
        `sel_i (C ā)` is kind (i) again, because `sel_i (C ā)` has the value `a_i`.)
      - **Code change (hardening).** `build_conflict_clause` used to drop an edge's explanation
        when `explain_equality` returned `None`. Like the constant clash before P4.3, that
        would leave the clause without hypotheses. It now panics instead. This is
        unreachable: the edge's child and the next parent are in one class by construction
        (the graph is keyed by class roots and the e-graph does not change between building
        and reading it), and `explain` answers `None` only for ids in different classes
        (P4.2). No other behaviour change. No Verus code changed, and there is no new trust,
        admit or obligation.
      - Checked: build, `clippy --tests -D warnings`, fmt, the unit tests (244 pass), and the
        release regression suite (476 of 484 correct, 0 incorrect, the same 6 timeouts).
        No benchmark was run: the only exec change is on an unreachable path.

### Phase 5: Arithmetic (L), internal incremental backend only

- [x] P5.1 Specs for dashu `IBig`/`RBig` (trusted) and the `QDelta` semantics (2026-11-17).
      - **The semantics** (spec crate, all proved). `rat.rs`: a rational is a pair `num / den`
        with `den > 0` (Verus has no rational type), equal and ordered by value
        (cross-multiplication), so the operations need not return reduced pairs and every
        lemma is stated up to `req`. `qdelta.rs`: `Q_δ` with the lexicographic order. What the
        later tasks need is there: `qle` is a total order on values, `Q_δ` is an ordered vector
        space over `Q` (the Farkas argument of P5.5 adds bounds and scales them by
        non-negative rationals), the integer floor (P5.6), and the strict-bound translation
        `x < c` ↦ `x <= c − δ`, `x > c` ↦ `x >= c + δ` (`linear_system.rs`, P5.3), which is an
        *equivalence* for a rational value embedded as `v + 0δ`. So a rational solution of the
        original bounds is a `Q_δ` solution of the translated ones, which is the direction
        `unsat` needs. The other direction (a `Q_δ` model gives a rational one for a small
        enough `δ`, `qinst`) is only for `sat` models (P8.1) and is not proved.
      - **The trust layer** (`src/verified/dashu_spec.rs`; T-D1 moved here from
        `yaspar_spec.rs`, new T-D2 and T-D3, §2.1). `UBig`, `IBig`, `RBig` are opaque, with
        uninterpreted views `ubig_val`, `ibig_val`, `rbig_view` (the stored numerator and
        denominator) and one trusted fact about the representation, `axiom_rbig_reduced` (lowest
        terms, positive denominator; it is what makes `is_int`'s `denominator == 1` test mean
        "is an integer", `lemma_reduced_int`). Each operation is an `#[inline(always)]`
        one-line wrapper with one variant per ownership pattern Sundance uses (`&a + &b`,
        `a + b`, `a += &b`, `a * &b`, …), so verified code clones and moves exactly what the
        code it replaces did. The wrapper set covers `QDelta` plus the common integer and
        rational operations; new ones go under T-D2 / T-D3 as later tasks need them.
      - **Verified `QDelta`** (`src/verified/qdelta.rs`). `QDelta` stays in
        `arithmetic/lia/qdelta.rs` (with its derives), with a transparent type specification
        (no trust; its fields are now `pub`, which Verus requires for a transparent type and
        which is harmless because every pair is a valid value), `View` to `QD`, and verified
        inherent methods for every operation: `from_parts`, `of_rat` / `of_ibig` / `of_i32`,
        `zero_value`, `delta_value`, `rat`, `inf`, `duplicate`, `sum` / `difference` /
        `scaled` (each also by value), `add_in_place` / `sub_in_place` (each also by value),
        `same_value`, `compare` (the lexicographic order: `qd_ordering`), `is_zero_value`,
        `instantiate` (`qinst`), `is_int` (`qis_int`) and `floor` (`qfloor`). Results are stated
        up to `qeq`. The trait impls (`Add`, `Sub`, `AddAssign`, `SubAssign`, `Mul<&Rational>`,
        `PartialEq`, `Ord`, `Zero::is_zero`, the three `From`s) are now one-line calls to these
        methods, so the arithmetic that runs in the simplex is the verified code. The constants
        `ZERO` / `ONE` / `DELTA` stay as `const`s (unverified struct literals; verified code
        uses `zero_value` / `delta_value`). No admit, `assume`, T-P1 use or shim obligation
        is added; nothing on the clause path changes yet, so A3 is unchanged.
      - **Behaviour.** The values computed are unchanged (dashu reduces every result, so equal
        values have equal representations). Small differences: `&a + &b`, `&a - &b` and
        `&a * &k` on `QDelta` no longer clone both operands' parts before the dashu operation
        (they call dashu's by-reference operators), and `cmp` matches on the first comparison
        instead of calling `Ordering::then`.
      - Checked: `cargo verus verify` with the local build (spec 233, solver 376, 0 errors; a
        temporary `assert(false)` is rejected in `QDelta::is_int` and `lemma_qadd_mono`, and a
        `proof fn … ensures false` using `group_dashu_axioms` is rejected), build,
        `clippy --tests -D warnings` (also `--features minisat`), rustdoc
        (`--document-private-items -D warnings`), fmt, the unit tests (244 pass) and doctests
        (the `QDelta` doctests, including `floor`'s, pass), and the release regression suite
        (476 of 484 correct, 0 incorrect, the same 6 timeouts as P4.5). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the committed baseline vs the working
        tree, run back to back: identical per-file results (3118 unsat, 24 unknown, 620
        timeout, 1 error; the sorted result files are identical), wall time 452.9 s vs 452.7 s.
        Neutral (the wrappers and the delegating methods are fully inlined).
      - **For P5.2–P5.5.** The translator keys maps by `IBig` (`DeterministicHashMap<IBig, …>`
        buckets, `quotients: (VarId, IBig)`) and the slack cache by `Vec<(Var, Rational)>`:
        verified code using those maps needs `obeys_cmp_spec` for `IBig` / `RBig` (a new
        T-D2 / T-D3 item: dashu's `Ord` is the order of values). It also reads numerals
        (`UBig` → `IBig`, a new `ibig_from_ubig` wrapper under T-D1/T-D2). `Rel::normalize`
        needs `abs`, `gcd` and `lcm` (`lia/utils.rs`) wrappers. `Bounds<QDelta>` compares
        through `QDelta::compare`. The infeasibility certificate of P5.5 is a non-negative
        combination of `Q_δ` bounds: `lemma_qadd_mono` and `lemma_qscale_mono` are its two
        steps, and the strict-bound lemmas carry it back to the asserted literals.
- [x] P5.2 `ArithTranslator` (`translation.rs`): the meaning of an `ArithExpr` equals
      `eval` of its source term; atoms map to `Leq`/`Lt` with the correct polarity;
      e-graph merges are pushed with the correct `make_eq` literal; `div`/`mod` by a
      constant introduce `q` with `0 ≤ a − n·q ≤ |n|−1`, which is valid by
      `lemma_euclid` (2026-11-18).
      - **Where it lives.** `ArithTranslator` moved to `src/verified/translation.rs`
        (`arithmetic/incremental_solver/translation.rs` re-exports it). Everything that
        registers variables or pushes to the backend is verified: `extract` (formerly
        `extract_lazy_expression`), `register` / `build_def` / `coeff_map_to_expr`,
        `extract_constraint`, `on_literal`, `register_model_var`, and `push_merges` (the body of
        `drain_merges`, which drains the e-graph's queue outside `verus!` and passes it in). The
        model path (`check`, `translate_result`, the debug check) and the calls that only drive
        the backend (`check_partial_trail`, `is_exact`, `notify_*`) stay outside `verus!`.
        The backend (`Box<dyn IncrementalArithSolver>`) is an opaque newtype, `Backend`, called
        through four `external_body` wrappers that promise nothing.
      - **The semantics** (spec crate `lin.rs`, all proved). A variable stands for an `Int` term,
        so an interpretation gives each variable a value (a valuation). `Lin` is
        `c + Σ kᵢ·xᵢ + Σ k·(div a b) + Σ k·(mod a b)` and `Con` is `Le` / `Lt` / `Eq`; `div` /
        `mod` are the interpretation's (`smt_div` / `smt_mod`). `lemma_quotient_row` is the
        `div`/`mod`-by-constant claim: for `n ≠ 0` and `q = (div a n)`,
        `0 <= a − n·q <= |n| − 1` and `(mod a n) = a − n·q`, in every interpretation. This is
        the row `lira.rs`'s `quotient` adds, with `q` valued as `(div a n)`; tying the code to it
        is part of P5.5, where the backend's variables get values (P5.4 did the rows).
      - **The ghost records and the invariant.** The translator keeps, next to its exec maps,
        the term of each `VarId` (`vterms`; the value of a `VarId` in `I` is the value of its
        term, `val(I)`), the definition each `VarId` was registered with (`defs`), and every
        constraint pushed with its literal (`cons`). `inv()` says: `egraph_to_var` maps each
        e-graph id to a `VarId` whose term is the id's term (`eterm`); `var_to_solver_uid` holds
        each term's uid; every definition **holds in every interpretation** and mentions only
        earlier `VarId`s (`def_ok`); every constraint **holds in every well-formed interpretation
        in which its literal is true** and mentions only registered `VarId`s (`con_ok`). The
        claims are stated against a snapshot of the signature, the literal map and the term table;
        each entry point first moves the snapshot to the current solver state (`refresh`): the
        `eterm`s stay (`lemma_eterm_stable`) and `con_ok` survives a bigger signature and literal
        map (`lemma_wf_interp_mono`). What this gives the backend's conflicts is
        `lemma_refutation`: if the constraints of some pushed literals have no common integer
        solution that also satisfies the definitions (for every interpretation and every
        valuation), the clause of their negated literals is `valid_clause`.
      - **Linear forms** (`extract`). By cases on the term, each proved against `view` / `eval`:
        a numeral is its value (read with the new `ibig_from_ubig`, see Behaviour); another
        constant is `0` (a Boolean's integer value); `+`, `-` (unary and n-ary) and `*` with a
        constant side are expanded through the arguments' forms (`sum_n`, `sub_n`, `prod_n`);
        `div` / `mod` with two arguments are `Div` / `Mod` keys of the arguments' e-graph ids;
        any other term is a `Term` key of its own id. The value of the form, with each id valued
        as its `eterm`, is the term's value in every interpretation; the definition the
        translator builds from it (`coeff_map_to_expr`) has the same value, with each `VarId`
        valued as its term. Termination is not proved (`exec_allows_no_decreases_clause`).
      - **Atoms** (`extract_constraint`). The literal stands for the term of `reverse(lit)`, or
        for the negation of the term of `reverse(-lit)` (`denotes_uid`, `lemma_denotes_not`); a
        `not` flips the polarity (`lemma_view_not`). For `(⋈ a b)` with `⋈` one of `<=`, `<`,
        `>=`, `>` (recognised by `qid_arith_op`, exactly `view`'s `qid_arith`), the eight
        `(⋈, polarity)` cases give `Leq` / `Lt` with the sides that make the constraint what the
        literal says.
      - **Merges** (`push_merges`). The literal of a merge `(a, b)` is `make_eq(a, b)`, which
        stands for `(= a b)` over the terms of the ids (P2.4), and the pushed constraint is
        `Eq(var(va), var(vb))` for the `VarId`s `register` returns, whose terms are those terms.
        So the constraint holds whenever the literal is true.
      - **Coefficient maps.** Verifying `DeterministicHashMap<Coefficient, IBig>` (a `BTreeMap`)
        would need a new trusted fact (the derived `Ord` of `Coefficient` obeys vstd's
        `obeys_cmp_spec`) plus sums over maps. The maps are now `CoeffMap`s: a vector of entries
        kept strictly sorted by key, with `key_cmp` verified to be the derived order. `add` is
        `entry(k).or_insert(0) += c` (a linear scan, then update or insert), `scaled` multiplies
        every coefficient (the old insert-all into `{Constant: 0}`; every map holds the
        `Constant` key, so the keys are the same). The value of a map is a sum over its entries
        (`esum`), so no new trust is needed. Two unit tests check that `key_cmp` is
        `Coefficient::cmp`, and that `add` / `scaled` produce the entries, in order, of the
        `BTreeMap` code on random inputs.
      - **No new trust beyond three wrappers** (§2.1, **pending review**): `ibig_from_ubig`
        (T-D1/T-D2), `const_numeral` and `qid_arith_op` (T-Y1); and two T-P1 uses,
        `lit_not_found` (the old `get_u64_from_lit_with_polarity` panic) and `bad_var_id`.
        `side.rs::lemma_view_arith_app` is now `pub`. No admit or `assume` is added and A3 is
        unchanged: the conflicts the backend returns are still admitted. New shim obligation
        **S8** (the translator's `inv()` by encapsulation, `tracks(ss)`, `on_literal`'s literal,
        and `eq_ok` for the merges).
      - **Behaviour.** The registration order, the definitions and the constraints are
        unchanged, with these exceptions, none of which changes a result on the suites:
        (i) numerals are read with `IBig::from(UBig)` instead of `to_string().parse()`, which on
        a parse failure (never seen) silently left the constant `0`, an unsound reading;
        (ii) an *indexed* identifier with an arithmetic name (impossible after typechecking) is
        now opaque instead of arithmetic, matching `view`; (iii) the translator checks that the
        backend returned the next `VarId` (both backends return their registration count) and
        panics otherwise; the old code padded `var_to_solver_uid` with `None`s;
        (iv) `vars_by_level`, which was written and never read, is gone, and so is the unused
        `get_or_register_var`; (v) the coefficient maps are sorted vectors (above), and `+` /
        `-` clone each argument's coefficients instead of moving them.
      - Checked: `cargo verus verify` with the local build (spec 247, solver 427, 0 errors; a
        temporary `assert(false)` is rejected in `on_literal`, `lemma_refutation` and
        `lemma_quotient_row`), build, `clippy --tests -D warnings` (also `--features minisat`),
        rustdoc (`--document-private-items -D warnings`), fmt, the unit tests (246 pass,
        including the two new ones), and the release regression suite (476 of 484 correct, 0
        incorrect, the same 6 timeouts as P5.1). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the P5.1 working tree vs this one, run
        back to back: identical per-file results (3118 unsat, 24 unknown, 620 timeout, 1 error; the
        sorted result files are identical), wall time 452.8 s vs 454.0 s. Neutral.
      - **For P5.3–P5.5.** The backend's conflicts become provable by `lemma_refutation`: what
        lira must show is that the constraints of the literals it cites, together with the
        definitions, have no integer solution. For that its variables need values: a `VarId`'s
        value is its affine form over lira's internal variables (`defs` there), and an internal
        variable's value comes from the `VarId` or quotient it was created for. The verified
        lira code needs `con_view` of the constraints it receives, so it would take the
        `ArithConstraint`s from `push_constraint` / `push_equality` together with the ghost `Con`
        the translator records; the cleanest way is to call `LiraIncrementalState` directly in
        the verified configuration rather than through `dyn IncrementalArithSolver`. The
        quotient row of `quotient` is `lemma_quotient_row` (P5.5), and `Rel::normalize` /
        `tighten_integral` (P5.3) must preserve the integer solutions of `con_holds`.
- [x] P5.3 Normalization and tightening (`Rel::normalize`, `tighten_integral`) preserve
      the integer solution set. This includes the "GCD does not divide the constant ⇒
      infeasible" shortcut (2026-11-18).
      - **Where it lives.** `Rel` / `Mon` / `Constraint` stay in `lia/linear_system.rs` (and
        `Bounds` in `lia/bounds.rs`), with transparent type specifications; the fields of `Mon`
        and `Rel` are now `pub`, which Verus requires for a transparent type and which is
        harmless because any kind, terms and constant make a valid relation (the accessors
        `set_terms`, `terms_mut`, `constant_mut` already allowed every change). The verified
        methods are in `src/verified/linear_rel.rs`: `combine_terms_helper` (re-exported from
        `linear_system`), `Rel::combine_terms`, `make_initial_term_positive`, `make_integral`
        (with the helpers `scale_by` and `divide_by`), `normalize`, `tighten_integral`,
        `to_qdelta_bounds`, `Constraint::reverse`, and `lcm` (`lia/utils.rs::lcm` now calls
        it).
      - **The semantics** (spec crate `rel.rs`, all proved). A relation `Σ aᵢ·xᵢ ⋈ c` holds
        under a valuation `val` of the variables (`rel_holds`; the value of the terms is the
        plain sum `lsum`, so repeated variables and zero coefficients mean what they say). Its
        view (`rel_view`) reads the solver's `Var`s, the dashu coefficients (`rbig_view`) and
        the constraint type. An *integer valuation* gives every `Int` variable an integer value
        (`int_val`).
      - **What is proved.** `normalize` keeps the rational solutions (`same_sols`: for every
        valuation, the new relation holds iff the old one does), and returns terms strictly
        sorted by variable. `tighten_integral` returns `true` only if the relation has no
        integer solution (`int_unsat`), and otherwise keeps the integer solutions
        (`int_same_sols`). This covers each step: combining repeated variables keeps the sum
        (`lemma_lsum_insert` / `_add_at` / `_remove_zero`); making the leading coefficient
        positive negates both sides and reverses the kind (`lemma_rel_negate`); clearing
        denominators multiplies by the lcm and dividing by the gcd multiplies by its inverse,
        both positive (`lemma_rel_scale`; only positivity is needed, not that they are the
        least common multiple or the greatest common divisor); tightening divides by the gcd
        `g` of the coefficients, after which every coefficient is an integer (`g` divides each
        numerator, and the runtime check `is_int` gives denominator 1), so the value of the
        terms is an integer under an integer valuation (`lemma_lsum_int`) and the bound can be
        rounded (`lemma_round`); for an equality, `c/g` not an integer means no integer
        solution. `to_qdelta_bounds` gives the `Q_δ` bounds that a rational value of the terms
        satisfies exactly when it satisfies the relation (`in_qbounds`, by `lemma_qd_embed` and
        the strict-bound lemmas of P5.1). No `requires` on the public methods: the claims hold
        for any input, so the unverified callers (lira, the from-scratch front end,
        `equality_elim`) get them.
      - **No new trust beyond five dashu wrappers** (§2.1, approved by the user 2026-11-18): `ibig_abs`,
        `ibig_gcd`, `ibig_div` (T-D2), `rbig_mul_assign`, `rbig_div_assign` (T-D3). The gcd is
        trusted only to be a non-negative common divisor, positive unless both arguments are
        zero. No admit, `assume`, T-P1 use or shim obligation is added, and A3 is unchanged:
        what lira does with the bounds (P5.4–P5.5) is not verified yet.
      - **Soundness review.** No unsound behaviour was found in these functions. Two panics on
        inputs the solver never produces are gone: `tighten_integral` on a relation whose
        coefficients are all zero divided by a zero gcd (it now returns `false`, leaving the
        relation unchanged), and `make_integral`'s `debug_assert` that the scaled coefficients
        are integers is dropped (nothing depends on it). Not on the clause path, so left alone:
        `is_normalized` (tests only) checks uniqueness with `Mon`'s derived `PartialEq`, which
        compares coefficients too, so it accepts a repeated variable with two different
        coefficients; and `Mon`'s `Ord` (by variable) is inconsistent with that `PartialEq`.
      - **Behaviour.** The relations computed are unchanged, with these differences, none of
        which changes a result: (i) `combine_terms_helper` keeps a vector sorted by the derived
        order of `Var` (`var_cmp`, checked against `Var::cmp` by a unit test) instead of a
        `HashMap` plus a sort: a term is appended when its variable is the largest so far (the
        lira case: its input comes from a `BTreeMap`) and otherwise inserted after a linear
        scan, and an entry is removed as soon as its coefficient cancels (the old code filtered
        zeros at the end), so the result is the same (a unit test checks it against the old
        code on random inputs); (ii) `make_integral` builds `Rational::from(lcm)` and
        `Rational::from(gcd)` once instead of once per term, and stops the gcd loop at `1` the
        same way; (iii) `tighten_integral` divides the constant in place before rounding it
        rather than into a temporary, and returns `false` on all-zero coefficients (above);
        (iv) `lcm` divides by the gcd as an `IBig` instead of a `UBig`; (v) `to_qdelta_bounds`
        clones the constant once less for an equality.
      - Checked: `cargo verus verify` with the local build (spec 299, solver 465, 0 errors; a
        temporary `assert(false)` is rejected in `combine_terms_helper`, `normalize`,
        `tighten_integral`, `to_qdelta_bounds` and `lemma_rel_negate`), build,
        `clippy --tests -D warnings` (also `--features minisat`), rustdoc
        (`--document-private-items -D warnings`), fmt, the unit tests (248 pass, including the
        two new ones and the existing `normalize` / `tighten_integral` tests) and doctests, and
        the release regression suite (476 of 484 correct, 0 incorrect, the same 6 timeouts as
        P5.2). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the P5.2 working tree vs this one, run
        back to back: identical per-file results (3118 unsat, 24 unknown, 620 timeout, 1 error;
        the sorted result files are identical), wall time 452.4 s vs 452.2 s. Neutral.
      - **For P5.4–P5.5.** lira builds `mk(diff.monomials(), c)` from the affine form of
        `lhs − rhs` (with `c` the negated constant), calls `normalize` and `tighten_integral`,
        and bounds the form's variable by `to_qdelta_bounds`. Connecting it needs: the `Rel`'s
        view is the translator's constraint over the internal variables (`diff` is `lhs − rhs`
        under the valuation that gives each internal variable its value, an integer); then a
        `tighten_integral` conflict (`vec![-lit]`) is valid by `int_unsat` plus
        `lemma_refutation`, and every asserted bound is implied by its literal by `same_sols`,
        `int_same_sols` and `in_qbounds`. The constant-only case (`diff.terms.is_empty()`) is
        decided directly from the constant and needs the same view.
- [x] P5.4 Simplex tableau invariant: every row `s = Σ aᵢxᵢ` is a linear identity
      implied by the permanent definitions. Pivoting preserves it. Slack caching
      (`slacks` map) reuses rows only for identical linear forms (2026-11-19).
      - **Where it lives.** The sparse matrix moved to `src/verified/sparse.rs` (`Matrix`, now
        over dashu rationals only, and `TableauSparse`; `lia/sparse.rs` and
        `lia/tableau_sparse.rs` re-export them). The tableau and its owners (`tableau`, `basic`,
        `non_basic`) moved out of `LRASolver` into a verified `Basis` (`src/verified/basis.rs`),
        together with the variable of each index, the set of variable ids seen, an exec copy of
        each slack's form, and the ghost definitions. `LRASolver` reads the rows through
        `basis.tableau()`, `basis.basic()` and `basis.non_basic()`, and changes them only
        through `Basis::from_eqs`, `add_col` (from `ensure_var`), `add_row` (from
        `add_relation`), `pivot` (from `pivot_and_update`), and `snapshot` / `restore` (the unit
        cube test). The owners in `VarInfo`, the assignment and the bounds stay in `LRASolver`,
        unverified: none of them is needed for the rows to be identities.
      - **The semantics** (spec crate `tableau.rs`, all proved). The algebra is done in Verus's
        `real`s: `rv` is the value of a `Rat`, and it turns `req` into `==` and the `Rat`
        operations into the field operations (`lemma_rv_req`, `lemma_rv_ops`), so a linear
        identity is real arithmetic rather than a chain of cross-multiplications (the earlier
        `Rat` lemmas are untouched; this is how the remaining arithmetic tasks should reason).
        `sumr` is a finite sum and `lsum` of `rel.rs` is one (`lemma_lsum_rv`).
        `lemma_row_replace` is the pivot step: with the pivot row `x_r = Σ a_c·y_c` and column
        `k`, a row `x = Σ d_c·y_c` rewritten as `t·x_r + Σ_{c≠k} (d_c − a_c·t)·y_c` with
        `t·a_k = d_k` has the same value; the pivot row itself is the case `d = e_k`
        (`lemma_unit_row`), with `t = 1/a_k`.
      - **The matrix** (`Matrix::wf`): every entry is stored in both its row map and its column
        map, with the same value, and every key is in range; the fields are private and every
        method keeps it. The pivot finds the rows to update in the *column* map, so a missing
        mirror entry would leave a row unpivoted: this is the invariant the pivot's correctness
        rests on. The view is the entries as reals (`at`), and `Matrix::pivot` is specified entry
        by entry (`pivot_at`): the pivot row becomes `1/a` and `−b/a`, every other row
        `d − b·(c/a)`, with `c/a` in the pivot column, and rows with no entry in the pivot column
        are unchanged. Its loops (the new pivot row, the pivot column `col_except`, and
        `eliminate` for each other row) are verified over `HashMap` iteration (vstd's
        prophetic `HashMap::iter` specification, under T-L1).
      - **The invariant** (`Basis::inv`). Every slack stands for a *definition* `s = Σ aᵢ·xᵢ`
        (ghost, in the order added: the rows `from_eqs` built, then one per `add_row`). Every
        row `x_b = Σ_c T[r][c]·y_c` holds under every valuation (rational values of the
        `Var`s) that satisfies all the definitions (`rows_ok`). The definitions are well founded
        (`defs_wf`): the slacks are distinct, and a definition mentions no slack of itself or of
        a later definition, because a slack's id must not have been seen before (`seen`, checked
        at run time). So a valuation of the other variables extends to the slacks, one
        definition at a time, which is how P5.5 will use the invariant.
      - **What is proved.** `from_eqs` establishes the invariant (each row *is* its definition;
        it needs distinct variable ids, which it checks); `add_col` keeps it (a zero column);
        `add_row` keeps it (the new row is the definition with every basic variable replaced by
        its own row, which is equal to it under the identities; each term's variable index and
        owner are passed as hints from `var_to_idx` and `VarInfo::owner`, and checked); `pivot`
        keeps it (`Matrix::pivot`'s entries and `lemma_row_replace`, row by row); `restore` keeps
        it (under S9 (b)). `def_matches(k, terms)` returns the slack of the `k`-th `add_row`
        definition only if that definition has the same variables, in order, and coefficients of
        equal value (`terms_req`), compared with the exec copy; `lemma_lsum_terms_req` gives the
        same value. lira's slack cache now maps a form to its definition index and reuses the
        slack only when `def_matches` confirms it, so "reused only for an identical form" holds
        whatever the `BTreeMap` returns. A temporary `assert(false)` is rejected at the end of
        `Matrix::pivot`, `Basis::pivot`, `Basis::add_row` and `Basis::restore`.
      - **New trust** (§2.1, **pending review**): the `assume_specification` of `RBig::clone`
        (T-D3; the same claim as `rbig_clone`, for the clones `Vec::clone` and `HashMap::clone`
        make when the tableau is snapshotted) and `line_with_capacity` (T-L1: a map created
        with a capacity hint is empty). New shim obligation **S9** (the basis invariant by
        encapsulation, and the unit cube test restores its own snapshot). No admit, `assume` or
        T-P1 use is added, and A3 is unchanged: the conflicts are P5.5.
      - **Soundness review.** No wrong answer was found: the sparse pivot (with its mirror maps
        and fill-in), the substitution of basic variables in `add_relation`, the zero column of
        `ensure_var` and the unit cube snapshot are correct as written. Four latent hazards,
        none reachable today, are closed: (i) lira's single-variable shortcut bounded `x` for
        any one-term form and checked that the coefficient is `1` only with a `debug_assert`, so
        a release build with another coefficient would assert the wrong bound. Normalization
        always gives `1`, so it was correct but fragile; now it is a run-time test, and any other
        coefficient gets a slack. (ii) `add_relation` substituted a term by the row
        `VarInfo::owner` named, with no check that the owner and `var_to_idx` agree with the
        basis vectors; a stale owner would have produced a row that is not an identity, and
        wrong conflicts from it. The hints are now checked (an error, never seen). (iii) The
        slack cache returned whatever slack the map held for a key; now confirmed against the
        slack's definition. (iv) A slack was checked to be new as a `Var` (id and type), so it
        could share an id with a variable of the other type; now by id.
      - **Behaviour.** The rows, pivots and answers are unchanged, with these differences:
        (i) `Matrix` is no longer generic (its unit tests use rationals). (ii) The pivot computes
        `−(b·(1/a))` and `b·(c/a)` by reference instead of cloning both operands, reads `d` by
        reference (an absent `d` gives `−b·(c/a)`, the same value as `0 − b·(c/a)`), and writes
        the new pivot row and its column entries in one pass into the emptied row map (with the
        same capacity) instead of two. (iii) `update_or_insert` checks `contains_key` before
        removing a zeroed entry (construction only). (iv) The unit cube test moves its snapshot
        back instead of cloning it a second time (one tableau clone fewer per test). (v) `add_relation` builds a vector of hints,
        and errors if a hint is wrong or the slack's id was seen; `from_eqs` errors on repeated
        variable ids (the front ends never repeat them) and builds the sparse tableau with
        `update_or_insert` per non-zero entry, as `from_tuples` did. (vi) lira: the
        single-variable shortcut tests the coefficient; the cache value is a definition index,
        and a hit costs one comparison of the form with the stored copy; each form is stored
        once more (in the basis). (vii) The basis keeps a copy of each variable and the set of
        ids (O(1) per variable).
      - Checked: `cargo verus verify` with the local build (spec 331, solver 534, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (248 pass, including the existing sparse, tableau, `LRASolver` and lira tests) and
        doctests, and the release regression suite (476 of 484 correct, 0 incorrect, the same 6
        timeouts as P5.3). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the P5.3 working tree vs this one, run
        back to back: identical per-file results (3118 unsat, 24 unknown, 620 timeout, 1 error;
        the sorted result files are identical), wall time 454.7 s vs 452.2 s. Neutral.
      - **For P5.5.** `compute_conflict` reads the conflict row through `row_entries` and the
        bounds of `variables[non_basic[c]]`; to verify it, the conflict should be computed by a
        verified `Basis` method that reads the row (`Basis::coef`), its variables (`Basis`'s own
        `vars`, which `add_col` / `add_row` push in step with `LRASolver::variables`) and their
        bounds, and returns the Farkas combination. The valuation the argument needs comes from
        an interpretation: each `VarId`'s internal variables (lira's `defs`), each quotient as
        `(div a n)` (`lemma_quotient_row`), and the slacks by their definitions in order
        (`defs_wf`); then `rows_ok` gives the row identity, `lemma_lsum_terms_req` the cached
        slack's value, P5.3 (`same_sols`, `int_same_sols`, `in_qbounds`) each asserted bound from
        its literal, and P5.1 (`lemma_qadd_mono`, `lemma_qscale_mono`) the combination. The
        bounds ↔ literals correspondence (lira's `lower_lits` / `upper_lits`, the bound trail) is
        P5.7.
- [x] P5.5 Conflict explanation (`compute_conflict`): the cited bound literals are
      infeasible over ℚ, by a Farkas argument on the conflict row. The two-literal
      bound-crossing conflict is trivial. The "cite both bounds of each variable"
      superset is fine for validity (2026-11-19).
      - **What the argument needs.** The row `x = Σ a_c·y_c` of a conflict holds under every
        valuation that satisfies the definitions (P5.4). The Farkas argument also needs two facts
        about the *current* `Q_δ` assignment, which the code relied on without checking: (1) it
        satisfies the conflict row, and (2) every cited non-basic `y_c` sits at (or past) the
        bound that blocks it. Then a valuation `y` within the cited bounds has every term
        `a_c·y_c` on the wrong side of the current `a_c·v_c`, so `y_x = Σ a_c·y_c <= Σ a_c·v_c =
        v_x < L(x) <= y_x` (below a lower bound; above an upper bound is the mirror image). (1)
        is now an invariant of the verified basis; (2) is checked when the conflict is built
        (a comparison per row entry; it is what `find_pivot_and_update`'s "no eligible
        column" test established).
      - **Where it lives.** The variable records (`VarInfo`: the value, the bounds and the owner
        of every variable) moved from `LRASolver::variables` into the verified `Basis`
        (`src/verified/basis.rs`), with transparent type specifications for `VarInfo`,
        `BoundRef` and `BoundSide`. `LRASolver` reads them through `variables()` and changes them
        only through verified methods: `Basis::update` (the old `LRASolver::update`),
        `Basis::pivot_and_update` (the value updates of the old `pivot_and_update`, then
        `pivot`, which now also exchanges the two owners, the old `swap_owners`),
        `Basis::set_non_basic_values` (the writes of `restore_assignment`, followed by
        `recompute_basics`, which values every basic variable by its row), `Basis::row_value`
        (the old `calculate_assignment`), `set_lower` / `set_upper` (the bounds), `add_col` /
        `add_row` (which now also push the new variable's record, the slack valued by its row:
        the old step 4–5 of `add_relation`), `snapshot` / `restore` (which now also save and put
        back the owners), and `from_eqs` (which takes the records and values the basic
        variables by their rows). `compute_conflict` is `Basis::conflict` on the variable's
        row. The two-bound conflict of a new bound that crosses the opposite one is decided by
        the verified `crosses_upper` / `crosses_lower`, in `assert_lower` / `assert_upper` and in
        lira's `assert_bound`.
      - **The semantics** (spec crate `farkas.rs`, all proved). A `Q_δ` value is a pair of reals
        (its parts' values, `rv`) under the lexicographic order `ple`, which is `qle`
        (`lemma_qle_ple`); `ple` is kept by sums (`lemma_sumr_ple`) and by scaling with a sign
        (`lemma_ple_scale`). `lemma_farkas_below` / `lemma_farkas_above` are the argument above
        for a row with coefficients `a`, the current column values `(vr, vi)` and a valuation
        `y`; `lemma_col_below` / `lemma_col_above` give each column's inequality from the cited
        bound and the check.
      - **The invariant** (`Basis::inv`, extended). The records are those of the basis's
        variables (`vinfo()[i].var == vars[i]`); no variable index owns two rows, two columns or a
        row and a column (`owners_distinct`, needed because a value written for one owner must
        not move another); and, unless the exec flag `vals_fresh` is off, the assignment
        satisfies every row: both its rational and its infinitesimal parts, as valuations of the
        variable indices (`vals_ok`, `rows_hold_x`). `row_holds` is now `row_holds_x` of the
        valuation's values, so one pivot lemma (`lemma_pivot_x`, the old `pivot` proof) serves the
        definitions' valuations and the assignment. `lemma_shift_rows` is `update`: moving a
        non-basic variable by `d` and each basic one by `T[r][c]·d` keeps every row;
        `pivot_and_update` is that step with `d = θ`, where `a·θ = val − x_b` gives the pivot
        row's basic variable exactly `val`. `lemma_add_col_x` / `lemma_add_row_x` are the zero
        column and the slack valued by its row. `restore` turns `vals_fresh` off (it puts back
        older rows without touching the values), and `recompute_basics` turns it on.
      - **What is proved.** `Basis::conflict(row)` returns, when `Ok`, bounds that are
        `infeasible`: no rational valuation `y` satisfying the definitions satisfies every cited
        bound, where `y` satisfies `BoundRef { var, side }` if `y(var)` (as `y(var) + 0δ`) is
        within the `side` bound of every variable record with that variable (`cited_sat`). It
        errors if the row's basic variable is within its bounds, if a cited non-basic variable is
        not at its bound, or if the assignment was not recomputed since a `restore`. A zero
        coefficient (never stored by the sparse matrix) is cited as before, unchecked; it adds
        nothing to the row. `lemma_infeasible_superset`: citing more bounds keeps them
        infeasible (the incremental front end cites both bounds of each variable).
        `crosses_upper(b, l)` returns `true` only if no `Q_δ` value is both `>= l` and `<= U`
        (`crosses_lower` symmetrically). A temporary `assert(false)` is rejected after
        `lemma_conflict` in `Basis::conflict`, in `lemma_conflict` itself, after the
        per-column check of `conflict`, after the column shift of `update` and of
        `pivot_and_update`, and at the end of `recompute_basics`; one at the start of
        `lemma_farkas_below` is rejected too (its hypotheses are not contradictory).
      - **No new trust.** No trusted item, admit, `assume`, T-P1 use or shim obligation is added
        (the type specifications are transparent and checked; the dense-tableau helpers
        `dense_row_value`, `dense_shift_col`, `dense_coef`, `dense_conflict` and
        `solver_error_of` are `external_body` with no claim, like the dense helpers of P5.4).
        S9 (in the P1.8 list) is restated for the records. A3 is unchanged: the backend's conflicts are
        still admitted, because the bounds ↔ literals correspondence (`lower_lits` /
        `upper_lits`, P5.7), the permanent bounds of the quotient rows, and branch-and-bound
        (P5.6) are not verified yet.
      - **Soundness review.** No wrong answer was found: the assignment does satisfy every row
        through `update`, `pivot_and_update`, `add_relation`, `restore_assignment` and the
        rounding heuristic, and `find_pivot_and_update` declares a row infeasible only when
        every non-basic variable of the row is at its blocking bound (`at_upper` / `at_lower`
        are exact comparisons). Hazards closed: (i) `compute_conflict` cited the bound of the
        variable it was given but read the row from that variable's (unverified) owner field;
        it now cites the basic variable the basis has for the row. (ii) The rounding heuristic
        undid a failed rounding by writing back a snapshot of *every* value, correct only
        because `update` never changes the rows; it now moves each rounded column back with
        `update`, in reverse order (exact arithmetic, so every value returns to what it was),
        which is verified. (iii) Between the unit cube test's `restore_tableau` and its
        `backtrack`, the assignment is the one of the post-solve basis; it still satisfies the
        restored rows (both bases are equivalent), but nothing checked it, and if `backtrack`
        were a no-op (`set_backtrack` takes no snapshot when the solver is `Unsat`) it would
        never be recomputed. That case is unreachable today (both callers clear the `Unsat`
        state first); a conflict asked for in that state is now an error rather than an
        unchecked answer. (iv) `from_eqs` accepted records with any values (always zero in
        practice) without making the basic ones satisfy their rows; it now computes them.
      - **Behaviour.** The pivots, values and answers are unchanged, with these differences:
        (i) `pivot_and_update` computes `1/a` with `rbig_div(1, a)` instead of dashu's `inv()`
        (the same value), and errors instead of panicking on an out-of-range or zero entry;
        (ii) `update` errors on a bad column (`LRASolver::update` still panics, through
        `expect`); (iii) `restore_assignment` collects the new non-basic values in a vector
        before writing them (one allocation); (iv) the rounding heuristic saves only the rounded
        columns' values and undoes the rounding with `update`s instead of restoring every value;
        (v) `from_eqs` computes the basic variables' values from their rows (sparse tableau
        only); (vi) the conflict checks each cited non-basic variable's bound (one comparison
        per row entry) and the `vals_fresh` flag; (vii) the unit cube test's owner snapshot moved
        into `Snapshot`.
      - Checked: `cargo verus verify` with the local build (spec 353, solver 587, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (248 pass, including the `LRASolver` tests of `update`, `pivot_and_update`,
        backtracking, rounding and the unit cube test) and doctests, and the release regression
        suite (476 of 484 correct, 0 incorrect, the same 6 timeouts as P5.4). Not run: the pinned
        Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the P5.4 commit vs this working tree, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error; the sorted result files are identical),
        wall time 451.6 s vs 451.5 s. Neutral.
      - **For P5.6–P5.8.** What the backend's conflict clause needs on top of
        `Basis::infeasible`: (a) a valuation of lira's internal variables from an interpretation
        (each `VarId`'s affine form, each quotient as `(div a n)`, the slacks by their
        definitions in order, `defs_wf`) satisfies the definitions, and (b) every cited bound
        is implied by the literal lira cites for it (`lower_lits` / `upper_lits`), or is a
        permanent bound (a quotient row's, valid by `lemma_quotient_row`). `cited_sat` asks for
        the bound of *every* record with the cited variable; making the variable ids distinct
        (`add_col` does not check it; `from_eqs` and `add_row` do) would make that one record.
        Branch-and-bound (P5.6) combines conflicts of `solve_with_bound_conflict` under its
        branch bounds; the partial-trail check (P5.8) calls the same `solve`.
- [x] P5.6 Integer reasoning: the unit-cube test and rounding only ever produce `Sat`,
      so they need no soundness proof for `unsat`. **Branch-and-bound conflict
      resolution** (`lira_solver.rs`): by induction on the B&B tree, the
      resolved conflict (floor conflict minus `U(x)` ∪ ceil conflict minus `L(x)`) is
      integer-infeasible, using `x ≤ k ∨ x ≥ k+1` for integer `x` (2026-11-19).
      - **The gap.** The resolution is only sound relative to *which* bounds each conflict is
        about: a child's conflict cites bounds of the child (the node's, with the branch side of
        `x` replaced), and dropping `U(x)` is right only if the floor child's `U(x)` *is* the
        branch bound `x <= k`, the only bound of `x` on that side, and the bounds are the node's
        again when the ceil child runs. The old code got all three from unverified bookkeeping:
        the LRA solver's bound trail (`assert_upper` / `backtrack`), the claim that a branch
        bound is always strictly tighter (true only if the unverified `calculate_d0` keeps the
        instantiated model within its bounds), and one record per variable (`add_col` did not
        check it).
      - **Where it lives.** The search's bounds and conflicts moved into the verified `Basis`
        (`src/verified/basis.rs`), as a stack of `BranchNode`s (`Branching`): the branch
        variable's record and floor bound `k`, which child is current, whether its bound is in
        place (and the bound it replaced, moved out and back with `core::mem::swap`), the floor
        conflict, and ghost copies of the node's, the child's and the floor child's bounds.
        `LIRASolver` keeps only the search control (stages, depths, the LRA backtrack levels,
        which now only restore the assignment) and calls, through one-line `LRASolver`
        wrappers: `branch_push` (open a node on `x` with `k`, at the current bounds or as the
        current child of the top node), `branch_install` (put the next child's bound `x <= k` or
        `x >= k + 1` in place, moving a non-basic `x` onto it as `assert_*` did; `false` if it
        crosses the opposite bound, which prunes the child with `{L(x), U(x)}`; a bound no tighter
        than the existing one is not asserted, and the child's bounds are then the node's),
        `branch_leaf` (the child's relaxation is infeasible at a row: its `Basis::conflict` is the
        child's conflict), `branch_restore` (put the replaced bound back), `branch_combine`
        (fold the child's conflict into the node: `Ceil`, `Up`, or `Root(conflict)`) and
        `branch_abort` (put every bound back; on a solution, the budget, or an error). The
        per-child solve is the new `LRASolver::solve_relaxation`, which returns the infeasible row
        instead of computing a model or a conflict.
      - **The semantics** (`src/verified/branch.rs`, all proved; plus `lemma_qd_int_split` in the
        spec crate's `qdelta.rs`: an integer is `<= k` or `>= k + 1`). A conflict `c` of bounds
        `st` (one `Bounds<QDelta>` per record) is `int_inf`: no integer valuation (`int_val`, an
        integer value for every `Int` variable) that satisfies the definitions satisfies every
        bound `c` cites in `st` (`sat_in`: the cited side of every record with that variable). A
        child's bounds are `set_side(node, i, ceil, Some(q))`. `lemma_drop_branch`: a child's
        conflict that does not cite the replaced bound (`branch_ref`) is the node's.
        `lemma_resolve`: with `x` an `Int` variable of exactly one record (`unique_at`), `qf ≡ k`
        and `qc ≡ k + 1`, the floor conflict without `U(x)` and the ceil conflict without `L(x)`
        are the node's (a valuation satisfying them has `x <= k` or `x >= k + 1`, and so satisfies
        every bound one child cites). `lemma_crossed`: a crossing branch bound gives the child the
        conflict `{L(x), U(x)}`. `lemma_int_inf_superset`: citing more keeps a conflict.
      - **The invariant** (`Basis::inv`, extended with `br_ok`, opaque, and `ids_distinct`):
        every open node is `node_ok` (its variable is an `Int` variable of a record; the current
        child's bounds are the node's with the branch bound, `≡ k` or `≡ k + 1`, in place, or the
        node's; the saved bound is the node's; the floor conflict is `int_inf` of the floor
        child's bounds); each node below the top has its current child open as the next node;
        the pending conflict is `int_inf` of the top node's current child; and, unless the search
        is marked stale, the records' bounds are the top node's (its child's, if the bound is in
        place). The variable ids are distinct: `add_col` now checks that the id was not seen
        (`from_eqs` and `add_row` already did). Every `&mut` method keeps the invariant
        (`lemma_br_keep` for those that change only values, owners or rows). A bound changed by
        `set_lower` / `set_upper` while a node is open marks the search stale (`tainted`): it can
        then only fail, never answer. `add_col` / `add_row` fail while a node is open. The branch
        methods check the order they are called in, and fail out of order.
      - **What is proved.** `branch_combine` returns `Root(c)` only with `int_infeasible(c)`: no
        integer valuation satisfying the definitions satisfies the bounds `c` cites among the
        **current** bounds, which are again those the search started from (no node is open).
        `lemma_infeasible_int`: a rational conflict (`Basis::infeasible`, the root relaxation's
        and every leaf's) is an integer one. `lemma_int_infeasible_superset` is the front end's
        "both bounds of each variable". A temporary `assert(false)` is rejected at the end of
        `lemma_resolve`, at the start of `lemma_crossed`, after `lemma_resolve` and before the
        `Root` answer in `branch_combine`, in `bref_key`, in `branch_abort`'s loop, and at the end
        of `lemma_qd_int_split`.
      - **No new trust.** No trusted item, admit, `assume`, T-P1 use or shim obligation is added.
        The code uses vstd's specification of `core::mem::swap` (T-V), FxHash sets of `usize`
        (T-L1) for deduplicating the resolved conflict, and the existing dashu wrappers. A3 is
        unchanged: the conflicts the backend returns are still admitted (the bounds ↔ literals
        correspondence is P5.7).
      - **Soundness review.** No wrong answer was found. The three facts the old resolution
        relied on hold today: the trail restores the bounds; a branch bound is installed (and if
        it is not, because the existing bound is already `<= k`, the ceil child `x >= k + 1`
        always crosses that bound, and its conflict `{L(x), U(x)}` puts `U(x)` back into the
        resolvent, so the result was still a valid conflict); and the front ends never repeat a
        variable id. Closed: (i) the dependence on `calculate_d0` and on the crossing accident in
        (ii): a node whose branch bound is not in place now takes its child's conflict as is;
        (iii) a variable with two records (one id, two types) would have made "drop `U(x)`" drop
        a bound of the other record: `add_col` now rejects a repeated id; (iv) an error inside
        branch-and-bound left the branch bounds asserted (on the trail, until the SAT layer
        backtracked; the incremental front end panics on errors, so this never mattered): they are
        now put back at once. The empty-conflict `assert!` is now an error; it cannot fire (the
        all-zero valuation satisfies the definitions and the integrality).
      - **Behaviour.** The branching (variable, bounds, order), the conflicts (as sets) and the
        answers are unchanged, with these differences: (i) branch bounds go through the basis
        instead of `assert_upper` / `assert_lower` and the LRA bound trail (same values, same
        LIFO order; `set_backtrack` / `backtrack` still restore the assignment around each
        child); (ii) a node whose branch bound is no tighter than the existing one is pruned by
        that child's conflict without exploring the other (unreachable, see above); (iii) the
        ceil bound is `floor + 1` rather than `val.ceil()` (equal, `val` is not an integer);
        (iv) conflicts are vectors inside the search, the resolvent is deduplicated through an
        FxHash set of `id·4 + type·2 + side` keys, and the root's is collected into the same
        `Conflict<BoundRef>` set; (v) the per-child solve (`solve_relaxation`) no longer builds a
        model or a conflict that branch-and-bound ignored; (vi) `add_col` checks the id, and
        `add_col` / `add_row` fail during a search (never seen); (vii) the "conflict independent
        of …" debug messages are now "node pruned". Three new unit tests: every bound is put back
        after an infeasible and a feasible search; a no-tighter branch bound keeps the existing
        `U(x)` in the conflict; out-of-order branch calls fail.
      - Checked: `cargo verus verify` with the local build (spec 354, solver 617, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (251 pass, including the three new ones and the existing branch-and-bound tests)
        and doctests, and the release regression suite (476 of 484 correct, 0
        incorrect, the same 6 timeouts as P5.5). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the P5.5 commit vs this working tree, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error; the sorted result files are identical),
        wall time 451.5 s vs 451.8 s. Neutral.
      - **For P5.7–P5.8.** The backend's conflict is `Basis::int_infeasible` of the bounds when
        `LIRASolver::solve` returns (the root relaxation's `Basis::infeasible` gives it by
        `lemma_infeasible_int`). What remains for the clause: (a) a valuation of lira's internal
        variables from an interpretation satisfies the definitions **and is integral on every
        `Int` variable, slacks included**. The slacks of lira are `Int`, so their definitions must
        have integer coefficients over `Int` variables. Today that rests on `make_integral`
        clearing denominators (P5.3 proved only that its lcm is positive) and on the quotient
        rows' integer coefficients; a check in `Basis::add_row` that an `Int` slack has integer
        coefficients over `Int` variables would make it an invariant. (b) Every bound the conflict
        cites at the root is implied by the literal lira cites for it (`lower_lits` /
        `upper_lits`), or is a permanent bound (a quotient row's, valid by
        `lemma_quotient_row`); `lemma_int_infeasible_superset` covers citing both bounds of each
        variable. (c) The partial-trail check (P5.8) calls `LRASolver::solve`, whose conflict is
        `Basis::infeasible`.
- [x] P5.7 Backtracking (bounds tokens) preserves the "asserted bounds ↔ trail
      literals" correspondence, which explanations rely on (2026-11-20).
      - **The gap.** A conflict clause cites, for each bound a conflict rests on, the literal
        that "set" it. The old code kept that correspondence in two parallel structures kept in
        sync only by convention: the LRA solver's bound trail (`old_lower_bounds` /
        `old_upper_bounds`, by backtrack level) restored the *bounds*, and the incremental front
        end's `lower_lits` / `upper_lits` with their own undo trail (`bound_trail`, by decision
        level marks) restored *which literal* each bound came from. Nothing tied a literal to the
        bound it was cited for: any bound change one side made and the other did not mirror (the
        unit cube test's tightenings, a no-op backtrack) would have let a clause cite a literal
        for a bound it does not imply.
      - **Where it lives.** Both structures are gone; the verified `Basis`
        (`src/verified/basis.rs`) now keeps, next to each record's bounds, a `Reason` for each
        side (`Why::Lit(l)` with, as ghost state, the relation of `l`'s constraint;
        `Why::Permanent` for a definitional bound, whose relation joins the ghost set of
        permanent relations; `Why::Untracked`, which claims nothing), and the bound trail
        itself: an entry holds the bound *and* its reason as they were before a tighter bound
        replaced them, so backtracking (`Basis::relax_above`, the old `relax_bounds_above`) puts
        both back at once. Bounds go in through `Basis::assert_rel` (a relation with a reason,
        on a variable checked to stand for its terms) and `Basis::assert_untracked` (the old
        `assert_lower` / `assert_upper` body, for the unit cube test, the from-scratch front end
        and tests). The incremental front end (`lira.rs`) keeps only the decision-level control
        (`lra_tokens`, `lits_by_level`, the permanent rows to re-assert); its constraint path is
        `prepare` (verified: the constant-only case, `normalize`, `tighten_integral`,
        `to_qdelta_bounds`) followed by `LRASolver::assert_rel`, and its conflict clauses are
        `Refutation`s built by verified code: the crossing of two bounds (`assert_rel`), a
        constraint with no integer solution (`prepare`), and the last conflict of the simplex or
        branch-and-bound (`Basis::explain`, through `LRASolver::explain_conflict`). The basis
        keeps that last conflict itself (`Basis::conflict_at_root`, and the `Root` of
        `branch_combine`) for as long as the bounds are those it was found for (any bound or row
        change clears it), so the integer-infeasibility proved in P5.5/P5.6 reaches the clause
        without passing through unverified code.
      - **The semantics** (`basis.rs`, all proved). A reason *justifies* the `side` bound `b`
        of `x` (`justifies`) if every integer valuation that satisfies the definitions and the
        reason's relation satisfies the bound. A `Refutation` (type invariant, checked by Verus
        wherever one is built) has a clause that negates every literal it cites, and the cited
        literals' relations have no common integer solution that satisfies the definitions and
        every permanent relation (`refutes`). A `NormRel` (type invariant) is a relation with the
        same integer solutions as the constraint's relation, and `Q_δ` bounds that a rational
        value of its terms meets exactly when it satisfies the relation (from P5.3's
        `same_sols`, `int_same_sols` and `to_qdelta_bounds`).
      - **The invariant** (`Basis::inv`, extended with `rs_ok`, opaque): every bound at the root
        of the search (the records' bounds, or the root node's while a branch-and-bound search is
        open) and every trail entry is justified by its reason; literal reasons are negatable
        (`≠ 0`, `≠ i32::MIN`), permanent ones are permanent relations; the last conflict, if any,
        is `int_infeasible` with no search open. Every `&mut` method keeps it (`lemma_rs_keep` /
        `lemma_rs_frame` for those that change no bound or reason; `lemma_rs_grow` for
        `add_col` / `add_row`, which add an untracked record and possibly a definition, which only
        strengthens a justification). P5.6's `tainted` flag is gone: no bound can change while a
        node is open (`assert_*` errors, `relax_above` closes the search first, `set_lower` /
        `set_upper` no longer exist), so the search's root bounds are always the records' bounds
        again when it closes, which `pop_top` and `branch_combine` now prove.
      - **What is proved.** `assert_rel` asserts each side only with a reason that justifies it:
        it checks that the variable stands for the relation's terms (`stands_for`: the variable
        itself, as `1·x`, or the slack whose definition `def_matches` the terms), and then the
        `NormRel` invariant gives the bound (`lemma_norm_side`). Its crossing conflict cites the
        new literal and the opposite bound's literal (none if that bound is permanent; an error if
        it has no reason), and refutes (`lemma_crossing`, from `crosses_upper` /
        `crosses_lower`). `relax_above` restores justified pairs. `explain` cites both reasons of
        every variable of the last conflict (an error if a cited bound has no reason, or a hint
        names the wrong record), each literal once, in increasing order (`insert_sorted`), and
        refutes (`lemma_explain`: under a valuation satisfying all the cited relations and the
        permanent ones, every bound of those variables holds, so the conflict would not be an
        integer conflict). A temporary `assert(false)` is rejected at the end of `put_bound`'s
        tighter case, in `relax_above`'s loop, in `lemma_explain`, `lemma_crossing`,
        `lemma_norm_side` and `lemma_stands`.
      - **No new trust.** No trusted item, admit, `assume`, T-P1 use or shim obligation is added
        (vstd's `Vec::insert` / `as_slice` specifications and type invariants are T-V; S9 is
        restated for the reasons). A3 is unchanged. What the arithmetic conflicts still need
        before they leave A3: (a) the valuation of lira's internal variables from an
        interpretation (P5.6 (a): each `VarId`'s affine form, each quotient as `(div a n)`, the
        slacks by their definitions) satisfies the definitions and is integral; (b) the relation
        a literal cites (`mk(diff.monomials(), c)` in `try_push_constraint`) holds under that
        valuation whenever the literal is true, which needs `expr_to_affine` (the `VarId` →
        `Affine` map) verified against the translator's `con_ok`; (c) every permanent relation
        (a quotient row's) holds under it (`lemma_quotient_row`).
      - **Soundness review.** No wrong answer was found. Hazards closed: (i) the unit cube test
        tightens bounds with `assert_lower` / `assert_upper` and undoes them with `backtrack`,
        which is a no-op when `set_backtrack` was (an `Unsat` LRA state); the tightened bounds
        would then have stayed, and a later conflict would have cited the variable's literal from
        `lower_lits` for a bound tighter than that literal implies, a wrong clause. Unreachable
        today (`LIRASolver::solve` clears the `Unsat` state before the test); now such a bound
        is untracked, and a conflict resting on it is an error. (ii) A literal was cited for a
        variable's bound without any check that the bound was the one the literal set (the two
        trails' synchrony); now they are one record. (iii) A crossing with a bound that has no
        literal panicked (`expect`); a permanent opposite bound now gives the clause of the new
        literal alone (unreachable: permanent slacks are dedicated to their rows).
      - **Behaviour.** The bounds, values, pivots, clauses (as sequences: the explained clause is
        the sorted, deduplicated negated literals, a crossing `[-lit, -other]`, a lone
        constraint `[-lit]`) and answers are unchanged, with these differences: (i) one bound
        trail for both sides instead of two (popping restores the same bounds); (ii) asserting a
        bound while a branch-and-bound node is open is an error, and relaxing one closes the
        search first (neither happens); (iii) a conflict citing a bound with no reason is an
        error (lira panics) instead of a clause (never seen); (iv) a crossing of a permanent bound
        gives `[-lit]` instead of a panic (never happens); (v) each assertion checks that the
        variable stands for the form (for a slack, one more comparison of the form with its
        stored definition); (vi) a permanent row's two relations are rebuilt (its terms cloned)
        each time it is (re-)asserted; (vii) the explained clause is built by binary insertion
        into a sorted vector instead of a `BTreeSet`; (viii) a constant-only constraint builds
        its `Rel` before it is decided. Three new unit tests: an untracked bound cannot be
        explained; bounds and their literals backtrack together (and the variable must stand
        for the terms); a crossing of a permanent bound cites only the literal (and a wrong
        definition index is rejected).
      - Checked: `cargo verus verify` with the local build (spec 354, solver 652, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (254 pass, including the three new ones and the existing lira backtracking,
        shared-slack, `div`/`mod` and unit cube tests) and doctests, and the release regression
        suite (476 of 484 correct, 0 incorrect, the same 6 timeouts as P5.6). Not run: the pinned
        Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the P5.6 commit vs this working tree, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error; the sorted result files are identical),
        wall time 452.2 s vs 451.7 s. Neutral.
      - **For P5.8–P5.9 and A3.** The partial-trail check (`try_check_partial_trail`) already
        goes through `LRASolver::solve`, `Basis::conflict_at_root` and `explain_conflict`, so its
        clause is a verified `Refutation` like the final check's; P5.8 is mostly the bookkeeping
        that it is the same object. Discharging A3 for both then needs (a)–(c) above; the natural
        shape is a verified `lira` push path whose ghost state records, per literal, the
        translator's `Con` and the relation pushed, with a lemma that an interpretation in which
        the literal holds gives a valuation in which the relation holds, and the same for the
        permanent relations.
- [x] P5.8 The partial-trail check (`check_partial_trail`) reuses P5.5 (2026-11-20).
      - **The path.** `cadical_propagator.rs::check_partial_arithmetic_trail` →
        `ArithTranslator::check_partial_trail` → `LiraIncrementalState::try_check_partial_trail`,
        which returns either the conflict pending from a push (a `Refutation` from
        `Basis::assert_rel` or `prepare`), or, after a batch of
        `PARTIAL_CHECK_ASSERTION_BATCH` constraints, the result of the rational relaxation
        (`LRASolver::solve`): for an infeasible one, `LRASolver::compute_conflict` →
        `Basis::conflict_at_root` keeps the Farkas conflict (P5.5, `infeasible`, hence
        `int_infeasible` by `lemma_infeasible_int`) and `conflict_clause` →
        `LRASolver::explain_conflict` → `Basis::explain` builds the `Refutation` (P5.7). The
        final check (`try_check`) takes its clause from the same two places
        (`pending_clause`, `conflict_clause`); only its solve differs (`LIRASolver::solve`, whose
        conflict is the root relaxation's or branch-and-bound's `Root`). Both clauses then go
        through `queue_theory_clause` to the admitted `push_theory` (A3).
      - **What is proved (new).** (i) `Basis::conflict_at_root` ensures that, with no
        branch-and-bound node open, the conflict it returns is the one the basis keeps
        (`last_s() == Some(c)`), and keeps the depth; `last_conflict` exposes `last_s`, and
        `explain` succeeds only when there is a last conflict. So the clause of an infeasible
        solve at the root explains *that* solve's conflict, not an older one. (ii) The
        `Refutation` type invariant gains `only_cited`: every literal of the clause is the
        negation of a cited literal (with `is_cited`; `insert_sorted` now also ensures it adds
        nothing but `x`, `cite` and the `explain` loop keep it, `lemma_crossing` and `single`
        establish it). Together with the old half (every cited literal's negation is in the
        clause), the clause is exactly the negated cites, which A3's discharge needs: a
        clause literal outside the cites would not be covered by the translator's `con_ok`
        records. A temporary `assert(false)` is rejected in `lemma_only_cited_prefix` and at the
        end of `conflict_at_root`.
      - **Code.** `try_check_partial_trail` errors if a branch-and-bound search is open
        (`branch_depth() != 0`), where `conflict_at_root` would not record the conflict and
        `explain` would explain an older one or fail; a full check closes every search it opens
        (`branch_iterative` aborts on every exit), so this never happens. The pending-conflict
        clause is read through one helper (`pending_clause`) by both checks.
      - **No new trust.** No trusted item, admit, `assume`, T-P1 use or shim obligation is
        added; S9 is unchanged. A3 is unchanged.
      - **Soundness review.** No wrong answer was found on the partial-trail path. Observations:
        (i) before this change the partial check relied, unchecked, on no branch-and-bound
        node being open when it solved; an open node would have given a stale (still sound,
        by the basis invariant) or missing explanation; now it is an error. (ii) Before
        `only_cited`, a `Refutation` could in principle have carried literals it did not cite
        (none of its constructors added any): still a valid clause if those literals were
        known, but not one A3's discharge could account for. (iii) The partial check does not
        drain the e-graph merges first (the final check does); it sees fewer constraints, which
        is sound for conflicts. (iv) Out of scope: the Z3 incremental backend's
        `check_partial_trail` is not on the verified configuration.
      - **Behaviour.** Bounds, values, pivots, clauses and answers are unchanged; the only new
        run-time work is one `branch_depth()` comparison per partial solve. One new unit test:
        the partial check and the following full check give the same clause for a conflict of
        the rational relaxation.
      - Checked: `cargo verus verify` with the local build (spec 354, solver 653, 0 errors;
        the `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (255 pass, including the new one) and doctests, and the release regression suite
        (476 of 484 correct, 0 incorrect, the same 6 timeouts as P5.7). Not run: the pinned
        Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the P5.7 commit vs this working tree, run
        back to back (both `--no-default-features` release builds): the same per-file results
        except one file (`anvil/…fluentbit_config__proof__liveness__proof.6.smt2`) that timed out
        in the baseline run and was `unsat` in this one (3119 unsat, 24 unknown, 619 timeout, 1
        error); run alone it takes 9.2 s with both binaries, so it is at the 10 s limit and the
        change is noise. Wall time 450.8 s vs 450.6 s. Neutral.
      - **For P5.9 and A3.** Both arithmetic clause paths now end in a `Refutation` whose clause
        is exactly its negated cites. Discharging A3 for them needs (a)–(c) of P5.7, and a
        verified hand-off of the `Refutation` (rather than its `Vec<i32>`) through
        `PartialCheckResult` / `ArithCheckResult` to a proved push in the translator, like
        `Glue::push_proved` for the e-graph conflicts.
- [x] P5.9 Nelson–Oppen trichotomy `x<y ∨ x>y ∨ x=y` is valid. This is trivial, but its
      atoms must be Int-sorted terms (P0.3). (2026-11-20.)
      - **Where it lives.** `src/verified/trichotomy.rs` (verified): `trichotomy_clause(ss, x,
        y)` (the former `nelson_oppen_trichotomy_terms` plus the body of
        `emit_trichotomy_for_pair`) reads the two terms (`TermTable::get_term`), checks that both
        have sort `Int` (`term_sort`, T-Y7, against `mk_int_sort`), builds `(< x y)`, `(> x y)`
        (`mk_app` with `mk_qid_lt` / `mk_qid_gt` and the `Bool` annotation) and `(= x y)`
        (`mk_eq`), registers them as dynamic terms (`ss_insert_predecessor(…, true)`), gives
        them literals (`CNFCache::new_var_for_term`, the former `get_or_allocate_lit_for_term`:
        lookup, else a fresh variable), and returns a `ClauseBuf` with the one proved clause
        `[lt, gt, eq]`, or `None` (nothing built) if a term is not an `Int`.
        `arithmetic/nelsonoppen.rs::nelson_oppen_trichotomy` keeps the once-per-pair
        bookkeeping (`nelson_oppen_ineq_literals`); `emit_trichotomy_for_pair` queues the clause
        with `queue_proved_clause` (proof tracer, then `Glue::push_proved`, no admit) instead of
        `queue_theory_clause` (A3).
      - **What is proved.** `lemma_trichotomy_valid`: literals that stand for `(< a b)`,
        `(> a b)` and `(= a b)` of two `Int`s `a`, `b` make a valid clause (in a well-formed
        interpretation both values are integers, `lemma_eval_has_sort`; the comparisons are
        `cmp` of the values, `lemma_cmp_pair_holds`; equal integers are equal values).
        `lemma_atoms_wf`: the three atoms are formulas (the `wf_formula` obligation of
        `new_var_for_term`). The views of the built terms come from `lemma_view_arith_app`
        (`<` / `>` are `Lt` / `Gt`, `lemma_lt_gt_names`) and `lemma_view_eq`. A temporary
        `assert(false)` is rejected at the end of `trichotomy_clause` and of
        `lemma_trichotomy_valid`.
      - **Trust.** T-Y3 grows by three wrappers (**pending review**): `mk_int_sort` now
        promises the sort `Int` (`is_int_sort_repr`), and `mk_qid_lt` / `mk_qid_gt`. A new shim
        obligation S10 (`tri_ok`, `ss_ok`): the pair's terms are closed terms of the fragment;
        their `Int` sort is checked, not assumed. No admit, `assume` or T-P1 use is added. A3
        loses the trichotomy caller (5 left).
      - **Soundness review.** No wrong answer was found. The trichotomy is valid only for
        `Int`s: `<` / `>` read values as integers (`as_int`) while `=` compares the values, so
        for two distinct values of another sort (or of `Real`, rejected up front) all three atoms
        could be false. The old code relied, unchecked, on the probe pairs being `Int` terms
        (true: they come from `arithmetic_terms`, which `register_arithmetic_and_quantifier`
        fills only with `Int`-sorted terms); now a non-`Int` pair gets no clause. Observation:
        the old code reused an atom's literal by uid only, like the new one (no orientation
        lookup for `(= y x)`, unlike `make_eq`); a duplicate literal for `(= y x)` is sound
        (both denote their own atom), only less sharing.
      - **Behaviour.** The term allocations, registrations, literal allocations, clause and
        its order are unchanged; new: two `get_sort` calls and an `int_sort` lookup per emitted
        pair (once per pair), and the clause is queued as proved. Two new unit tests
        (`nelsonoppen.rs`): the clause of two `Int`s is `[(< x y), (> x y), (= x y)]`, emitted
        once; a pair of terms of an uninterpreted sort gets none.
      - Checked: `cargo verus verify` with the local build (spec 354, solver 657, 0 errors;
        the `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (257 pass, including the two new ones) and doctests, and the release regression
        suite (476 of 484 correct, 0 incorrect, the same 6 timeouts as P5.8). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the P5.8 working tree vs this one, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error; the sorted result files are identical),
        wall time 450.7 s vs 450.8 s. Neutral.
      - **Phase 5 status.** Every task is done; what remains for the arithmetic clauses is A3
        for the partial-trail and final conflicts: (a)–(c) of P5.7 (the valuation of lira's
        variables from an interpretation, the literal → relation link `expr_to_affine`, the
        permanent quotient rows) and a verified hand-off of the `Refutation` to a proved push,
        as noted under P5.8.

### Phase 6: Datatypes (M)

- [x] P6.1 Eager axioms (`axioms.rs`): `is-C(C(t̄))`, `sel_i(C(t̄)) = t_i`, and "some
      tester holds" for non-recursive datatypes. (2026-11-23.) **A2 is discharged.**
      - **Where it lives.** `src/verified/dt_axioms.rs` (verified): `datatype_axioms(ss, t,
        sort, …, out)` is `find_datatype_axioms` as the side constraints reach it, and
        `side::side_constraints` calls it in place of the unverified hook `ss_datatype_axioms`
        (removed). For `t` of datatype sort `d` it adds the CNF (`side::axiom_cnf`: NNF,
        `insert_predecessor`, `cnf_valid`) of: `((_ is C_k) t)` if `t`'s head is `C_k`, and the
        split `(or ((_ is C_1) t) … ((_ is C_n) t))` (the one tester if `n = 1`), both only if
        `d` is not recursive (`exactly_one_tester`, formerly `learn_exactly_one_tester_clause`);
        and, for `t = (C_k a_1 … a_m)`, `((_ is C_k) t)` (`tester_for_ctor_app`) and every
        `(= (sel_j t) a_j)` (`selector_ctor`, encoded from the equation itself as before:
        `axiom_cnf_raw`). The bookkeeping (`datatype_axioms_applied`, `term_constructors`, the
        base-case tester literals, statistics) goes through T-S2 hooks. The eager
        `(=> ((_ is C) t) (= t (C (sel_1 t) …)))` axioms are added only without `--lazy-dt`,
        which cannot happen (S11): that branch calls the unverified `ss_eager_ctor_selectors`
        (`requires false`) and stays for P6.2. `find_datatype_axioms` itself is kept for the
        `--ddsmt` pattern constraints (`preprocess.rs`), and `learn_exactly_one_tester_clause`
        for the deferred split (`occurs_check.rs`, A3, P6.2), which now shares the base-case
        helpers (`base_case_uids`, `push_base_case_lits`) with the verified code.
      - **What is proved.** Over finite constructor trees: `lemma_tester` (a tester is a
        formula, true exactly when the value is built by its constructor), `lemma_ctor_value`
        (a term headed by `C_k` has a value built by `C_k`), `lemma_tester_or` (every value of
        sort `d` is some `Ctor(d, c, _)` with `c < n`, `lemma_eval_has_sort`; `n ≥ 1` by the
        well-founded base case of `wf_sig`, `lemma_has_ctor`, so the split is never the empty
        `or`), and `lemma_selector` (`sel_j` of `Ctor(d, k, vs)` is `vs[j]`; the constructor's
        arity is its number of fields, from the application's well-sortedness, so `j` is in
        range and `a_j` has the field's sort). The symbols come from `dec_matches` (T-S3) and
        `wf_sig`'s symbol table (`lemma_decl_syms`). A temporary `assert(false)` is rejected in
        `datatype_axioms` and in `lemma_selector`.
      - **Closing A2.** `side_post` now also says every appended clause is proved
        (`proved_from`), so `Glue::inv` keeps the side buffer fully proved
        (`side.proved_from(0)`) and `SkolemBatch::wf` its definitional clauses
        (`rest.proved_from(0)`, through `extend_guarded`). The three A2 `assume`s are gone:
        `add_buffered` and `push_skolem_batch` need nothing new, and `push_buffered` requires
        `b.proved()[j]` (S12). The side-constraint chain needs `wf_sig` of the viewing
        signature (from `Glue::lemma_wf_sig` at `Glue::side_constraints`, carried by
        `InstanceTerms::wf` for `instance_side`, and `lemma_skolem_wf_sig` in
        `skolem_clauses`) and `lazy_dt` (S11). `bool_subterm` now also returns the sort of its
        term's view (from `term_sort`, T-Y7).
      - **Trust** (**pending review**): T-S3 (new: `ss_datatype_dec` and `dec_matches`), the
        T-S2 bookkeeping hooks (`ss_frame`), `mk_is_symbol` (T-Y3), `str_eq` (T-Y4), and the
        T-P1 use `no_constructor`. The transparent type specifications of `DatatypeDec` and
        `ConstructorDec` add no trust. New shim obligations S11 (`lazy_dt`) and S12 (instance
        buffers are proved). Admits: **1 choke point, 1 `assume`** left (A3).
      - **Soundness review.** No wrong answer was found. (1) *The trust in T-Y7 is broader
        than its justification.* yaspar lets a logic without `Ints` redefine `+`, `-`, `<=`, …
        as uninterpreted functions (`(set-logic QF_UF) (declare-fun + (U U) U)` is accepted),
        while `view` reads those names as `Int` operators. For such an input `input_ok` is
        false (the view is ill-sorted), so the theorem says nothing about it; the solver
        itself treats them as uninterpreted (four probes, all answered correctly). Datatypes
        are unaffected: they are allowed only in logics with `Ints`, where these names are taken
        (T-S3). Suggested follow-up: have `reject_outside_verified_fragment` reject a declared
        symbol named like an `Int` operator. (2) A datatype without constructors would make the
        tester split the empty `or`, i.e. assert `false`; yaspar rejects such a datatype, and
        the proof uses the well-founded base case. (3) The old code recognized a constructor
        head by the identifier's symbol only; the verified code also requires it to be
        unindexed (the view needs it), which differs only for an indexed identifier with a
        constructor's name, which the typechecker does not produce.
      - **Behaviour.** The term allocations, registrations, clauses and their order are
        unchanged (the clauses go straight into the buffer instead of through a
        `Vec<Vec<i32>>`). On the 210 regression files that declare datatypes, the committed
        baseline and the working tree give identical answers and identical `--stats`
        (decisions, conflicts, variables, clauses, datatype axiom counts; 3 files time out
        at 20 s in both).
      - Checked: `cargo verus verify` with the local build (spec 354, solver 678, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (276 pass), and the release regression suite (476 of 484 correct, 0 incorrect, the
        same 6 timeouts as P5.9). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the committed P5.9 tree vs this one, run
        back to back (both `--no-default-features` release builds): the same per-file results
        except `anvil/…fluentbit_config__proof__liveness__proof.6.smt2`, `unsat` in the baseline
        run and a timeout in this one (3118 unsat, 24 unknown, 620 timeout, 1 error); run alone
        it takes 9.2 s with both binaries (the same borderline file as in P5.8), so the
        difference is noise. Wall time 450.3 s vs 450.2 s. Neutral.
      - **For P6.2.** The lazy axioms (`learn_ctor_selector_clauses`,
        `learn_or_not_term_tester_term`, the deferred split of `occurs_check.rs`) still reach
        CaDiCaL through A3. `lemma_tester`, `lemma_tester_or` and `lemma_decl_syms` already give
        the facts they need. The eager `!lazy_dt` branch (`ss_eager_ctor_selectors`) calls
        `check_for_function_bool` on `(= t (C (sel_1 t) …))`, so verifying it makes
        `datatype_axioms` and `side_constraints` mutually recursive.
- [x] P6.2 Lazy axioms: `is-C(t) ⇒ t = C(sel₁(t), …)`, tester mutual exclusion, and the
      deferred "exactly one tester" splits. (2026-11-23.)
      - **Where it lives.** `src/verified/dt_lazy.rs` (verified), called from the unverified
        search code with the propagator's `Glue` (which gives `wf_sig`):
        `tester_exclusion(glue, ss, prior, t)` (formerly `learn_or_not_term_tester_term`, now
        removed) and `ctor_selector_axiom(glue, ss, t, ddsmt, lazy_dt)` (formerly
        `learn_ctor_selector_clauses` on the `--lazy-dt` path) from the `Tester` branch of
        `process_assignment`, which now returns `AssignmentLemmas::Lemmas(ClauseBuf)`; and
        `deferred_split(glue, ss, u, out)` (the body of `generate_deferred_tester_clauses`,
        which now returns a `ClauseBuf`), which calls P6.1's `dt_axioms::exactly_one_tester`.
        Each returns proved clauses (`side_post`), and the propagator queues them with
        `Glue::push_proved`: the `process_assignment` lemmas one at a time after
        `euf::dedup_proved` (the repeated-literal shrinking of `notify_assignment`, verified),
        the splits as they are. A3's callers drop from 5 to 3 (arithmetic conflicts, twice, and
        the occurs check).
      - **What is proved.** Over finite constructor trees: `lemma_exclusion`
        (`(or (not ((_ is C_i) x)) (not ((_ is C_j) x)))` for `i ≠ j`: a value is built by one
        constructor, from P6.1's `lemma_tester`); `lemma_ctor_eq` (a value built by `C_k` is
        `C_k` of its fields, and `sel_j` returns field `j`: `fs.len()` is the constructor's
        arity by `lemma_eval_has_sort`, and `lemma_sel_view` gives each selector's view, sort
        and symbol), from which the implication `(=> ((_ is C_k) x) (= x (C_k (sel_1 x) …)))`
        is valid; the nullary case `(= x C_k)` is a `Global`. The side constraints of the
        equation come from the verified `side::side_constraints` (P2.3, P6.1). The terms are
        read back and checked, not trusted: `tester_parts_of` recognizes `((_ is c) x)`
        exactly as yaspar's `get_kind` does (`Is`: symbol `is`, one symbol index) and needs one
        argument; `x`'s sort and declaration come from `term_sort` (T-Y7) and `ss_datatype_dec`
        (T-S3), `c` from `find_ctor`; for the exclusion, the earlier tester (the
        `term_constructors` entry) must be a tester of the same `x` (uid equality, T-Y4) of a
        constructor with another index. Anything else gets no clause. A temporary
        `assert(false)` is rejected in `lemma_exclusion` and `lemma_ctor_eq`.
      - **Trust** (**pending review**): two T-S2 hooks, `ss_note_rec_children` (the selector
        applications at the recursive positions become `x`'s occurs-check children,
        `axioms::note_rec_children`, factored out of `learn_ctor_selector_clauses`) and
        `ss_stat_dt_split`. New shim obligation S13: the tester term of the assigned literal,
        and the stored term of a deferred uid, are closed terms of the fragment (the S10
        argument, for any stored term). Admits: **1 choke point, 1 `assume`** (A3), unchanged,
        with fewer callers.
      - **Out of scope: the eager `!lazy_dt` branch** (`ss_eager_ctor_selectors`, `requires
        false`). Only the default configuration is verified (§1), and `--lazy-dt` cannot even
        be turned off (S11). Verifying it would also make `datatype_axioms` and
        `side_constraints` mutually recursive (the eager axiom of `t` runs the side
        constraints of the equation, which reach `t`'s selector terms).
      - **Soundness review.** No wrong answer was found; the old producers were valid. Notes:
        (1) *T-Y7 also covers annotations the solver writes.* `ctor_selector_axiom` (like the
        old code) annotates `(sel_j x)` with the declaration's field sort (`args[j].2`, the
        monomorphized binding) and the constructor application with `x`'s sort; the view
        ignores annotations, so the proofs here do not depend on them, but a later `term_sort`
        of these terms (T-Y7) does. For the monomorphized declaration of `x`'s own sort they
        are correct. T-Y7's justification ("`get_sort` is structural: an `App` node carries its
        sort annotation") is sound only as long as every annotation the solver writes is right;
        P6.1's `selector_ctor` takes it from `term_sort` of the field's term instead. Worth
        stating in T-Y7. (2) The old lazy branch found the declaration through the
        constructor's name (`datatype_info.constructors`), the new one through `x`'s sort name;
        they agree for a well-sorted tester. (3) Panics become "no clause": the old `unwrap`s
        and `expect` of the `Tester` branch (unknown constructor, missing declaration) now yield
        an empty buffer. Conversely, a deferred split whose declaration fails to monomorphize
        now panics in `ss_datatype_dec` (the old loop skipped it); neither happens for
        typechecked input. (4) The old `cnf_tseitin` of the equation's NNF in
        `learn_ctor_selector_clauses` was only for its literal (its two `assert_eq!`s checked
        it is one unit clause, which was then dropped); the verified code calls `tseitin` into a
        scratch buffer and drops it, without the asserts.
      - **Behaviour.** The term allocations, registrations, literals, clauses and their order
        are unchanged (new: interning `is`, already interned, and an `ss_datatype_dec` lookup
        per lemma; the `get_sort` of `x` moved from the top of the `Tester` branch into the
        verified functions, so it is skipped when no lemma is built; sorts are not terms). The `Skipping literal … repeated` debug line (level 2) is gone. On the 210
        regression files that declare datatypes, the committed baseline and the working tree
        give identical answers and identical `--stats` (decisions, conflicts, variables,
        clauses, datatype axiom counts, 51 deferred splits in total; 3 files time out at 20 s
        in both).
      - Checked: `cargo verus verify` with the local build (spec 354, solver 690, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (276 pass), and the release regression suite (476 of 484 correct, 0 incorrect, the
        same 6 timeouts as P6.1). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the committed P5.9 tree vs this one, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error), wall time 450.2 s vs 450.5 s. Neutral.
      - **For P6.3.** The occurs check is the last datatype producer on A3. Its edges come
        from `term_constructors` (`children`, written by `note_rec_children` here and by
        `add_to_term_constructors`), so P6.3 has to either check each edge (the child is
        `(sel_j x)` of a recursive field of the parent's constructor, as built here) or carry
        that as a hook postcondition.
- [x] P6.3 Occurs check (`occurs_check.rs`): a cycle in the constructor graph, with the
      equalities that justify it, is unsat in the finite-tree semantics. This needs a
      spec lemma that a value is not a proper subterm of itself (well-founded `Value`
      height). The per-edge claim, and the two kinds of edge, are worked out in P4.6.
      (2026-11-24.) **The datatype producers are all proved; A3 is left with the arithmetic
      conflicts only.**
      - **Where it lives.** `src/verified/dt_occurs.rs` (verified). The unverified
        `datatype_occurs_check` still builds the graph and finds the cycle (search only); its
        `build_conflict_clause` now collects, per cycle edge, the parent's and the child's
        e-graph ids, the tester of the parent's `term_constructors` entry, and a `Link`: the
        explanation of `child_i = parent_{i+1}` (`Egraph::explain_link`, which calls the
        verified `link_of`, i.e. `explain` on the e-graph's proof forest, and records its slots;
        it panics as `leastcommonancestor` did if the explanation fails). The verified
        `occurs_clause(glue, ss, parents, children, testers, links)` builds the clause and the
        propagator queues it with `Glue::push_proved` (after `sync_new_vars`, as for the other
        proved clauses). `Edge` now stores the parent's uid instead of the tester's literal;
        the literal is looked up when the clause is built (the same cache: the search
        allocates nothing).
      - **The clause** is the old one: the negated guard literal of every edge whose tester has
        a literal, then the negated equation literals of all the links' explanations
        (`euf::explanation_lits`, called once on the concatenation, so the `make_eq`
        allocations happen in the old order), sorted and without repeats (`sort_dedup`, an
        insertion sort, specified only up to the set of literals, which is all validity needs).
      - **What is checked, not trusted** (`edge_check`): the terms of both ids (term table),
        the declaration of the parent's sort (`dt_of`: `term_sort`, T-Y7, and
        `ss_datatype_dec`, T-S3), and that the child is a field of the parent: either (i) the
        parent is `(C_k a_1 … a_m)` of its datatype and the child is some `a_j` (uid equality,
        T-Y4), unguarded; or (ii) the child is `(sel x)` with `x` the parent and `sel` the
        selector of field `j` of a constructor `C_k` that builds the parent, either because
        `C_k` is the parent's head (unguarded) or because the entry's tester is
        `((_ is C_k) x)` and has a literal (guarded by it). Each link must explain exactly
        `child_i = parent_{i+1}`. Anything else makes `occurs_clause` return `None`, and the
        caller panics (unreachable: the edges are built exactly so, by
        `add_to_term_constructors` (i) and `ctor_selector_axiom` / `note_rec_children` (ii)).
      - **What is proved.** Spec (`occurs.rs`): `lemma_field_lower` and
        `lemma_no_descent_cycle`. Solver: `lemma_arg_lower` (kind (i): the value of `C_k(ā)` is
        `Ctor(d, k, vals)` with `vals[j]` the value of `a_j`) and `lemma_sel_lower` (kind (ii):
        a value built by `C_k` has as many fields as `C_k` has selectors, by
        `lemma_eval_has_sort`, so `sel_j` returns field `j`), giving each edge's claim
        `edge_ok`: under its guard, the child's value is lower than the parent's.
        `lemma_cycle_valid`: if every literal of the clause were false, every guard would hold
        and every explanation equation would hold, so each child would equal the next parent
        (`lemma_explanation_holds`, under `slots_link`), and the heights would go down all
        around the cycle (`lemma_no_descent_cycle`). The claims are transported to the final
        cache and term table (`lemma_denotes_extend`, `lemma_eterm_stable`,
        `lemma_slots_link_grow`). A temporary `assert(false)` is rejected in `edge_check` and
        in `lemma_cycle_valid`.
      - **Trust.** None new: `link_of` is verified, the term and literal lookups are verified
        (`TermTable`, `CNFCache::lookup`), and `dt_of` / `is_symbol` now also state that the
        term table is unchanged (from `ss_parts`, T-S1, and `ss_frame`). The shim obligations
        S6 (the links' slots and pairs) and S13 (the parents' terms) are extended to the occurs
        check; no new obligation. Admits: **1 choke point, 1 `assume`** (A3), now reached only
        by the arithmetic conflicts.
      - **Soundness review.** No wrong answer was found: on the 210 regression files that
        declare datatypes, the old and the new occurs-check clauses are identical (compared as
        printed terms at `--debug 25`; 22 files reach an occurs-check conflict). But the old
        clause was valid only through two invariants nobody checked: (1) a kind (ii) edge is
        guarded only if its tester has a literal (`get_lit_from_term_safe`); an edge whose
        tester had none would have been unguarded, and its clause invalid (it would forbid the
        equalities for any constructor). It holds because a kind (ii) entry is written only
        when its tester is assigned. (2) The recorded children (`children`, uids) really are
        fields of the parent's constructor; `note_rec_children` and
        `add_to_term_constructors` write them so, but nothing tied the uids to the constructor
        whose tester guards the edge. Both are now checked. Also: (3) the staleness check of
        `term_constructors` (`is_valid_hash`) carries no soundness weight: a stale entry's edge
        is still guarded by its tester's literal. (4) The old path queued the clause without
        `sync_new_vars`, so an equation literal that `make_eq` allocated for the clause was not
        observed (nor registered with the proof tracer) until a later sync; the new path syncs
        first, as the other proved-clause sites do (completeness and proof output only; no
        stats changed on the files above).
      - **Behaviour.** The same clauses, in the same order of allocation; per conflict, one
        `ss_datatype_dec` lookup and a few term reads per edge, and an O(k²) insertion sort of
        the k literals instead of `sort_unstable` (an occurs-check conflict happens at most once
        per final check). On the 210 regression files that declare datatypes, the committed
        baseline and the working tree give identical answers and identical `--stats` (3 files
        time out at 20 s in both).
      - Checked: `cargo verus verify` with the local build (spec 359, solver 715, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (276 pass), and the release regression suite (476 of 484 correct, 0 incorrect, the
        same 6 timeouts as P6.2). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the committed P5.9 tree vs this one, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error), wall time 450.6 s vs 450.8 s. Neutral.

### Phase 7: Discharge A3 and close out (M–L)

Revised 2026-11-24, after phases 1 to 6. The top-level wiring this phase was first meant to
do is already in place: since P1.8, with CaDiCaL, `unsat` is produced only by the verified
exit `Glue::unsat` (`cdcl.rs`, after `cadical_spec::solve`), whose postcondition is
`unsat_sound`, and `main` builds the `Glue` with `Glue::new` under the trusted `input_ok` (S1).
What is left is the one admitted choke point, A3 (`Glue::push_theory`, the `assume` of
`valid_clause`), which is now reached only by the arithmetic conflicts. Its two callers are
`queue_theory_clause` in `check_partial_arithmetic_trail` (partial-trail check) and in
`cb_check_found_model` (final check). Its discharge is the unfinished part of phase 5 (the
notes under P5.7–P5.9), so this phase is mostly arithmetic work, followed by a trust and
configuration close-out.

- [x] P7.1 The valuation of lira's variables (P5.7 (a)). Given a well-formed interpretation,
      define the valuation of the backend's `VarId`s: each variable by its affine form, each
      quotient as `(div a n)`, and each slack by its definition. Prove that it satisfies every
      definition the basis holds and that it is integral. Ghost state on the `lira` push path
      records, per `VarId`, the translator's term it stands for (2026-11-24).
      - **Where it lives.** Three pieces. (i) `src/verified/valuation.rs` (proofs only, new):
        `ext_val(defs, y0, n)` extends any valuation `y0` by the first `n` definitions in
        order, each slack getting the value of its terms under the valuation so far;
        `def_val(defs, y0)` extends by all of them. (ii) `src/verified/lira_vars.rs` (new):
        `VarAlloc`, the counter lira's internal `Var`s come from (it replaces
        `next_internal_id`), with a ghost map from each id it allocated to its `Origin`:
        `Free(v)` for a free `VarId`, `Quot(a, n)` for `(div a n)` by a non-zero constant,
        `Opaque(is_mod, a, b)` for any other `div` / `mod`, `Slack`. The allocations are
        `fresh_free` / `fresh_quotient` / `fresh_opaque` / `fresh_slack`; each origin is built
        from the call's exec arguments, so unverified callers cannot give it a wrong meaning.
        `lira_y0(I, w, origins)` values each allocated `Int` variable by its origin, where `w` is
        the valuation of the `VarId`s (P7.4 takes `w = ArithTranslator::val(I)`, each `VarId`'s
        term's value): `w(v)`, `smt_div(I, w(a), n)`, `divmod(I, is_mod, w(a), w(b))`; slacks
        and anything else get `0`. `lira_val(I, w, origins, defs) = def_val(defs, lira_y0(…))`.
        (iii) The basis (`basis.rs`): new `defs_ord` (the part of `defs_wf` about the
        definitions alone: well-formed coefficients, distinct slacks, no definition mentions its
        own slack or a later one) and `defs_int` (an `Int` slack's definition has integer
        coefficients, over `Int` variables unless the coefficient is zero: `term_int`).
        `defs_int` is now part of `Basis::inv`. It is checked when a definition is added:
        `add_row` (`mons_int`) and `from_vars` (`eqs_int`, for the seed rows) fail on an
        integer slack whose definition is not integral. The `Refutation` type invariant carries
        `defs_ord` and `defs_int` of its definitions (`Refutation::lemma_defs`).
      - **Ghost state, per `VarId`.** The plan asked for each `VarId`'s term. That is not
        needed in lira: the valuation is parametric in the `VarId` values `w`, and the
        translator already maps each `VarId` to its term (`vterms`, `val(I)`). What lira records
        is what each internal variable stands for, in terms of `VarId`s. The link from a
        `VarId` to its affine form (`defs: Vec<Affine>`, built by `expr_to_affine`) is still
        unverified and belongs to P7.2.
      - **What is proved.** `lemma_valuation`: for `defs_ord` definitions and a well-formed `y0`,
        `def_val(defs, y0)` is well formed, satisfies every definition (`defs_hold`), is
        integral if `y0` is and the definitions are `defs_int`, and agrees with `y0` on every
        variable that is not a slack (`is_slack`). The proof: a slack keeps the value it got at
        its own step, because the later slacks are other variables (`lemma_ext_off`), and its
        terms keep their values from that step on, because none is the slack of that definition
        or of a later one (`lemma_rsum_agree`). Integrality: a sum of `term_int` terms over an
        integral valuation is an integer (`lemma_rsum_term_int`). `lemma_refutation_val`: the
        same for the definitions of any `Refutation`, so its `refutes` applies to the extended
        valuation. `lemma_lira_y0`: `lira_y0` is integral and well formed. `lemma_lira_val`:
        `lira_val` is an integral, well-formed valuation that satisfies the definitions, and
        every allocated `Int` variable that is not a slack of them has the value of its origin.
        A temporary `assert(false)` is rejected at the end of `lemma_valuation`, of
        `lemma_lira_val` and of `eqs_int`, and after the `defs_int` step of `add_row`.
      - **No new trust.** No trusted item, admit, `assume`, T-P1 use or shim obligation is added
        (the checks use the existing T-D3 wrappers `rbig_is_int` and `rbig_is_zero`). A3 is
        unchanged.
      - **Soundness review.** No wrong answer was found. Hazard closed: nothing checked that an
        `Int` slack's definition has integer coefficients over `Int` variables, and
        branch-and-bound treats every `Int` variable as an integer, slacks included (P5.6's
        `int_inf` quantifies over valuations integral on *every* `Int` variable). A definition
        `s = x/2` with `s : Int` would have let the search require `x` to be even, which the
        input does not imply, and the resulting `unsat` would have been wrong. On the default
        path this does not happen: lira's slack terms come from relations that `Rel::normalize`
        makes integral (only the positivity of its lcm was proved, P5.3), the quotient rows have
        integer coefficients, and the from-scratch front end's slacks are `Real`. Now such a
        definition is rejected when it is added (lira panics instead of answering). One unit test
        built exactly that case (`try_rounding_heuristic_rejects_fractional_basic_int`, an `Int`
        basic `y = x/2`); it now gets the fractional basic integer by a pivot of `s = 2x`. Also:
        the id counter no longer wraps or panics at `usize::MAX` (an error; unreachable).
      - **Behaviour.** The variables, ids, rows, bounds, clauses and answers are unchanged (the
        allocator hands out the same ids in the same order; a free `VarId`'s variable is now
        allocated after its `VarId` number is read, which changes nothing). New run-time work:
        one integrality check per coefficient when a row is added (`add_row`, `from_eqs`). New
        unit tests: `from_eqs_rejects_fractional_integer_row`,
        `add_relation_rejects_fractional_integer_slack`, and two `VarAlloc` tests (sequential
        `Int` ids; exhausted ids are an error).
      - Checked: `cargo verus verify` with the local build (spec 359, solver 746, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (261 pass) and doctests, and the release regression suite (476 of 484 correct, 0
        incorrect, the same 6 timeouts as P6.3). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the committed P6.3 tree vs this one, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error; the sorted results are identical), wall
        time 451.0 s vs 450.9 s. Neutral.
      - **For P7.2–P7.4.** (a) `lemma_lira_val` gives the value of an internal variable only
        if it is not a slack of the refutation's definitions. The basis rejects a slack whose id
        it has seen, and the allocator never repeats an id, but nothing verified ties the
        slacks lira passes to `add_relation` to `fresh_slack`, or the variables of an affine
        form to the allocator: P7.2's verified push path must establish that every variable of
        a cited relation is allocated with a non-`Slack` origin. (b) P7.2 must prove, by
        induction on registration, that each `VarId`'s affine form has the value `w(v)` under
        `lira_val` when `w` satisfies the translator's definitions (`ArithTranslator::defs_hold`);
        the quotient and opaque caches (`quotients`, `opaque_divs`, `opaque_mods`) must return
        variables whose origin is the `(a, n)` / `(a, b)` looked up (a check against the origin,
        like `def_matches` for slacks, or the caches moved into `VarAlloc`). (c) P7.3: the
        permanent relations are over the quotient row's terms (`lower ≤ Σ terms`), not over its
        slack, so they hold under `lira_val` by `lemma_quotient_row` once (b) gives the terms'
        values. (d) P7.4: the `Refutation`'s definitions are those of the basis when it was
        built; the valuation is built from them (`lemma_refutation_val`), so later rows do not
        matter.
- [x] P7.2 The literal → relation link (P5.7 (b)). The relation a literal cites (formerly
      `mk(diff.monomials(), c)` in `try_push_constraint`) holds under the P7.1 valuation whenever
      the literal is true (2026-11-24).
      - **Where it lives.** `src/verified/lira_forms.rs` (new, verified): `Forms` owns what
        `LiraIncrementalState` used for `expr_to_affine`: the `VarId` → `Affine` forms, the
        allocator (`VarAlloc`), and the quotient and opaque `div` / `mod` caches. `Affine` is now
        a vector of `(Var, IBig)` entries in variable order (it was a `BTreeMap`): `add_scaled`
        merges the two forms in order and drops zero coefficients, `add_term` merges a one-term
        form. The verified entry points are `Forms::register` (the old `try_register_var` body),
        `Forms::relation` (the old relation building of `try_push_constraint`: both sides through
        `expr_to_affine`, `lhs − rhs`, `Σ terms ⋈ −constant`) and `Forms::fresh_slack`; the
        internal `expr_to_affine`, `dm_step` (`div` / `mod`), `quotient`, `opaque` and
        `constant_divisor` follow the old code. A new quotient's row is returned as a `QuotRow`
        (slack, terms, bounds) instead of being added on the spot, and `lira.rs`
        (`add_quot_rows`) adds the rows to the basis, in order, right after the call. `VarAlloc`
        (`lira_vars.rs`) now also keeps each origin as exec data (`origin_of`), and its invariant
        is an explicit `wf()` (a type invariant rejects the `Vec::push`).
      - **The semantics.** `ival(I, w, origins)` values an internal variable by its origin (the
        values `lira_val` gives every allocated variable that is not a slack); `var_ok`: an
        allocated `Int` variable that is not a slack. `wdefs_hold(I, vdefs, w)`: the values `w`
        of the `VarId`s satisfy every definition registered (`vdefs`, ghost: `opt_view` of each
        definition, as the translator records it). `Forms::inv()`: each `VarId`'s form is over
        `var_ok` variables and has the value `w(v)` whenever `wdefs_hold` (`aff_ok`), and every
        relation built is recorded with its literal and `con_view` of its constraint (`links`,
        ghost), over `var_ok` variables, and holds under `ratv(ival(…))` whenever `wdefs_hold`
        and the constraint holds (`link_ok`).
      - **What is proved.** `add_scaled` / `add_term`: the value of the merged form is the sum
        (for every valuation). `expr_to_affine`: the value of the form is `lin_val` of the
        expression; a `VarId` term by `aff_ok`; `(div a b)` with `b`'s form a non-zero constant
        `n`: `w(b) = n`, so the quotient variable (origin `Quot(a, n)`) is `(div w(a) w(b))`;
        `(mod a n)` as `a − n·q` by `lemma_quotient_row`; any other `div` / `mod` by an opaque
        variable (origin `Opaque`, value `divmod`). It fails on an unregistered `VarId` (so
        `lin_below`). `register`: a free `VarId`'s variable has origin `Free(v)`, a defined one's
        form has the value of its definition, which is `w(v)`. `relation`: the monomials have
        exactly the integer coefficients (`lemma_rbig_exact`: a reduced dashu rational equal to
        an integer has denominator 1), so the relation's sum is the integer value of the form
        (`lemma_rsum_mons`), and it holds iff `lin_val(lhs) ⋈ lin_val(rhs)`. Everything is stable
        as the allocator allocates and definitions are added (`lemma_aff_ok_mono`,
        `lemma_link_ok_mono`). `Forms::lemma_link_val`: under `wdefs_hold` and the constraint,
        a recorded relation holds under `lira_val(I, w, origins, defs)` for any `defs_ord`,
        `defs_int` definitions none of whose slacks is a `var_ok` variable (`slacks_ok`), by
        `lemma_lira_val`. Translator side (`translation.rs`): `lemma_wdefs` (its `defs_hold` is
        `wdefs_hold` of its definitions, and its values `val(I)` satisfy them) and
        **`lemma_lit_rel`**: if the forms were registered with (a prefix of) the translator's
        definitions and the `k`-th link is the translator's `i`-th constraint with its literal,
        then in every well-formed interpretation in which the literal is true, the relation holds
        under `lira_val(I, val(I), origins, defs)`. A temporary `assert(false)` is rejected at the
        end of `lemma_link_val`, `lemma_lit_rel`, `lemma_wdefs`, of `relation`'s link proof,
        `register`'s new-form proof and `dm_step`'s `mod` case.
      - **No new trust.** No trusted item, admit, `assume` or T-P1 use is added. The caches are
        an opaque type (`Caches`) behind five `external_body` wrappers that promise nothing (like
        the translator's backend wrappers); each variable they return is checked against
        `VarAlloc::origin_of`. New shim obligation S14 (`Forms::inv()` by encapsulation). A3 is
        unchanged.
      - **Soundness review.** No wrong answer was found. Hazards closed: (i) a cache hit was
        trusted to be the variable of the key looked up; a stale or mismatched entry would have
        made a `div` / `mod` term stand for another quotient (an unsound relation); now it is
        checked against the variable's origin, and a mismatch is an error. (ii) `try_register_var`
        took the next `VarId` as `defs.len() as VarId`, which would wrap after 2³² `VarId`s and
        alias two of them; now an error (unreachable). (iii) `quotient` allocated the quotient
        before checking that the numerator was registered (an error path only; the check now
        comes first). Observation: `try_push_constraint` skips a literal that is already active
        whatever its constraint; sound, since every recorded relation is justified on its own.
      - **Behaviour.** The variables, ids, rows, bounds, clauses and answers are unchanged: the
        forms hold the same entries in the same order (a unit test compares `add_scaled` with the
        `BTreeMap` code on 2000 random inputs, including cancellations and `k = 0`), the ids are
        allocated in the same order, and the quotient rows reach the basis in the same order
        with nothing in between (each was added during `expr_to_affine`; now right after it).
        New run-time work: one origin record per internal variable, one origin comparison per
        cache hit, `add_term` merges (linear in the form, was logarithmic), and an overflow check
        per `VarId`. A `VarId`'s form is no longer cloned for a `VarId` term. New unit tests:
        `add_scaled_matches_btree_map`, `register_and_relation` (shared quotient, one row, merged
        terms).
      - Checked: `cargo verus verify` with the local build (spec 359, solver 792, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (263 pass) and doctests, and the release regression suite (476 of 484 correct, 0
        incorrect, the same 6 timeouts as P7.1). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the committed P7.1 tree vs this one, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3119 unsat, 24 unknown, 619 timeout, 1 error; the borderline P5.8 file was `unsat` in
        both runs; the sorted results are identical), wall time 450.5 s vs 450.7 s. Neutral.
      - **For P7.3–P7.4.** (a) P7.3: each `QuotRow` is built in verified code from `r = a − n·q`,
        whose value under `ival` is `w(a) − n·(div w(a) n)` (`aff_ok` of `a`, origin of `q`), so
        `lower ≤ Σ terms ≤ upper` follows from `lemma_quotient_row` and `lemma_rsum_mons`
        exactly as for `relation`; what remains is to record it (a ghost claim on `QuotRow`) and
        to tie the basis's permanent relations to the rows (`add_quot_rows`,
        `assert_permanent_bounds` are unverified). (b) P7.4 must establish the hypotheses of
        `lemma_lit_rel` and `lemma_link_val`: the backend reached through verified calls (not
        `dyn`), so the forms' `vdefs` are the translator's `defs` and each translator push is a
        `relation` call with the same constraint and literal; each `Refutation` cite `(l, rel)`
        is a recorded link (the relation `prepare` and `assert_rel` receive is `relation`'s
        result, `raw_s`); and `slacks_ok` of its definitions: every slack the basis receives
        comes from `Forms::fresh_slack` or a `QuotRow` (origin `Slack`), or is the seed's (id 1,
        never allocated). The translator's `cons` hold `(con, lit)` with `lit` an `int`, the
        links `lit` as an `i32`; `con_ok` gives `lit ≠ 0`.
- [x] P7.3 The permanent relations (P5.7 (c)). Every permanent relation, i.e. each quotient
      row's pair, holds under the P7.1 valuation (`lemma_quotient_row`, `lin.rs`) (2026-11-24).
      - **Where it lives.** `src/verified/lira_forms.rs`. `Forms` gains a ghost set `perms` of
        the relations of every quotient row it built, and `QuotRow` (now with private fields:
        `slack()`, `terms()`, and the spec views `lower_s` / `upper_s`, `Σ terms ≥ lower` and
        `Σ terms ≤ upper`) gains `bound_rels`, which builds the two relations as `NormRel`s
        (`NormRel::exact`, which now ensures `raw_s() == rel_view(rel)`; the terms copied by
        `basis.rs::copy_terms`, now public). `lira.rs` keeps the `QuotRow` itself in its
        `PermanentRow` (with the index of its definition) and asserts the permanent bounds only
        with `bound_rels` (`assert_permanent_bounds`, also on re-assertion after a backtrack);
        it no longer rebuilds the relations from copied fields.
      - **The semantics.** `perm_ok(o, vdefs, r)`: `r` is over `var_ok` variables and holds
        under `ratv(ival(I, w, o))` whenever `wdefs_hold(I, vdefs, w)` (like `link_ok`, with no
        constraint). `Forms::inv()` adds `perm_ok` of every relation of `perms`. `rows_ok(rows,
        perms)`: both relations of every row are in `perms`. A new `Forms::grows` is `frame`
        with `perms` allowed to grow (`quotient`, `dm_step`, `expr_to_affine`); `register` and
        `relation` ensure that `perms` only grows and keep `rows_ok` of `rows`.
      - **What is proved.** `quotient`: with `fa` the form of `a` (value `w(a)` by `aff_ok`) and
        `q`'s origin `Quot(a, n)` (value `d = (div w(a) n)`), the form `r = a − n·q` has the
        value `w(a) − n·d`, which is in `[0, |n| − 1]` by `lemma_quotient_row`; with `k` the
        constant of `r`, the terms sum to `r − k` (`lemma_rsum_mons`, as for `relation`), so
        `Σ terms ≥ −k` and `Σ terms ≤ |n| − 1 − k` hold (`lemma_rat_int`), and the bounds are
        exactly those integers (`lemma_rbig_exact`). Both relations are recorded in `perms`.
        Stability as the allocator allocates and definitions are added: `lemma_perm_ok_mono`
        (with `lemma_link_ok_mono` now from a shared `lemma_rel_mono`). **`Forms::
        lemma_perms_val`**: any subset of `perms` (a `Refutation`'s `perms_s()`, once P7.4 ties
        it) satisfies `perms_hold` under `lira_val(I, w, origins, defs)`, for `w` satisfying the
        definitions and `defs` as in `lemma_link_val` (`defs_ord`, `defs_int`, `slacks_ok`);
        `lemma_link_val` and it share `lemma_rel_lira_val` (a relation over `var_ok` variables
        has the same truth value under `lira_val` as under `ival`). A temporary `assert(false)`
        is rejected at the end of `quotient`'s relation proof, of `lemma_perms_val`, of
        `lemma_rel_lira_val` and of `lemma_perm_ok_mono`.
      - **No new trust.** No trusted item, admit, `assume` or T-P1 use is added. S14 is extended
        (`rows_ok` at `register` / `relation`, the `QuotRow` encapsulation). A3 is unchanged.
      - **Soundness review.** No wrong answer was found. Hazards closed: (i) `quotient` did not
        require its divisor to be non-zero; with `n = 0` its row would have been `0 ≤ a ≤ −1`, a
        permanent relation that no valuation satisfies, so every later arithmetic conflict could
        cite it and an `unsat` would have been wrong. Its only caller passes `constant_divisor`'s
        result, which is non-zero, so this did not happen; now it is a verified precondition
        (`ibig_val(n) != 0`). (ii) The permanent bounds were asserted with relations rebuilt in
        unverified code from the row's public fields; any change to those fields between
        building the row and (re-)asserting it would have made the basis rely on an unjustified
        relation. Now the fields are private, and the relations are built by verified code from
        the row `Forms` recorded. Observation: the basis checks that a permanent bound's
        variable stands for the relation's terms (`def_matches` of the row's definition index),
        so a wrong `form` index is an error, not a wrong bound.
      - **Behaviour.** The variables, ids, rows, bounds, clauses and answers are unchanged: the
        two relations have the same kind, terms (in the same order) and constants as before;
        they are built by copying each term (`copy_terms`, `rbig_clone`) instead of cloning the
        vector. A `PermanentRow` no longer derives `Clone` (never used). New unit test:
        `quot_row_bounds_move_the_constant` (`(div (x + 3) −3)`: the row's terms are `x + 3q`,
        its bounds `−3` and `−1`, and `bound_rels` keeps the terms).
      - Checked: `cargo verus verify` with the local build (spec 359, solver 800, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (264 pass) and doctests, and the release regression suite (476 of 484 correct, 0
        incorrect, the same 6 timeouts as P7.2). Not run: the pinned Verus release.
      - **Benchmark** (Verus suite, same setup as P1.4), the committed P7.1 tree vs this one
        (P7.2 and P7.3 together; P7.2 is not committed), run back to back (both
        `--no-default-features` release builds): the same per-file results except the borderline
        P5.8 file (`anvil/…fluentbit_config__proof__liveness__proof.6.smt2`), `unsat` in the
        baseline run and a timeout in this one (3119 vs 3118 unsat, 24 unknown, 619 vs 620
        timeout, 1 error); run alone it takes 9.1 s and 9.2 s, so it is at the 10 s limit and the
        change is noise. Wall time 450.5 s vs 450.3 s. Neutral.
      - **For P7.4.** With P7.1–P7.3, a `Refutation` `c` gives a valid clause once these are
        established about the backend's state (all cross-structure facts between `Forms`, the
        basis and the translator, so they need the verified push path): (a) `c.perms_s() ⊆
        Forms::perms()`: every permanent bound the basis receives (`assert_rel` with no literal)
        is one of `bound_rels` of a row of this `Forms` (today by review of `lira.rs`); then
        `lemma_perms_val` gives `perms_hold`. (b) The P7.2 hypotheses (`lemma_lit_rel`: the
        `vdefs` are the translator's definitions, each cite is a recorded link). (c)
        `slacks_ok(c.defs_s(), origins)`. Then `refutes` with `lemma_lira_val` (integral,
        `defs_hold`) shows that some cited relation fails under `lira_val`, so its literal is
        false (`lemma_lit_rel`), which is `valid_clause` of the negated cites (`only_cited`).
- [x] P7.4 The proved hand-off, and the removal of A3. The backend's `Refutation`, rather than
      its `Vec<i32>`, reaches a verified push in the translator, which proves its clause valid from
      P7.1–P7.3 and the `Refutation`'s invariant and returns it as a one-clause proved buffer; both
      callers queue it with `Glue::push_proved`. `Glue::push_theory` and its `assume` are deleted
      (2026-11-30).
      - **Where it lives.** (i) `src/verified/lira_state.rs` (new, verified): the backend's state,
        `LiraIncrementalState`, moved out of `incremental_solver/lira.rs`, with its push
        (`register_var`, `push_constraint`, and the internal `add_quot_rows`, `bounded_var`,
        `assert_permanent_bounds`), backtrack (`notify_new_decision_level`, `notify_backtrack`)
        and check (`check`, `check_partial`, `explain_conflict`, `pending`) paths. It calls
        `Basis::assert_rel`, `Basis::relax_above` and `Basis::explain` itself, on the basis it
        borrows from the solver (T-A1); the rest of the simplex solver is reached through hooks
        (T-A2). The bookkeeping that carries no claim (active literals by level, model variables,
        the slack cache, the partial-check counter) is an opaque `Book` behind wrappers that
        promise nothing; a cached slack is checked with `Basis::def_matches`, as before. `lira.rs`
        keeps the module docs, the unverified `new` / `try_*` entry points and the
        `IncrementalArithSolver` impl (now used only by the unit tests). (ii)
        `src/verified/lira_solver_spec.rs` (new, trusted, T-A1/T-A2). (iii) `translation.rs`:
        the backend is an enum, `Backend::Lira(LiraIncrementalState)` (the default configuration,
        built by `ArithTranslator::with_lira`) or `Backend::Other` (the Z3 incremental backend
        behind the trait, opaque); the backend wrappers are verified for `Lira`; the decision-level
        calls and both checks are verified methods (`notify_new_decision_level`,
        `notify_backtrack`, `check_partial`, `check_backend`), and a conflict comes back as
        `PartialOutcome::Proved` / `CheckOutcome::Proved` (a `ClauseBuf`, `conflict_buf`). (iv)
        `cadical_propagator.rs`: both arithmetic paths queue the buffer with
        `queue_proved_clause`; `queue_theory_clause` is now `queue_unverified_clause`, reached only
        by backends outside the verified configuration, and calls `Glue::push_unverified`, which
        requires `false` (S16). (v) `basis.rs`: a ghost set of every literal reason asserted
        (`Reasons::lits`, `Basis::lit_rels`), with `lits_known` in `rs_ok` (every literal reason of
        a record or of the trail is one of them) and `claims_kept` (the same permanent relations
        and literal reasons) ensured by every `&mut` method except `assert_rel`.
      - **The semantics.** `links_has(f, (l, rel))`: `rel` is a relation the forms `f` built for a
        constraint of literal `l`. `slacks_fixed(defs, origins)`: every slack of `defs` is
        allocated as a slack, or is an id the allocator never allocates (`< 2`, the seed row's);
        unlike `slacks_ok`, it survives allocation. `ref_ok(f, c)`: every cite of `c` is
        `links_has`, `c.perms_s() ⊆ f.perms()`, and `slacks_fixed(c.defs_s(), f.origins())`.
        `LiraIncrementalState::inv()`: `Forms::inv()`, `Basis::inv()`, every `lit_rels()` entry is
        `links_has`, `Basis::perms() ⊆ Forms::perms()`, `slacks_fixed` of the basis's definitions,
        `ref_ok` of the pending conflict, the permanent rows' relations are in `Forms::perms()`,
        and the per-level vectors have their lengths. Translator side: `lira_ok(b, defs, cons)`, part
        of `ArithTranslator::inv()`: the LIRA backend's invariant holds, its forms were registered
        with exactly the translator's definitions (`vdefs == defs`), and every relation they
        built is for one of the translator's constraints with the same literal (`has_con`).
      - **What is proved.** `Basis`: `assert_rel` adds at most `(lit, raw)` to `lit_rels` (or
        `raw` to `perms`, for a permanent bound) and nothing else; its crossing conflict and
        `explain`'s `Refutation` cite only `lit_rels` entries; `from_eqs` starts with no claims and
        with the basic variables as the definitions' slacks; `prepare`'s lone conflict has no
        definitions or permanent relations. `VarAlloc::wf` now says the first id is at least `2`
        (`Forms::lemma_reserved`); `rows_ok` also says a quotient row's slack is allocated as a
        slack (`slack_alloc`). `LiraIncrementalState`: every method keeps `inv()` on every exit,
        as the forms grow (`lemma_inv_forms`: `links_has`, `slacks_fixed`, `ref_ok` survive), and
        every conflict `check` / `check_partial` returns satisfies `ref_ok` (a pending one, a
        crossing found by `assert_rel`, a constraint `prepare` rejects, or `explain`'s);
        `register_var` registers the next `VarId` with `opt_view(def)` and builds no relation;
        `push_constraint` builds at most one, for its literal and `con_view` of its constraint.
        Translator: every registration and push keeps `lira_ok` (`lemma_lira_ok_pushed`; an
        equality is pushed as `1·x = 1·y`, `var_expr`, whose view is `lin_var`). **`ArithTranslator::
        lemma_conflict_valid`**: for a conflict `c` with `ref_ok`, the clause is `valid_clause`. In
        a well-formed interpretation `I`, `lira_val(I, val(I), origins, c.defs_s())` is integral and
        satisfies `c`'s definitions (`lemma_lira_val`; `slacks_fixed` gives `slacks_ok`) and its
        permanent relations (`Forms::lemma_perms_val`), so `refutes` gives a cite whose relation
        fails; that relation is the forms' for a translator constraint with the same literal
        (`lemma_cite_con`), which holds whenever the literal is true (`lemma_lit_rel`), so the
        literal is false and its negation, in the clause, is true; every clause literal is such a
        negation (`only_cited`) of a mapped literal (`con_ok`). `conflict_buf` puts the clause in
        a `ClauseBuf` (`push_valid`), which `Glue::push_proved` takes as for the e-graph
        conflicts. A temporary `assert(false)` is rejected at the end of `lemma_conflict_valid`,
        in `conflict_buf`, at the end of `LiraIncrementalState::push_constraint`, in
        `explain_conflict`, at the end of `lemma_slacks_fixed_grow`, in `Basis::explain` and in
        `assert_side_rel`'s crossing proof.
      - **Trust.** New: T-A1 (the basis inside `LIRASolver`, three accessors and `lira_new`) and
        T-A2 (eight hooks), **pending review**; new T-P1 uses `seed_failed`, `reassert_failed`,
        `backend_failed`; new shim obligations S15 (the hooks and the backend's encapsulation) and
        S16 (`push_unverified` is never reached in the verified configuration); S14's open half is
        discharged. **Admits: 0 choke points, 0 `assume`s.** The grep `admit()` / `assume(` over
        `src/` and `verification/spec/src/` finds nothing; the only `assume_new` calls are in two
        `#[cfg(test)]` modules (`lira_forms.rs`, `translation.rs`), and the only
        `assume_specification` is T-D3's `RBig::clone`.
      - **Soundness review.** No wrong answer was found. Hazards closed: (i) the hand-off itself
        (A3): nothing tied the clause the propagator queued to the translator's records. The
        translator reached the backend through `dyn IncrementalArithSolver`, so a backend that
        registered a `VarId` with another definition, or recorded a push under another literal,
        would have made a valid-looking `Refutation` an invalid clause; now registrations and
        pushes go in lockstep (`lira_ok`). (ii) The unverified `LRASolver::assert_rel` and
        `LRASolver::explain_conflict` could put any relation, under any literal, on the backend's
        basis; they are now test-only, and the backend calls the basis's methods from verified
        code. (iii) The seed row's slack (id `1`) was not a variable of any form only because the
        allocator happened to start at `2`; it is now an invariant (`VarAlloc::wf`). (iv) A
        quotient row's slack was a slack only by construction in `Forms::quotient`; now
        `rows_ok` records it. Observations: a crossing on a permanent slack (impossible) is still
        dropped after a debug assertion, which is sound; the backends outside the verified
        configuration (`--arithmetic` other than `internalincremental`) still queue unverified
        conflicts, now through the `requires false` hook (S16) until P7.6 rejects them.
      - **Behaviour.** The variables, ids, rows, bounds, clauses (same literals, same order) and
        answers are unchanged. Differences: (i) the seed is built by `Basis::from_eqs` and
        `LRASolver::from_basis` (the same records, indices and state as `LRASolver::from_eqs`,
        without its level-15 debug lines); (ii) the conflict reaches CaDiCaL as a one-clause
        buffer (one more copy of the clause; the same proof-tracer step), and the empty
        `LiaStats` of the conflict path is no longer accumulated (all zeros); (iii) two errors that
        cannot happen (a bounded or permanent slack with no record) have fixed messages; (iv) the
        rows of a level are moved through a reversed vector instead of `drain`. New unit tests:
        `lira_conflict_is_a_proved_clause` and `lira_model_is_a_result` (translator, with the
        LIRA backend: both checks return the proved negation of the conflicting literals),
        `from_basis_indexes_like_from_eqs` (T-A1).
      - Checked: `cargo verus verify` with the local build (spec 359, solver 852, 0 errors; the
        `assert(false)` checks above), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (267 pass) and doctests, and the release regression suite (476 of 484 correct, 0
        incorrect, 6 timeouts, as for P7.3). Not run: the pinned Verus
        release, and the `local-z3` build (no Z3 header on this machine; the Z3 incremental
        backend's wiring changed: `ArithTranslator::with_backend`, `Backend::Other`).
      - **Benchmark** (Verus suite, same setup as P1.4), the committed P7.3 tree vs this one, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error; the sorted result files are identical),
        wall time 452.4 s vs 450.8 s. Neutral.
      - **For P7.5–P7.7.** (a) P7.5: review T-A1 and T-A2 (`lira_solver_spec.rs`) with S15; the
        hooks `lra_ensure_var` / `lra_add_relation` restate `Basis` postconditions and could be
        replaced by verified code (the index bookkeeping of `LRASolver` moved into `verus!`), and
        `lira_solve` / `lra_partial_solve` are the one substantive trusted frame (the search does
        not add claims). (b) P7.6: `--arithmetic` other than `internalincremental` is what reaches
        `Glue::push_unverified` (S16); rejecting it under `--verified-fragment` closes S16. (c)
        P7.7: `ARCHITECTURE.md` still describes the arithmetic backend only as the swappable
        `IncrementalArithSolver` trait (the default one is now driven directly);
        `SOUNDNESS_CLAIM.md` got only the admit sentence.
- [x] P7.5 Trust review. (a) Clear the **pending review** backlog in §2.1 (about two dozen
      items as of 2026-11-24: the T-Y3/T-Y7/T-Y8/T-Y10 extensions and wrappers, T-D1–T-D3,
      the T-S1/T-S2 extensions, T-S3, T-L1's `line_with_capacity`, the T-P1 uses, and whatever
      P7.1–P7.4 add; P7.4: T-A1, T-A2 and three T-P1 uses). (b) Review S1–S16 (P1.8 and later) together, against the code as it is
      now. They are checked only by review and were written one phase at a time.
      (2026-11-30; the register, the corrections below, S17, S18 and the behaviour changes
      approved by the user 2026-11-30.) What was done:
      - **Inventory.** Every trust point Verus admits was listed from the code: 6 axioms
        (`axiom_uid_injective`, `axiom_repr_injective`, `axiom_depth`,
        `axiom_fx_builds_valid_hashers`, `axiom_id_map_injective`, `axiom_rbig_reduced`), 1
        `assume_specification` (`RBig::clone`), and the `external_body` functions with a
        postcondition, about 120, each tagged `TRUSTED (T-…)` with a register entry. No
        `admit` or `assume` remains. The other `external_body` functions claim nothing (no
        `ensures`), or have `requires false`.
      - **(a) The pending items**, each checked against the wrapper's body and, for yaspar
        (2.7.7) and dashu (dashu-ratio 0.4.4), the library source: the T-Y1 wrappers
        (`const_numeral`, and `qid_arith_op`, which reads the ten names of `arith_op`); the T-Y3
        additions (`mk_skolem_const`, `mk_int_sort`, `mk_qid_lt` / `_gt`, `mk_is_symbol`:
        `allocate_symbol` strips only `|…|` quotes); T-Y4's `str_clone` and `str_eq`
        (`HConsed` equality compares uids); T-Y7's extension; T-Y8; the T-Y10 extension and
        wrappers (`Substitution` is a `HashMap<LocalId, Term>`, and `SubstituterInner` gives each
        binder a fresh id); T-D1–T-D3 (dashu's `floor` / `ceil` are `rfloor` / `rceil`, its
        `gcd` is of the magnitudes, and `/` truncates, so is Euclidean on the case promised);
        T-L1's `line_with_capacity`; the T-S1 / T-S2 extensions and T-S3 (the hooks touch only
        bookkeeping fields, allocate through the `Context` and read the cache; nothing writes
        `datatype_info` after `SolverState::new`); T-A1 and T-A2 (each hook's claim is what the
        `Basis` methods it reaches ensure); and every T-P1 use (each is an unconditional
        `panic!`, and nothing catches a panic: no `catch_unwind`). All hold, except three
        justifications that were wrong:
        - **T-Y7** ("builtin names cannot be redefined") holds only for the theories of the
          logic. Without `Ints`, yaspar accepts a declared `<`, `+`, `abs` or sort `Int`, which
          `view` and the solver read as integer arithmetic: with `--verified-fragment`,
          `(set-logic QF_UF)`, `(declare-fun < (U U) Bool)`, `(< a b)`, `(< b a)` was `unsat`
          (Z3 and cvc5: `sat`), and so were a declared sort `Int` with its own `+`, and a
          declared `<` under `QF_BV`. Fix: `theory_check::reject_reserved_names`, in every
          configuration (`main.rs`), rejects a declared sort, sort parameter or datatype named
          `Int`, and a declared function, constant, constructor or selector named like one of
          the ten `Int` operators (unit tests `rejects_redeclared_int_names`,
          `accepts_other_names`; regression `rejection/reserved_name_*.smt2`).
        - **T-F1**: `reject_unsupported_theories` ran on the typechecked assertions only, before
          `define-fun` inlining, so the body of a `define-fun` was never checked:
          `(define-fun r () Bool (= #b0001 #x1))`, `(assert r)` was `unsat` (the two bitvector
          constants clashed as distinct constants), and a `Real`, `let` or `match` in a body
          reached the solver (a panic). Fix: `main` let-eliminates the expanded assertions again
          and reruns the check on them; they are what `Glue::new` receives (regression
          `rejection/define_fun_bitvector_body.smt2`).
        - **T-Y3**: the `Ints` names (`Int`, `<`, `>`, `>=`, `-`) are interned when the logic is
          set (`extend_theory_ints`), not when the `Context` is created; the allocators that
          claim "interning adds nothing" run only for `Int` terms, so only in such a logic
          (comments in `yaspar_spec.rs` corrected).
      - **(b) S1–S16**, reviewed with the call sites (grep over all of `src/`): S2–S16 hold. S1
        failed through T-F1 above (fixed). Text that no longer matched the code is corrected in
        place, marked P7.5: S2 (`SkolemBatch`'s `pub` fields), S3 (`cnf_cache` is a `pub` field,
        never reassigned), S4 (the other `&mut` CaDiCaL calls), S6 (a) (the recursion before
        `map_id`), S8 (`with_lira`; `check_backend`, `check_partial`), S9 (the accessors, and
        what `try_unit_cube_test` does between snapshot and restore), S10 and S13 (quantifier
        bodies are stored, as `Uninitialized`, though open; the argument goes by where a uid
        comes from), S11, S14 (the move to `verified/lira_state.rs`), S16 (the four
        `external_body` outcome constructors). Also `term_table.rs`'s module comment, which
        still said the id map is not append-only, and the doc of `LRASolver::basis_mut`.
      - **Two obligations were missing from the list**: the call-site preconditions `inst_pre`
        (P3.2) and `skolem_pre` (P3.3) of `Instance::new` / `Skolemization::new`, which the
        claim relied on but which were deferred to "once those callers are verified". They are
        now S17 and S18. Reviewing S17 found the third wrong answer: e-matching gave no
        guarantee of `inst_ok`. A pattern under `=` matched terms of any sort (an `Int`
        equation for `(= x y)` over `U`: `unsat`, Z3 `sat`), and a pattern that does not mention
        a bound variable left it free in the instance. Fix: `instantiate_quantifiers` skips a
        match unless it gives every bound variable of the body a term of the variable's sort
        (regression `edge_cases_quantifiers/ill_sorted_equality_pattern.smt2`, now `unknown`).
      - **Behaviour.** Inputs that declare the `Int` names in a logic without `Ints`, or whose
        `define-fun` bodies use an unsupported theory, are now errors; e-matches that are
        incomplete or ill-sorted are skipped. Otherwise unchanged: the release regression suite
        gives the P7.4 results (476 of 484 correct, 0 incorrect, the same 6 timeouts), plus
        the new file.
      - Checked: `cargo verus verify` with the local build (solver 852, 0 errors; the spec crate
        is unchanged), build, `clippy --tests -D warnings`, rustdoc
        (`--document-private-items -D warnings`), fmt, the unit tests (269 pass), the rejection
        tests, and the release regression suite. Not run: the `local-z3` build (no Z3 header on
        this machine).
      - **Benchmark** (Verus suite, same setup as P1.4), the committed P7.4 tree vs this one, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error; the sorted result files are identical),
        wall time 451.4 s vs 452.6 s. Neutral.
- [x] P7.6 Enforce the verified configuration. Under `--verified-fragment`, reject any
      option outside the default configuration (§1): `--sat-backend minisat` (its
      `UNSATISFIABLE` does not go through `Glue::unsat`, `cdcl.rs`), `--arithmetic` other than
      the default, `--eager-qi`, `--lazy-dt=false`, `--ddsmt`, and any other non-default
      option in `config.rs`. Add unit tests for the rejection. (Since P7.4, a non-default
      `--arithmetic` is what reaches `Glue::push_unverified`, S16.) With it, the claim "the solver
      with `--verified-fragment` in the `--no-default-features` build" no longer relies on the
      user not passing other flags (2026-12-01).
      - **Where it lives.** `config.rs`: `Args::reject_outside_verified_configuration`, called
        first thing in `main`, before the input is read, in every configuration (it accepts
        anything without `--verified-fragment`). It reads `Args::search_options`, one entry per
        option that steers the search, with whether this run has the verified value. The
        numeric defaults are now constants shared by clap and the check (`DEFAULT_EAGER_QI`,
        `DEFAULT_ELEVATE`, `DEFAULT_MAX_ARITH_CONFLICTS_PER_ROUND`, `DEFAULT_BATCH_CAP`), so
        they cannot drift apart. The error lists every offending option with its value.
      - **Which options.** Fixed to the default, because they decide which clauses are made or
        how the answer is reached: `--arithmetic internalincremental` (the other backends'
        conflicts go through `Glue::push_unverified`, S16; also required in a build with Z3,
        whose default is `z3incremental`), `--sat-backend cadical` (MiniSat's `unsat` bypasses
        `Glue::unsat`), `--lazy-dt` true (S11; clap cannot set it to false, checked anyway),
        no `--ddsmt` (`Glue::side_constraints` and `ctor_selector_axiom` require `!ddsmt`;
        S12), and the search heuristics `--eager-qi 0`, no `--eager-skolem`, no
        `--infer-triggers`, `--elevate 3`, `--batch-cap 85`,
        `--max-arith-conflicts-per-round` uncapped. The heuristics' clauses go through the same
        verified choke points (eager instances through `apply_instances`, Skolemization of
        either polarity by `lemma_add_skolem`, inferred triggers through the S17 run-time
        checks), but the call-site obligations were reviewed, and the solver benchmarked, with
        their defaults only, as the user decided on 2026-11-23 (§1). Free: `--debug` and
        `--stats` (output only. A scan of every `debug_println!` argument found 31 distinct
        functions and methods called; all take `&self` or plain values except
        `get_term_from_lit`, which the two `is_important` blocks and `--trail-out` also call: it
        is the verified `term_of_lit`, which leaves the cache and the term table unchanged and at
        most allocates a `(not t)` (`ss_grows`), as the default path's own calls do), `--proof`,
        `--partial-proof` and `--trail-out` (they write files; the proof tracer is connected in
        every run, and `--proof` only makes it keep CaDiCaL's clause ids, `track_core`; the
        proof file itself is still unverified), and `--timeout` (it stops
        CaDiCaL through the terminator, `unknown`, and branch-and-bound through
        `over_budget`, `unknown`, the exit the search also takes at its depth limit, inside the
        T-A2 frame of `lira_solve`; §1 allows timeouts).
      - **A test keeps the list complete.** `every_option_is_classified` compares clap's
        argument ids with the checked options plus the free ones, so a new option fails the
        unit tests until it is classified.
      - **Trust.** No admit, `assume`, T-P1 use or shim obligation is added, and nothing in
        `verus!` changed. T-F2 gains the script clause (approved by the user on 2026-12-04), which makes explicit
        what the definition of `F` assumed of the script (below). S11, S12 and S16 now say the
        value is also checked under `--verified-fragment`; the MiniSat note (P1.8) too.
      - **Soundness review.** (i) **Four wrong answers in the default configuration, with
        `--verified-fragment`**, from the script's shape. `main` took every `assert` of the
        script as `F` and ignored the commands around them: `(push 1) (assert (not p)) (assert
        p) (pop 1) (check-sat)`, `(check-sat) (assert (not p)) (assert p)` and `(assert (not p))
        (assert p) (reset-assertions) (check-sat)` were `unsat`, and `(assert p)
        (check-sat-assuming ((not p)))` was `sat` (Z3 and cvc5: `sat`, `sat`, `sat`, `unsat`).
        The theorem held, since it is about the conjunction of every `assert` (T-F2), but that
        is not the script's query. Fix: `theory_check::reject_incremental_commands`, in every
        configuration (`main`, after `reject_reserved_names`), rejects `push`, `pop`, `reset`,
        `reset-assertions` and `check-sat-assuming`, and any `assert` after the first
        `check-sat` or `exit`; T-F2 now states the script clause (approved by the user on 2026-12-04). Unit
        tests `rejects_incremental_scripts`, `accepts_one_query`; regression
        `rejection/incremental_*.smt2` (four files). No file of the regression or Verus suites
        has this shape (grep over 4325 files, and the benchmark below). (ii) Configuration
        gaps closed: `--verified-fragment --ddsmt` violated the verified precondition `!ddsmt`
        of `Glue::side_constraints` (`main` passed `args.ddsmt` unchecked), and
        `--verified-fragment` accepted MiniSat (an `unsat` outside `Glue::unsat`) and every
        other arithmetic backend (`push_unverified`, whose `requires false` an unverified
        caller does not check). No wrong `unsat` was found through them. (iii) Outside the
        verified configuration, and not fixed: **`--arithmetic none` answers `sat`** on
        `(< x 0)`, `(> x 0)`. With no arithmetic backend the arithmetic atoms are left
        unconstrained, and no `sat` → `unknown` downgrade applies (`arith_incomplete` and
        `is_exact` need a translator). A wrong `sat`, so phase-1 soundness is unaffected; it
        belongs with the downgrades of P8.1 (or `none` could downgrade every `sat` on an input
        with arithmetic).
      - **Behaviour.** Without `--verified-fragment` nothing changes, except that the four kinds
        of incremental script are now errors in every configuration. With it, a non-default
        search option is an error (`Error: "--verified-fragment: the soundness proof does not
        cover …"`, exit code 1) before the input is read. In a build with Z3,
        `--verified-fragment` now needs `--arithmetic internalincremental`. New run-time work:
        one pass over the commands, and the option comparisons.
      - New tests: in `config.rs`, `every_option_is_classified`, `defaults_are_verified` (the
        build without Z3), `accepts_defaults_given_explicitly`,
        `unconstrained_options_are_observational`, `rejects_each_search_option` (11 cases, each
        accepted without `--verified-fragment`), `rejects_lazy_dt_false`,
        `lists_every_violation`; in `theory_check.rs` the two above; and
        `tests/verified_configuration_test.rs`, which runs the binary: with the free options it
        answers `unsat` on an `Int` input, each rejected option gives an error and no answer,
        and the options are checked before the file is read.
      - Checked: `cargo verus verify` with the local build (solver 852, 0 errors; the spec crate
        is unchanged), build, `clippy --tests -D warnings` (also `--features minisat`), rustdoc
        (`--document-private-items -D warnings`), fmt, the unit tests (278 pass), the
        integration tests and doctests, the rejection tests (with the four new files), and the
        release regression suite (477 of 485 correct, 0 incorrect, the same 6 timeouts as P7.5). Not run: the `local-z3` build (no Z3 header on this
        machine; the `z3-solver` feature only adds the Z3 backends and changes the default of
        `--arithmetic`).
      - **Benchmark** (Verus suite, same setup as P1.4), the committed P7.5 tree vs this one, run
        back to back (both `--no-default-features` release builds): identical per-file results
        (3118 unsat, 24 unknown, 620 timeout, 1 error; no file is rejected by the new check),
        wall time 451.7 s vs 451.9 s. Neutral.
      - **For P7.7.** `SOUNDNESS_CLAIM.md` should state the verified configuration as enforced
        (the free options, and that `--verified-fragment` rejects the rest) and the script
        clause of T-F2; `ARCHITECTURE.md`'s description of the command line and of `main`'s
        checks (`reject_reserved_names`, `reject_incremental_commands`, the configuration
        check). The user decided on 2026-12-04 that `SOUNDNESS_CLAIM.md` says nothing about a
        build with Z3: the claim is stated for the `--no-default-features` build only, without
        mentioning the other builds.
- [x] P7.7 Document the final TCB and the verified configuration: update §2, the status
      header of this plan, `SOUNDNESS_CLAIM.md` and `ARCHITECTURE.md`, and the suggested order
      (§7) (2026-12-04).
      - **This plan.** The status header now states the final result: the claim, the counts,
        one line per phase, and the wrong answers the work found. §2 lists every component the
        claim rests on, with the inventory of what Verus admits, and now also the unverified
        input and configuration checks, the solver-state hooks (T-S1–T-S3), T-P1, and the call
        sites (S1–S18). The new §2.2 states the verified configuration and the claim: the build,
        the command line and its free options, the inputs accepted, the statement, what it
        rests on, and what it does not claim. The note on what is excluded now says that
        `--verified-fragment` rejects it. §7 is updated.
      - **`SOUNDNESS_CLAIM.md`.** A new first section, "The claim": the command line, the free
        options, the three conditions the solver checks (configuration, script shape, input
        fragment), the formal statement, and what is not claimed. Per the user's decision of
        2026-12-04 it states the claim for the `--no-default-features` build only and mentions
        no other build. The section on how the solver reaches the theorem gains a table of
        every clause producer with its step lemma and why the clause holds, and a closing
        section, "What the claim rests on", summarizes §2.
      - **`ARCHITECTURE.md`.** Corrected where it no longer matched the code: the clause queue
        is the propagator's verified `Glue` (§5.2 called it the field `disequalities`); the
        default arithmetic backend is driven directly by the translator, not through
        `IncrementalArithSolver`, which only the Z3 backend still uses (§1, §8.1, §8.2); the
        backend's state and `Rel::normalize` moved to `verified/` (§8.3); the propagator queues
        lemmas with `queue_proved_clause` (§10 named `queue_theory_clause`, deleted in P7.4);
        `Real` is rejected up front, not at registration (§13); NNF, Tseitin and the CNF cache
        are verified code (§3, §4). Added: the configuration check and the input checks of
        `main`, and where `Glue::new` is built (§4); `src/verified/`, `verification/spec/` and the
        rejection and configuration tests (§3); `--verified-fragment` (§12); the unsupported
        inputs (§13); and a new §14, "Verification".
      - **Inventory** (counted from the code on 2026-12-04, for §2): 6 axioms, 1
        `assume_specification` (`RBig::clone`), and 127 `external_body` functions with a
        postcondition, each tagged `TRUSTED (T-…)` (T-D3 27, T-P1 19, T-Y3 18, T-D2 13, T-S2 8,
        T-Y4 7, T-A2 6, T-Y1 5, T-C1 4, T-L2 4, T-A1 3, T-S1 3, T-Y10 3, T-Y2 2, and one each
        for T-D1, T-L1, T-S3, T-Y7, T-Y9). The other `external_body` items are the 10 opaque
        type wrappers and functions without a postcondition; the
        `external_type_specification`s only declare opaque types. No `admit` or `assume`.
      - **Soundness review.** Writing the claim down meant checking it against the input
        handling. (i) **A wrong `sat`, and a gap in T-F1's run-time check.** `gsubst_all`
        inlines `define-fun`s but not `define-fun-rec` or `define-funs-rec`, so their functions
        reached `Glue::new` as symbols that `ctx_sig` does not declare (T-Y6: the declared
        functions and constants; yaspar records them as `Defined`, like a `define-fun`), and
        S1 (`input_ok`) failed. The solver treats them as uninterpreted functions, which only
        drops their definitions, so no wrong `unsat` can come from them. But
        `(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (f (- x 1))))` with
        `(assert (= (f 3) 1))` was `sat`, also with `--verified-fragment` (it is unsat: `(f 3)`
        is 0). Fix: `theory_check::reject_recursive_definitions`, called by `main` in every
        configuration (the user decided on 2026-12-04 that the solver does not support
        recursive definitions), rejects both commands. T-F1's justification now names the new
        check (approved by the user on 2026-12-04). It also makes unreachable the proof
        tracer's panic on a recursive definition (`proof_tracer.rs`, "We do not handle
        recursive function definitions!"). No file of the regression or Verus suites uses
        them. (ii) Checked, no problem found: `:named` terms, `define-const` and nested
        `define-fun`s are inlined; 23 small scripts on the Core operators (n-ary `xor`,
        `=>`, chained `<`, n-ary `-` and `distinct`, Boolean `distinct`, `ite`) give the expected
        answers; `(_ divisible n)` is a type error in yaspar, so the ten `Int` operators are
        all of `Ints` that reaches the solver; a `Reset` would reset the `Context`, and it is
        rejected. (iii) A panic, not a wrong answer: a `distinct` over non-Boolean arguments
        that is assigned false panics in `process_assignment` ("We do not currently support the
        negation of a distinct"), which aborts through the callback (P8.2).
      - **Trust.** No admit, `assume`, T-P1 use or shim obligation is added, and nothing in
        `verus!` changed. T-F1's justification gains the recursive-definition check, approved
        by the user on 2026-12-04.
      - **Behaviour.** In every configuration, a script with `define-fun-rec` or
        `define-funs-rec` is now an error (exit code 1). Nothing else changes. New tests:
        `rejects_recursive_definitions` (`theory_check.rs`: both commands, and that `define-fun`
        and `define-const` are still accepted) and the regression files
        `rejection/define_fun_rec.smt2` and `rejection/define_funs_rec.smt2`.
      - Checked: `cargo verus verify` with the local build, from clean artifacts of both crates
        (spec 359, solver 852, 0 errors), build, `clippy --tests -D warnings` (also
        `--features minisat`), rustdoc (`--document-private-items -D warnings`), fmt, the unit
        tests (279 pass), the integration tests and doctests, the rejection tests (with
        the two new files), and the release regression suite (0 incorrect, the same 6 timeouts
        as P7.6). Not run: the
        `local-z3` build (no Z3 header on this machine).
      - **No benchmark.** No file of the Verus suite has a recursive definition (grep), and the
        new check is one more `match` per command, before the search; the search is unchanged.

The `sat` → `unknown` downgrades, formerly a phase 7 task, already exist in the exec code:
`arith_incomplete` and `!is_exact()` (opaque `div` / `mod`) in `cdcl_decision_procedure`, and
quantifiers in `main`. They matter for `sat` only, so they move to P8.1.

### Phase 8: Optional extensions

- [ ] P8.1 `sat` soundness. Build a model from the final check (e-graph classes,
      arithmetic model, datatype trees) and prove `models(I, F)`. This is hard, mainly
      for the datatype and uninterpreted-function parts. First, gather the existing
      `sat` → `unknown` downgrades (quantifiers present, in `main`; `arith_incomplete` and
      `!is_exact()`, in `cdcl_decision_procedure`) in one place, and state them as the
      conditions under which `sat` is claimed. (P7.6: `--arithmetic none` answers `sat` on unsatisfiable
      arithmetic, `(< x 0)`, `(> x 0)`, since neither downgrade applies without a translator.)
- [ ] P8.2 Panic freedom on the verified path (unwraps and indexing are partly free
      once the code is inside `verus!`). Today a panic in a callback aborts across the
      FFI boundary. (P7.7: one such panic is reachable from small inputs in the verified
      configuration: a non-Boolean `distinct` assigned false, `process_assignment`.)
- [ ] P8.3 Remove CaDiCaL from the TCB with a verified LRAT checker. The LRAT
      antecedents are already collected for `--proof`, but this adds an end-of-run cost
      that conflicts with the no-overhead preference, so it would be opt-in only.
      **Superseded for the default build (2026-12-19):** the default SAT solver is Sunstone,
      verified with Verus (T-SS1), so the default configuration trusts no unverified SAT
      solver. P8.3 remains an option for the `cadical` configuration only.
- [ ] P8.4 Verify `theory_check.rs` (`reject_unsupported_theories`,
      `reject_outside_verified_fragment`, since P7.6 `reject_incremental_commands`,
      `reject_reserved_names` and, since P7.7, `reject_recursive_definitions`) and the configuration check (`config.rs`), so that T-F1, the
      script clause of T-F2 and the verified configuration come from code rather than from
      trust.

## 7. Suggested order

P0.3–P0.4 → P0.2 → P0.6 (all done 2026-11-10; P0.5b moves into P1.3) → P1 (skeleton with admits, so the whole chain is in place early) → P2 (small,
and it validates the yaspar trust layer) → P3.1/P3.2 → P3.3 → P3.4 (all done) → P6 → P4 → P5 (P4–P6 done 2026-11-24) → P7.1–P7.4
(A3; P7.1–P7.3 done 2026-11-24, P7.4 2026-11-30) → P7.5–P7.7 (close-out; P7.5 done 2026-11-30,
P7.6 2026-12-01, P7.7 2026-12-04). Phases 0 to 7 are complete. The
e-graph and arithmetic were the two largest efforts, and they were independent of each
other once P1 was in place.

What is left is phase 8, all optional. Its tasks are independent: P8.4 (verify the input and
configuration checks) and P8.2 (panic freedom) shrink what the `unsat` claim trusts or leaves
out; P8.1 (`sat` soundness, starting with gathering the downgrades) is the largest; P8.3 (an
LRAT checker for CaDiCaL) is opt-in only, because of its run-time cost.

## 8. Risks and open questions

- **Trusted-axiom soundness.** The trusted assumptions (§2.1) are unchecked. Keep them
  minimal and review them carefully. A contradictory axiom would make every proof
  vacuous. The `sanity.rs`-style checks help, but they do not cover exec axioms.
- **Verus language coverage.** Trait objects, generic `EgraphTrait`, closures and
  iterator chains (`.iter().map().collect()` is common in `solver_state.rs`,
  `egraph.rs`, and `lra_solver.rs`), `Rc`/`RefCell` (`cadical_propagator.rs`, `cdcl.rs`,
  `quantifier.rs`), and `format!`/`debug_println!` all need rewrites or `external_body`
  wrappers. Rough counts on the main targets: lira.rs has about 250
  `unwrap`/`expect` and about 112 `panic!`/`assert!`; lra_solver.rs about 140 and 126.
- **Panics in verified code.** Verus requires `panic!`/`unwrap` to be provably
  unreachable inside `verus!`. Either prove them unreachable (a bonus: panic freedom),
  or keep panicking paths in small `external_body` helpers.
- **Performance.** Any rewrite forced by verification must be benchmarked
  (`scripts/run_verus.py`). Ghost code itself is free. One rewrite is not free in principle:
  since P3.3, a Skolemization drops the NNF cache (the entries' claim does not survive the
  signature extension). It happens at most once per quantifier, and the Verus suite is unaffected,
  but a quantifier-heavy workload could notice.
- **Proof engineering lessons so far.** Quantifiers inside the recursive `eval` do not
  instantiate reliably, so they now live in small non-recursive helpers (`all_true`,
  `any_true`, `pairwise_distinct`). Large predicates (`wf_interp`, `models`) are opaque
  to avoid rlimit blowups. Quantifier binders (`Forall`/`Exists` in `eval`) still have
  inline quantifiers, so expect to need dedicated unfolding lemmas for them in P2/P3.
  `lemma_eval_agree` and `lemma_skolem_choice` show the pattern that works: an
  `assert forall` with the same trigger as `eval`'s binder (`bind(env, vars, vals)`)
  to relate two quantifier values, and `choose` with that trigger to extract a
  witness. Or-patterns in `ensures` `match` clauses did not unfold at call sites; use
  a projection function instead (`term_args`).
- **Resolved (2026-11-17):** the conflict "shrinking" at `cadical_propagator.rs:530`
  only removes repeated literals, so it keeps the clause valid (P4.4; verified in P4.3 for the
  e-graph conflicts).
- **Resolved (2026-11-23):** verification targets only the default configuration (no flags
  other than `--verified-fragment`, `--no-default-features` build; §1). `--eager-qi`, `--lazy-dt=false`, `--ddsmt` and
  the other non-default options are out of scope for now. Since P7.6 `--verified-fragment` rejects them.
