# Sundance Architecture

This document describes the high-level architecture and main design decisions of
Sundance, an SMT solver for program verification written in Rust. It is drawn from
the source in this repository and from the TACAS submission *"Sundance: A Simple SMT
Solver for Program Verification"* (`sundance-paper_TACAS_submission.pdf`). Where the
two disagree, the code is authoritative; those spots are flagged as **Note**.

## 1. Goals and scope

Sundance targets the narrow SMT fragment that auto-active verifiers (Verus, Dafny, F⋆)
actually emit: Boolean structure, equality with uninterpreted functions (EUF), linear
integer arithmetic, algebraic datatypes, and quantifiers with user-supplied patterns.
Three design goals drive the architecture (paper §1–2):

| Goal | How it shows up in the code |
|---|---|
| **Transparency**: small codebase, few heuristics | One CDCL(T) loop, one e-graph, one simplex-based arithmetic solver. No MBQI, no enumerative instantiation, no theory propagation, and almost no preprocessing. |
| **Trustworthiness**: every `unsat` has a proof | Every theory lemma and quantifier instance goes to the SAT solver as a clause and is logged as an eDRAT step. In addition, the `unsat` answer of the default configuration is verified in place with Verus (§14). |
| **Modularity**: swappable components | The SAT solver sits behind IPASIR-UP. The e-graph sits behind `EgraphTrait`. Arithmetic backends are chosen with `ArithSolver`; the default one is driven directly by the verified translator, the Z3 one through the `IncrementalArithSolver` trait (§8.2). |

Supported input is SMT-LIB 2 (`.smt2`). Output is `sat`, `unsat`, or `unknown`.
When quantifiers are present, a `sat` result is reported as `unknown` (`src/main.rs`).

## 2. Big picture

```
  .smt2 ──► yaspar / yaspar-ir ──► theory_check ──► let-elim + define-fun
            (parse, typecheck,     (reject BV,       inlining (gsubst_all)
             hash-consed Terms)     strings, arrays,       │
                                    sets, regex,           ▼
                                    ground non-linear) NNF ──► Tseitin CNF ──► propositional skeleton
                                                       │        (cnf.rs)      Vec<Vec<i32>>
                                                       ▼
                                          SolverState::insert_predecessor
                                          (register every subterm in e-graph,
                                           collect Int terms and quantifiers)
                                                       │
                                                       ▼
                         ┌──────────────── cdcl_decision_procedure (cdcl.rs) ───────────────┐
                         │                                                                   │
                         │   Sunstone (default) /  ◄── IPASIR-UP ──►  CustomExternalPropagator│
                         │   CaDiCaL / MiniSat-UP                     (cadical_propagator.rs;│
                         │   (Boolean search,                          behind the verified   │
                         │                                             shell on Sunstone)    │
                         │    learned clauses,          notify_assignment ─► e-graph (eager) │
                         │    proof tracer callbacks)                     └─► arithmetic (eager, incremental)
                         │                              cb_check_found_model ─► arithmetic check
                         │                                  + Nelson–Oppen probe            │
                         │                                  + datatype occurs check         │
                         │                                  + quantifier round (lazy)       │
                         │                  responses / cb_add_external_clause ◄─ clause queue│
                         └───────────────────────────────────────────────────────────────────┘
                                                       │
                                                       ▼
                                      sat / unsat / unknown  (+ eDRAT proof on unsat)
```

This is a standard **CDCL(T)** architecture with one strong restriction: **theory
modules affect the search only by adding clauses.** They never propagate literals,
supply reasons, or (apart from one datatype heuristic) influence decisions. That rule
keeps the SAT interface small and makes proof logging close to free (§8).

## 3. Source layout

| Path | Role |
|---|---|
| `src/main.rs` | CLI entry: configuration check → parse → typecheck → input checks (`theory_check`) → let/define-fun elimination → `Glue::new` → NNF → Tseitin → side constraints → `cdcl_decision_procedure`. |
| `src/config.rs` | `clap` CLI (`Args`), `SatBackend`, and the `--verified-fragment` configuration check (`Args::reject_outside_verified_configuration`). |
| `src/cdcl.rs` | Builds the SAT backend, arithmetic backend, propagator, and proof tracer. On Sunstone it hands over to the verified driver `solve_sunstone`; on CaDiCaL and MiniSat it adds the initial clauses and runs `solve()` itself (`solve_pull`). Writes proofs. |
| `src/cadical_propagator.rs` | `CustomExternalPropagator`: the CDCL(T) callback code, which pushes clauses through a `ClauseSink`. `CadicalPropagator` wraps it for the pull-style backends (CaDiCaL with the `cadical` feature, MiniSat with `minisat`), owns the glue, and implements their IPASIR-UP traits. |
| `src/verified/sunstone_driver.rs`, `src/verified/sunstone_shell.rs` | The verified Sunstone driver (`solve_sunstone`) and the verified propagator shell around `CustomExternalPropagator` (§5.2). |
| `src/sunstone_tracer.rs` | `SunstoneTracer`: Sunstone's proof tracer, forwarding to `SMTProofTracer` (§10). |
| `src/solver_state.rs` | `SolverState`: the central mutable state (term tables, e-graph, CNF cache, quantifiers, datatype info). `insert_predecessor` registers terms. `process_assignment` maps a SAT literal to e-graph operations. |
| `src/solver_types.rs` | Solver-level types: `Assertion`, `ConstructorType`, `Quantifier`, `Polarity`, `TermOption`. |
| `src/cnf.rs` | The `CNFConversion` trait (NNF and Tseitin of a term), clause helpers, and the re-export of `CNFCache` (term uid ↔ SAT var). The NNF, the Tseitin encoding and the cache themselves are verified code (`src/verified/nnf.rs`, `tseitin.rs`, `cnf_cache.rs`). |
| `src/preprocess.rs` | `check_for_function_bool`: per-term side clauses for `ite`, `abs`, Boolean subterms under functions, and datatype axioms. A thin wrapper around the verified traversal `src/verified/side.rs` (the eager datatype axioms are `src/verified/dt_axioms.rs`); also the `--ddsmt` quantifier constraints. |
| `src/theory_check.rs` | Rejects, up front, inputs Sundance cannot reason about or would misread: unsupported sorts and `match`, ground non-linear `*`, redeclared `Int` names, incremental scripts, recursive definitions, and (under `--verified-fragment`) parametric sorts (§4). |
| `src/egraphs/` | `traits.rs` (`EgraphTrait`, `Conflict`, `EgraphResult`). `basic/` holds the e-graph implementation (union-find + proof forest + signature table + e-matching). |
| `src/arithmetic/` | Arithmetic dispatch (`lp.rs`), incremental backends (`incremental_solver/`), the internal LIA/LRA/LIRA solver (`lia/`), the Z3 backend (`z3lp.rs`, feature-gated), and Nelson–Oppen helpers. |
| `src/datatypes/` | Datatype metadata (`process.rs`), constructor/selector/tester axioms (`axioms.rs`), acyclicity and lazy case splits (`occurs_check.rs`). |
| `src/quantifiers/` | E-matching-based instantiation rounds (`quantifier.rs`), skolemization (`skolem.rs`), and Simplify/Z3-style trigger inference (`trigger_inference.rs`). |
| `src/proof/` | eDRAT proof tracer (`proof_tracer.rs`), the SAT solver's tracer events (`proof_callbacks.rs`: the `on_*` methods, and CaDiCaL's `ProofTracer` impl with the `cadical` feature), and format definitions. |
| `src/stats.rs`, `src/log.rs`, `src/utils.rs` | `--stats` counters, the `debug_println!` macro, and deterministic collection aliases. |
| `src/verified/` | Code verified in place with Verus, and its trust layers (§14): the glue that owns the clause queue and the ghost state (`glue.rs`), the NNF, Tseitin and side-constraint producers, the term table and CNF cache, the e-graph's proof forest and conflicts, the quantifier instances and Skolemizations, the datatype lemmas, the arithmetic translator and the default backend's state, forms and simplex basis, the Sunstone driver and shell, and the trusted specs of yaspar, CaDiCaL (the `cadical` feature), dashu, the collections, `SolverState` and the simplex solver (`*_spec.rs`). |
| `verification/spec/` | The workspace crate `sundance-spec`: the semantics of terms, clauses and interpretations, and the soundness theorems the verified code instantiates. |
| `tests/`, `benches/` | Regression suite (`tests/regression/smt_files` + `expected_results.json`, plus the inputs that must be rejected, `tests/regression/rejection`), eDRAT and incremental LIRA tests, the verified-configuration test (`verified_configuration_test.rs`), and criterion benchmarks for the tableau and LIA solver. |
| `scripts/` | Benchmark drivers (`run_verus.py`, `run_verus_all.sh`) and CDF plotting. |

External crates that carry real weight:

- **`yaspar-ir`** (pinned `=2.7.7`): SMT-LIB parsing, typechecking, the hash-consed
  `Term` AST and its `Context` allocator, let-elimination, substitution, and global
  `define-fun` substitution. Every term has a stable `uid()`, which Sundance uses as
  its primary term key.
- **`cadical-sys`** (optional, `cadical` feature): CaDiCaL bindings, pinned to a fork on
  CaDiCaL 3.0.1, which Sundance needs for the `elevate` option.
- **`sat-interface`**: the clause/formula types, plus the optional MiniSat-UP backend
  (`--features minisat`).
- **`sunstone`** and **`ipasir-spec`**: the Verus-verified SAT solver Sunstone and its
  IPASIR-UP specification, as path dependencies on a sibling checkout
  (`../ArgAtsScienceSunstone`, pinned commit in `Cargo.toml`) until Sunstone is published.
  The default SAT backend (§5.1).
- **`z3`** (optional, `z3-solver` feature): Z3 as an arithmetic backend.
- **`dashu`** / **`num`**: arbitrary-precision integers and rationals for arithmetic.

## 4. Front end: parsing to the propositional skeleton

`src/main.rs` runs these steps:

0. **Configuration check** (`Args::reject_outside_verified_configuration`, `config.rs`), before
   the input is read. Under `--verified-fragment`, any search option without its default value
   is an error (§12, §14). Without the flag it accepts everything.
1. **Parse and typecheck** with `yaspar` / `yaspar-ir`. Then three checks on the commands
   (`theory_check.rs`), before the `assert` terms are collected:
   - `reject_reserved_names` rejects a declared sort named `Int`, or a declared function,
     constant, constructor or selector named like an `Int` operator (`+`, `<`, `abs`, …).
     yaspar rejects these itself when the logic has the Ints theory, but not otherwise, and
     Sundance reads those names as integer arithmetic.
   - `reject_incremental_commands` rejects `push`, `pop`, `reset`, `reset-assertions` and
     `check-sat-assuming`, and any `assert` after the first `check-sat` or `exit`. Sundance
     answers one question, whether all the script's assertions hold together, which is the
     script's query only if the script is one non-incremental query.
   - `reject_recursive_definitions` rejects `define-fun-rec` and `define-funs-rec`. Step 3
     cannot inline them, and the solver has no other use for them: their functions would be
     uninterpreted, and a `sat` answer wrong.
   - Under `--verified-fragment`, `reject_outside_verified_fragment` rejects parametric
     datatypes and sorts.
2. **`reject_unsupported_theories`** (`theory_check.rs`): any subterm whose sort is
   BitVec, String, RegLan, Array, Set or Real is an error, and so is `match`. Without this
   check, unknown operators would silently become uninterpreted functions, which is unsound
   for `unsat`.
3. **Let-elimination and global substitution** (`let_elim`, `gsubst_all`), which inline
   `define-fun` bodies. The inlined bodies have not been through step 2, so `main`
   let-eliminates the result again and reruns `reject_unsupported_theories` on it. The
   verified glue is then built (`Glue::new`, `src/verified/glue.rs`) over these expanded
   assertions: they are the `F` of the soundness theorem (§14). Steps 4 to 7 run per
   assertion, and step 8 once they are done for all of them.
4. **`NonlinearityCheck`**: rejects *ground* non-linear `*`. Products under binders are
   exempt, because the Verus prelude axiomatizes `Mul` with `(* x y)`. The check is
   therefore incomplete: an instantiation can still produce a ground non-linear term
   at solve time.
5. **NNF** (the verified `src/verified/nnf.rs`, cached per `(uid, polarity)`). Boolean `=`
   becomes ↔. Quantifiers are kept as atoms.
6. **Term registration**: `SolverState::insert_predecessor` registers every subterm
   bottom-up in the e-graph. Quantifiers are registered as opaque nodes. Int-sorted
   terms are marked arithmetic, and quantifiers are recorded along with their compiled
   trigger patterns.
7. **Tseitin CNF** (`Glue::encode_input`, the verified `src/verified/tseitin.rs`). The
   encoding is bidirectional, so an atom's variable is equivalent to the subformula, not just
   implied by it. `CNFCache.var_map` / `var_map_reverse` map term uids to SAT variables.
8. **Side constraints** (`Glue::side_constraints`, the verified `verified::side` traversal,
   also reachable as `preprocess::check_for_function_bool`): for each `ite` term,
   `b ⇒ t = t1` and `¬b ⇒ t = t2`; for `abs`, the analogous axioms. Boolean subterms
   nested inside functions also get Tseitin-encoded, and datatype axioms are emitted.
   These clauses are added as `Theory::Datatypes`-labelled theory clauses.

`true` and `¬false` are asserted so that both constants exist in the variable map and
in the e-graph.

**Minimal preprocessing.** The paper credits Sundance's strong results at short time
budgets (70–75% of Verus queries solved within 1 s) to doing almost no preprocessing.
The proof format reinforces this: eDRAT cannot express preprocessing steps, so
avoiding them keeps the proofs complete.

## 5. The CDCL(T) loop

### 5.1 SAT backend

`cdcl.rs` uses **Sunstone** (the default), a boxed **CaDiCaL** solver
(`--sat-backend cadical`, which requires `--features cadical`), or a **MiniSat-UP** solver
(`--sat-backend minisat`, which requires `--features minisat`). The default build has no
C++ SAT solver.

**Sunstone** is a CDCL solver verified with Verus. Its `unsat` comes from the verified driver
`solve_sunstone` and is part of the verified claim, so `--verified-fragment` accepts it (§14).
Sunstone has no `elevate` option and needs none: it backjumps minimally on external clauses
itself. Its initial phase is `true`; it uses Luby restarts, LBD-based clause deletion and
chronological backtracking, and has none of CaDiCaL's inprocessing. `cdcl.rs` creates the
solver and connects the proof tracer (§10) and the terminator, because Verus rejects the
`dyn` arguments of those two methods (the call-site obligation S19). The verified driver
`solve_sunstone` (`src/verified/sunstone_driver.rs`) then:

1. gives it the input CNF and the side constraints (`Glue::add_buffered_sunstone`), each
   recorded with the proof tracer first;
2. builds the verified shell (§5.2), which takes the glue and the callback code, and connects
   it. Sunstone takes it by value, so the clauses go in before it is connected, unlike on
   CaDiCaL;
3. observes the initial variables, then runs `solve()`;
4. takes the shell back with `disconnect_external_propagator()`. It answers `unsat` only if
   Sunstone's state proves the glue's input unsatisfiable, and hands the callback code back
   for the shared post-processing (the `unknown` downgrades, the trail log, the stats).

Panics on this backend unwind through Rust (exit status 101) instead of aborting at the
FFI boundary.

**CaDiCaL** (`--features cadical`) must be ≥ 3.0.1, because Sundance sets `elevate` (default
3, `--elevate`, which exists only with the feature). With `elevate`, adding an external
clause backjumps only as far as needed. Without it, every batch of quantifier instances would
throw away most of the trail. Its `unsat` comes from the verified exit `Glue::unsat_cadical`,
under the trusted T-C1. **MiniSat** is configured with initial phase `true`, matching the
others. The paper (App. B) shows that phase `false` costs about 30 percentage points on
Verus. Both are pull-style: `solve_pull` (`cdcl.rs`) connects `CadicalPropagator`, adds the
buffered clauses and solves.

A `DeadlineTerminator` implements `--timeout`. Branch-and-bound inside the internal
arithmetic solver runs inside a callback where the terminator is never polled, so it
checks the same deadline itself through `SolverConfig::deadline`.

### 5.2 `CustomExternalPropagator`

The callback code (`cadical_propagator.rs`) owns `&mut SolverState`, the proof tracer, the
arithmetic translator, and the pending quantifier queue. It reads the verified `Glue` (which
holds the outgoing clause queue and the ghost state of the soundness proof) and a
per-variable assignment array (`(level+1) * sign`) by shared reference, and it pushes every
clause through a `ClauseSink`: as a proved buffer, a Skolemization batch, or, only for the
arithmetic backends outside the verified configuration, an unverified clause. On CaDiCaL and
MiniSat, `CadicalPropagator` owns the glue and the assignment array, and the sink is the
glue itself, which queues each request right away through its verified methods. IPASIR-UP
callbacks:

| Callback | What Sundance does |
|---|---|
| `notify_assignment(lits)` | For each literal: record its level, then `process_assignment` merges the atom's e-class with `true` or `false`. An (in)equality asserts `=`/`≠` in the e-graph, and a datatype tester runs the constructor bookkeeping. Next, drain e-graph merges into the arithmetic backend and feed it the literal (`on_literal`). Then run optional eager QI, and finally `check_partial_arithmetic_trail` (incremental simplex on the partial trail). Any conflict is queued as a clause. |
| `notify_new_decision_level` | Push a level in the e-graph and in the arithmetic backend, and record the level's "hash" stamp. |
| `notify_backtrack(level)` | Clear assignments above `level`, bump the hash, call `egraph.backtrack_to(level)`, and backtrack arithmetic. Re-drain merges re-fired by the e-graph's replay. |
| `cb_check_found_model(model)` | **Final check** on a complete Boolean model (see 5.3). Returns `false` and queues clauses if anything is wrong. |
| `cb_has_external_clause` / `cb_add_external_clause_lit` | Hand queued clauses to the SAT solver one literal at a time (`Glue::next_lit`). All are marked **non-forgettable**. |
| `cb_decide` | Only for recursive datatypes: prefer unassigned base-case tester literals. Otherwise returns 0. |
| `cb_propagate` / `cb_add_reason_clause_lit` | Not used. They always return 0, because Sundance does no theory propagation. |

New SAT variables are created during search (quantifier instances, Nelson–Oppen
atoms, explanation equalities). `sync_new_vars` registers them as *observed*
variables with the SAT solver and with the proof tracer.

**On Sunstone** (`src/verified/sunstone_shell.rs`). Sunstone's propagator trait is
response-style: every callback returns a `CallbackResponse` with the new clauses, whole, and
the new observed variables. The verified `Shell` owns the glue, the callback code and an
assignment mirror, and carries the facts the `unsat` exit needs through `solve()` as a type
invariant. Each callback swaps the shell out, feeds the notification to the mirror, and runs
the callback code, which collects its pushes as requests (`Req`) instead of queueing them. The
shell checks each request at run time (its signature anchor, that its clauses are proved, and
its literal descriptions against the shell's literal mirror) and pushes it with the verified
`push_*` methods. A failed check poisons the shell, so the driver never answers `sat`. The
shell then builds the response from the glue's queue (`Glue::next_lit`), registering each
literal with the proof tracer and counting the clauses, so the clause order (the last queued
clause first), the counts and the proof registrations are the same as on CaDiCaL. Clauses
reach Sunstone after every callback rather than when CaDiCaL asks. The observed-variable sink
is `ObservedSink::Pending`: new variables are collected and reported in the next response.
Sunstone checks the protocol at run time, so the shell also:

- turns `cb_check_found_model` into `Accept`, or `Reject(response)` only with a non-empty
  response (checked at run time);
- passes a `cb_decide` literal on only if the mirror says it is observed and unassigned;
- uses the trait's default `cb_propagate` (no propagation).

### 5.3 Final check (`cb_check_found_model`)

When the SAT solver has a full assignment that the eager modules accepted:

1. If clauses are still queued, reject.
2. If the previous quantifier round left a **pending batch**, materialize *one* more
   instance and reject. Arithmetic and datatype checks are not re-run.
3. **Arithmetic check.** The incremental backend calls `check()`; the non-incremental
   backends run `check_integer_constraints_satisfiable` from scratch. `Unsat` yields a
   `Theory::QfLia` lemma; with the default backend, a clause proved valid (§8.2). `Unknown` (for example, B&B hit the deadline) sets
   `arith_incomplete`, so a later `sat` is downgraded to `unknown`.
4. **Model-based Nelson–Oppen.** If arithmetic is `Sat`, it returns classes of terms
   that share a model value. For each pair not already merged, the propagator opens a
   probe level in the e-graph and tentatively merges the pair. The pair is flagged when
   either of these happens:
   - the merge causes an e-graph conflict;
   - by congruence, the merge joins two classes the arithmetic model keeps apart
     (`probe_breaks_arithmetic_model`).

   For each flagged pair, the propagator emits the trichotomy lemma
   `x < y ∨ x > y ∨ x = y` (at most one per pair, ever). It also emits the e-graph
   conflict clause. All probe merges are then undone. This creates lemmas only for the
   interface equalities that actually matter to the e-graph. The number of conflicts
   per round can be capped with `--max-arith-conflicts-per-round`.
5. **Datatypes**, only when recursive datatypes exist:
   - run the occurs check (acyclicity), producing a conflict along the cycle;
   - then add deferred "exactly one tester" case splits for datatype terms that are
     still uninitialized.
6. **Quantifier round** (§7). If it produces instances, materialize up to `batch_cap`
   (default 85) of them and reject. If it produces nothing, **accept the model**.

## 6. E-graph (`src/egraphs/`)

The e-graph is the central data structure. It handles EUF reasoning and serves as the
term index for e-matching. Arithmetic and datatype reasoning also learn equalities
through it.

**Interface.** `EgraphTrait` (`traits.rs`) covers term registration (`register_term`,
`register_constant`, `register_opaque`), pattern compilation, `assert_equal` /
`assert_disequal` / `assert_distinct` (each returning an optional `Conflict` of
equality pairs plus the violated disequality literal), `find` / `are_equal`,
`match_triggers`, `notify_new_decision_level` / `backtrack_to`, `explain_equality`,
and the arithmetic merge queue (`mark_arithmetic`, `drain_arithmetic_equalities`). The
trait also has hooks for watched-literal propagation and decisions (`register_eq`,
`make_decision`), but they are stubs.

> **Note:** `SolverState.egraph` is the concrete type `egraphs::basic::Egraph`, not a
> generic parameter or a trait object. Swapping implementations, as with the paper's
> Semper experiment, means changing that type. The Semper integration is not in this
> repository.

**Implementation** (`basic/egraph.rs`), following Nieuwenhuis–Oliveras:

- **Union-find with a proof forest** (`proofforest.rs`; the forest itself, with the term
  slots and the backtrack stack, is the verified `ProofForest` in
  `src/verified/proof_forest.rs`). Each node has at most one
  outgoing edge: either an *equality edge*, which records an asserted equality, or a
  *congruence edge*, which records the argument pairs. A merge re-roots one tree so
  that edges always connect terms that were actually equated. To explain `s = t`, the
  e-graph walks both paths to the least common ancestor (`leastcommonancestor`) and
  recursively expands congruence edges. The result is a conflict clause over SAT
  literals only. `SolverState::make_eq` allocates a fresh equality atom when an
  argument pair has none.
- **Every term is in the e-graph, including Booleans.** Assigning an atom merges it
  with `true` or `false`, so congruence reasons directly about predicates and `ite`.
- **Signature table** (`sig_table`, keyed by `(op, [find(child)…])`) for congruence
  detection. The paper reports +3.7% Verus queries solved.
- **Constants as class representatives**, so a `true`/`false` (or `3`/`4`) clash is a
  single comparison. The paper reports +9.9%, the largest single improvement during
  development.
- **No theory propagation.** It was tried, made no measurable difference, and was
  removed for simplicity.
- **Backtracking.**
  - Merges are recorded on the forest's backtrack stack and undone in reverse
    (`ProofForest::pop_union_above`).
  - Signature-table edits are kept on `sig_trail` and replayed with their stored keys.
  - Stale predecessor and disequality entries are invalidated lazily by
    `(level, hash)` stamps rather than deleted. `SolverState` uses the same stamps
    (`current_hash`, `hash_at_level`, `is_valid_hash`) for datatype constructor
    bookkeeping.
  - Terms created during search (quantifier instances, datatype axioms) are permanent.
    After a backtrack, their parent links are re-inserted
    (`predecessors_created_by_quantifiers`), and their signatures are re-probed
    (`union_to_eclass`) to rediscover congruences. Both are kept per level, so only
    the undone levels are reprocessed.
- **Arithmetic hand-off.** The e-graph marks Int-sorted terms (`int_terms`). With
  incremental arithmetic enabled, it pushes every merge of an arithmetic class (direct
  or congruence-derived) onto `arithmetic_merge_queue`. Callers must drain the queue
  before advancing the decision level.
- **E-matching**: top-down backtracking matching in the style of Simplify
  (`match_patterns`, `match_subpatterns`), modulo the current e-classes.
  `function_maps` indexes applications by head symbol.

`Op` (`basic/repr.rs`) covers uninterpreted applications, `=`, `ite`, `not`, `and`,
`or`, `=>`, `distinct`, constants, and pattern variables. Quantifiers are opaque nodes.

## 7. Quantifiers (`src/quantifiers/`)

**Quantifiers as literals.** Quantifiers are not preprocessed. Each quantified formula
is a SAT atom stored as an opaque e-graph node. The quantifier's syntactic kind, the
sign of its literal, and its assignment combine (an XOR) into an effective polarity:

- a universal assigned true (or an existential assigned false) is **instantiated**;
- the opposite case is **skolemized**, at most once (`Quantifier.skolemized`), or
  always when `--eager-skolem` is set.

This choice is a heuristic. Both producers are verified for either kind of quantifier,
and each reads the kind off the term rather than from the choice, so picking the "wrong"
mode costs search time, not soundness (`VERIFICATION_PLAN.md`).

**Triggers.** Each `:pattern` is compiled to an e-graph `Pattern` when the quantifier
is registered. Patterns inside one multi-pattern are matched jointly; multiple
multi-patterns are alternatives. A `forall` with no pattern **panics** unless
`--infer-triggers` is set. With the flag, `trigger_inference.rs` follows Z3/Simplify:

- collect uninterpreted-head candidates;
- drop `:no-pattern` terms, looping candidates, and larger candidates;
- prefer single-term triggers;
- otherwise build a greedy multi-pattern.

The Dafny and F⋆ evaluation in the paper uses inferred triggers.

**Rounds against a fixed e-graph** (`instantiate_quantifiers`). For every assigned
quantifier, matching runs against the *current* e-graph, and every match is recorded
in a `PendingInstantiations` queue *before* any instance is added. A round's matches
therefore do not depend on the order in which instances are added. The paper reports
this as faster and more robust (+0.6%). Duplicates are filtered with
`SolverState.added_instantiations`, keyed on the substitution restricted to the
variables that actually occur in the body.

**Lazy batches** (`materialize_next`). Matching is cheap, but materializing an
instance is expensive: substitution, NNF, `insert_predecessor`, Tseitin, side
constraints, and proof steps. Instances are therefore materialized at most
`--batch-cap` (85) per final check, and then one per subsequent full model. A new
round starts only when the queue is empty. Bounding the batch lets the SAT solver
react to early conflicts. Combined with CaDiCaL's `elevate`, the paper reports +2.1%.

**Instance clauses.** Body clauses that only define Tseitin variables stay ungated.
Only the top-level unit is guarded as `¬Q ∨ body`. Guarding every clause would block
propagation through the body's structure and badly hurt search. Skolemization, by
contrast, guards every clause with the skolemized literal.

**Eager QI** (`--eager-qi N`, default 0 = off) optionally instantiates on partial
assignments: up to N instances per decision level, or one full round per level if
N < 0. Skolemization always waits for a complete model.

**Finding from the paper.** Simple e-matching is not the bottleneck on Verus. It *is*
the bottleneck on very large F⋆ (DICE⋆) queries, where Z3's code trees win. Because
matching lives behind the e-graph interface, a faster algorithm can be substituted.

## 8. Arithmetic (`src/arithmetic/`)

The paper bases the arithmetic solver on Dutertre–de Moura and Bromberger. It aims for
simplicity and determinism over peak speed, and targets the small-to-medium linear
systems that verification produces.

### 8.1 Backends and dispatch

`ArithSolver` (`lp.rs`) has five variants, selected with `--arithmetic`:

| Variant | Kind | Implementation |
|---|---|---|
| `InternalIncremental` | Incremental, synced with the SAT trail. The default without Z3, and the only one `--verified-fragment` accepts | `verified/lira_state.rs::LiraIncrementalState` (the unverified `new` / `try_*` entry points and the trait impl stay in `incremental_solver/lira.rs`) |
| `Z3Incremental` | Incremental (needs `z3-solver`) | `incremental_solver/z3.rs::Z3IncrementalState`. Uses one Z3 `push` per constraint, tracker Booleans with `check_assumptions`, and re-asserts definitions after `pop`. |
| `Internal` | Rebuilds the problem from scratch at each final check | `lialp.rs` → `lia/frontend.rs::solve_ctx_raw` |
| `Z3` | Rebuilds from scratch (needs `z3-solver`) | `z3lp.rs` |
| `None` | No arithmetic | — |

> **Note:** the CLI default is `z3incremental` whenever Sundance is built with a Z3
> feature. That includes a plain `cargo build`, because `bundled-z3` is the Cargo
> default. Otherwise the default is `internalincremental`. The paper's evaluation and
> commit #247 treat the internal solver as the default. In the paper, Z3 arithmetic is
> an alternative that regresses (87.4% → 85.8% on Verus), because keeping Z3 in sync
> with the trail requires redundant work.

The from-scratch backends run only in `cb_check_found_model`. They extract
constraints over e-class roots and additionally run preprocessing and equality
elimination (`lia/preprocess.rs`, `lia/equality_elim.rs`). They are kept mainly for
comparison.

### 8.2 The incremental interface

`IncrementalArithSolver` (`incremental_solver/mod.rs`) is the swappable trait, keyed by
opaque `VarId`s. The translator reaches the default backend directly, not through the trait:
its backend is an enum, `Backend::Lira(LiraIncrementalState)` (built by
`ArithTranslator::with_lira`) or `Backend::Other(OtherBackend)`, an opaque
`Box<dyn IncrementalArithSolver>` (the Z3 incremental backend, `ArithTranslator::with_backend`). This is what lets the verified
translator and backend move in lockstep, so that a conflict of the default backend comes
back as a clause proved valid (`ArithTranslator::lemma_conflict_valid`;
`PartialOutcome::Proved` / `CheckOutcome::Proved`), which the propagator queues with
`queue_proved_clause`. `LiraIncrementalState` still implements the trait, for its unit tests.
The operations, as the trait names them:

- `register_var(definition)`: a definition is a permanent fact. Compound terms become
  variables defined by a linear expression.
- `push_constraint(c, lit)` and `push_equality(a, b, lit)`: `lit` must be citable in an
  explanation.
- `notify_new_decision_level` and `notify_backtrack(level)`.
- `check()` returns `Unsat(clause)`, `Sat(value → VarIds)`, or `Unknown`.
- `check_partial_trail()` is a cheap feasibility check on the partial assignment, run
  only after every 32 new constraints (`PARTIAL_CHECK_ASSERTION_BATCH`,
  `verified/lira_state.rs`).
- `is_exact()`.

`ArithTranslator` (verified, `verified/translation.rs`; re-exported from
`incremental_solver/translation.rs`) sits between the propagator and the trait:

- **Atoms.** `on_literal` turns `<=`, `<`, `>=`, `>` atoms (either polarity) into
  `Leq`/`Lt` constraints.
- **Equalities never arrive as atoms.** They reach arithmetic only as **e-graph
  merges**. The e-graph queues every merge involving an Int class.
  `drain_merges` turns each one into an equality literal (`make_eq`) and pushes it
  with `push_equality`.
- **Disequalities stay in the e-graph.** This avoids splitting `x ≠ y` into
  `x < y ∨ x > y`.
- **Model.** `check` reports model values grouped by e-class root, for Nelson–Oppen
  (§5.3, step 4).

### 8.3 Internal LIRA solver (`lia/`, `incremental_solver/lira.rs`, `verified/lira_*.rs`)

The incremental path's state, its affine forms (`verified/lira_forms.rs`: each `VarId`'s
form, the `div` / `mod` quotient rows and the relation of each pushed constraint) and its
variable allocator (`verified/lira_vars.rs`) are verified code, as are the simplex basis
(`verified/basis.rs`) and branch-and-bound's bounds and conflicts (`verified/branch.rs`). The
search itself (`LIRASolver::solve`) is unverified and reaches the basis only through its
verified methods.

- **Normalization** (`Rel::normalize`, `tighten_integral` in `verified/linear_rel.rs`):
  - collect terms, order variables deterministically, and make the coefficients
    coprime integers with a positive leading coefficient;
  - divide by the coefficient GCD and round the bound (for example, `<` becomes
    `≤ ⌈c⌉−1`);
  - an equality whose GCD does not divide its constant is immediately infeasible;
  - trivially true relations are dropped, and trivially false ones are reported as
    conflicts.

  > **Note:** the paper says "leading coefficient 1". The code's invariant is a
  > positive leading coefficient with coprime integer coefficients. Its "GCD test" is
  > this GCD tightening.
- **Slack caching.** Each distinct normalized multi-variable form gets one slack row,
  reused by every relation with the same linear part (the `slacks` map). A
  single-variable relation bounds the variable directly. The tableau only grows.
- **Simplex** (`lia/lra_solver.rs`): a general bounded simplex, `Ax = s` with
  `l ≤ s ≤ u`. The pivot rule starts **Greedy** and switches to **Bland's rule** once
  the number of steps exceeds the number of basic variables, as in SPASS-SATT. The
  switch guarantees termination.
  - Strict bounds use `QDelta` values `a + bδ`; a concrete δ is chosen when a model is
    extracted.
  - Conflicts are Farkas-style row explanations (`compute_conflict`, computed by the
    verified `Basis::conflict` in `src/verified/basis.rs`, which proves that the cited
    bounds are infeasible together with the slack definitions). The incremental
    path cites both bound literals of each variable in the conflict row, which is a
    valid superset of the minimal explanation.
  - A bound that crosses the opposite bound becomes an immediate two-literal conflict.

  > **Note:** the paper says "dual simplex". The code calls it general simplex.
- **Tableau.** There are dense and sparse versions (`tableau_dense.rs`,
  `tableau_sparse.rs`, `sparse.rs`). Sparse is the default, and it is required for
  incremental use because the dense tableau cannot grow. Row and column traversals
  iterate only over non-zero entries.
- **Backtracking.** Each decision level records a bounds token. Backtracking restores
  the previously asserted bounds (none means ±∞) and keeps the rows, the basis, and the
  current assignment. No pivots or row deletions are needed, and the assignment stays
  feasible.
- **Integer reasoning** (`LIRASolver::solve`):
  1. the **unit cube test**;
  2. the rational relaxation;
  3. a rounding heuristic;
  4. **branch-and-bound**. It is iterative, with an explicit stack, and branches on the
     first fractional integer variable in variable order. The branch bounds and the
     children's conflicts are kept by the verified basis (`Basis::branch_*` in
     `src/verified/basis.rs`), which puts each branch bound in place and back and
     combines the conflicts (a child's conflict that does not cite its branch bound
     prunes the node; otherwise the floor conflict without `U(x)` and the ceil
     conflict without `L(x)` are resolved). It proves that the root's conflict has no
     integer solution within the bounds the search started from
     (`src/verified/branch.rs`).

  B&B returns `Unknown` when it hits the deadline, `max_lra_solve_calls`, or
  `max_branch_depth`. There are no cuts and no Hermite normal form. B&B is incomplete
  on unbounded problems.
- **`div` / `mod`** by a non-zero constant `n` introduce a quotient variable `q` with a
  permanent row `0 ≤ a − n·q ≤ |n| − 1`. Any other divisor becomes an opaque variable.
  The solver then reports `is_exact() = false`, and a `sat` answer is downgraded to
  `unknown`.
- **Reals.** The solver has Real variables (`lia/variables.rs`; slack variables are
  real), and it can be used standalone through `frontend.rs`, which the benchmarks and
  tests use. However, the SMT integration only creates integer problem variables, and
  `ArithExpr` holds integer coefficients. Real-sorted input terms are rejected
  (§13).
- **Non-linear terms** that slip past `theory_check` (for example, a ground product
  produced by an instantiation) panic inside the callback. This is a known TODO in
  `lp.rs`.

## 9. Datatypes (`src/datatypes/`)

- `DatatypeInfo` (`process.rs`) is built from the `yaspar-ir` context. It records
  constructors and selectors and detects recursive datatypes.
- **Eager axioms** (`axioms.rs::find_datatype_axioms`), emitted when a datatype term
  is registered:
  - for a constructor application `C(t1…tn)`: `is-C(C(…))` and `sel_i(C(t1…tn)) = t_i`;
  - for terms of *non-recursive* datatypes: "some tester holds".

  Constructor applications in patterns also get constraints
  (`get_pattern_dt_constraints`).
- **Lazy axioms**, enabled by `--lazy-dt` (default on), built by verified code
  (`src/verified/dt_lazy.rs`):
  - when a tester `is-C(t)` becomes true: `t = C(sel_1(t), …, sel_n(t))`;
  - for distinct testers on the same term: mutual exclusion;
  - at final check, for still-uninitialized terms of recursive datatypes: deferred
    "exactly one tester" splits.

  Constructor state per term (`SolverState.term_constructors`) is stamped with
  `(level, hash)` and lazily invalidated on backtrack.
- **Acyclicity** (`occurs_check.rs`): a DFS over e-class representatives in the
  constructor → recursive-child graph, run at final check. A cycle becomes a conflict
  explained by the e-graph equalities along it, guarded by the parent tester literals.
- **Decision heuristic**: `cb_decide` prefers base-case tester literals for recursive
  datatypes, to avoid unbounded unfolding.

## 10. Proof production (`src/proof/`)

**Key idea.** Every module talks to the SAT solver only through clauses, so the proof
is just a record of those clauses:

- the input CNF, as *assumptions*;
- theory lemmas, each with a theory label;
- quantifier instantiation and skolemization steps;
- the SAT solver's own learned clauses and deletions.

eDRAT (Hitarth et al., FMCAD'24) is a DRAT extension that uses SMT-LIB syntax for the
declarations. Propositional steps can be checked by a DRAT-style checker. Each theory
lemma is checked separately: the paper uses the Valido toolchain, extended for the
quantifier steps and for external-solver lemma checking. Valido is not in this
repository. Proof logging does not change the search, and its overhead is negligible.

**`SMTProofTracer`** (`proof/proof_tracer.rs`) holds:

- the list of `ProofStep { clause, typ }`;
- a map from DIMACS literal to term (with polarity);
- the sorts and symbol table, copied from the `yaspar-ir` `Context` before solving;
- LRAT-style bookkeeping (clause ids, antecedents, final ids).

The SAT solver's events are the `on_*` methods in `proof/proof_callbacks.rs`:

- `on_original_clause` records an input clause or an external clause;
- `on_derived_clause` becomes a learned-clause step, with its id and antecedents;
- `on_delete_clause` becomes a deletion;
- `on_conclude_unsat` records the ids of the final conflict.

**On Sunstone** (`sunstone_tracer.rs`, the only tracer adapter in the default build),
`SunstoneTracer` implements `sunstone::Tracer`, which has CaDiCaL's method set and
signatures, and forwards each event to those methods. It is connected right after
`Solver::new`, before any clause, since Sunstone accepts a tracer only while its proof is
empty. It is connected in every run, not only with `--proof`, because the provenance
protocol below relies on the echoes. With the `cadical` feature, `SMTProofTracer` also
implements CaDiCaL's `ProofTracer`, which forwards to the same methods, and is connected with
`connect_proof_tracer1(…, antecedents = true)` (`cdcl.rs`). `sunstone::Tracer` is
a Verus trait, and the impl verifies without any trusted item; proof output is still outside the
verified claim. Sunstone's derived clauses carry LRUP hints instead of LRAT hints, which
makes no difference to trimming, since it uses only the set of antecedent ids.

**Provenance protocol.** Each producer records its step first (`add_theory_clause`,
`add_original_clause`, or a quantifier step). It then calls
`register_clause_for_cadical_callback`. When the SAT solver later echoes the clause through
`add_original_clause`, the tracer consumes the registration instead of logging the
clause a second time. Any clause that arrives unregistered is recorded as a `t bg`
lemma. For propagator lemmas, this is all wrapped in
`CustomExternalPropagator::queue_proved_clause` (and `queue_unverified_clause`, outside the
verified configuration).

**Theory labels** (`edrat_defs.rs`, the `Theory` enum):

| Tag | Variant | Used for |
|---|---|---|
| `uf` | `QfUf` | E-graph (congruence-closure) conflicts. |
| `lia` | `QfLia` | All arithmetic lemmas: simplex conflicts, partial-trail conflicts, and Nelson–Oppen trichotomy clauses. |
| `dt` | `Datatypes` | Front-end side constraints, occurs-check conflicts, and deferred tester splits. |
| `b` | `Boolean` | Tseitin clauses of instances and skolemizations. |
| `bg` | `Background` | Nelson–Oppen probe conflicts, instance side constraints, and the fallback for unregistered clauses. |
| `lra`, `lira` | `QfLra`, `QfLira` | Defined, but currently never emitted. |

**Format** (`write_edrat`). The proof begins with a header of SMT-LIB declarations:
`declare-sort`/`define-sort`, `declare-datatypes`, `declare-fun`, and `define-fun` in
dependency order. Then comes a stream of steps. Each literal's definition is emitted
lazily, just before its first use:

```
(edrat-literal 1 p)                   ; literal ↔ term
a 1 0                                 ; assumption (input clause)
t lia -3 -5 0                         ; theory lemma, labelled
(declare-skolem 1 0 skolem-var-… Int) ; Skolem constant for parent literal 1
s -1 2 0                              ; skolemization step
q -1 2 0                              ; instantiation step
-1 3 0                                ; SAT-derived clause (no prefix)
d 4 -2 0                              ; deletion
0                                     ; empty clause
```

An instance or Skolem step relates the quantifier literal to the *reduced* body (after
let-elimination and NNF). When the reduction changes the term, the step is split
(`push_skolem_or_instantiation_derivation`):

1. `q`/`s` to the raw substituted body;
2. a `t b` step from the raw body to the reduced body;
3. a derived clause that combines them.

The first two are recorded as premises of the third.

**`--proof` vs `--partial-proof`** (mutually exclusive):

- **`--proof`** enables `track_core()` and writes only on `unsat`. The output is
  **trimmed to the refutation core**:
  1. a DFS from the SAT solver's final clause ids over the antecedents collects the core;
  2. core steps are kept, along with their recorded premises and any skolemization
     whose Skolem constants appear in kept literals;
  3. deletions are dropped;
  4. declarations are restricted to symbols the kept literals use, plus their
     transitive dependencies.

  If anything needed for trimming is missing, the untrimmed proof is written.
- **`--partial-proof`** writes every step for any result. A `;` header marks the proof
  as COMPLETE (unsat) or PARTIAL (a prefix with no empty clause).

**Limitations.**

- MiniSat has no proof tracer, so the proof flags require Sunstone or CaDiCaL.
- Sunstone's trimmed proofs are larger than CaDiCaL's, by a median factor of about 8 in
  clause lines on the Verus benchmarks. Its refutation of the empty clause cites the reason of
  every root-level assignment, used or not, so trimming keeps all of them, together with the
  theory lemmas, instances and literal definitions behind them. The proofs are still well
  formed. A fix is expected upstream in Sunstone.
- Theory lemmas carry only a label, not a justification. The external checker must
  re-derive them.
- Front-end transformations (let-elimination, `define-fun` inlining, NNF, Tseitin of
  the input) are not justified. Their output appears as assumptions. This is the
  reason the solver avoids heavier preprocessing.
- Some CaDiCaL tracer callbacks (assumptions, constraints, `weaken_minus`,
  `finalize_clause`) panic if invoked. Sundance does not use those features. On Sunstone,
  those methods require `false`, so Sunstone never calls them, and `add_equisat_clause`
  panics, since eDRAT has no step for it.
- `tests/edrat_proof_test.rs` checks well-formedness: literals and Skolems are
  declared before use, and there are no repeated literals. It does not run an external
  checker.

## 11. Cross-cutting conventions

- **Determinism.** Run-to-run reproducibility matters for a solver. `utils.rs`
  provides `DeterministicHashMap`/`Set` (BTree, sorted iteration) and
  `FastDeterministicHashMap`/`Set` (FxHash, fixed seed, insertion-order iteration).
  Avoid `std` `HashMap` with `RandomState` on any path that affects search.
  Arithmetic variables are ordered deterministically, and Bland's rule is
  deterministic.
- **Literals** are `i32`: positive means true, negative means false, and 0 means "no
  decision" or end of clause. Term ids come in three spaces: `yaspar-ir` uid (`u64`),
  e-graph id (`u32`, via the id map of `SolverState`'s verified term table,
  `src/verified/term_table.rs`), and SAT variable (`i32`, via `CNFCache`).
- **Fail loudly, not unsoundly.** Unsupported theories, `Real`-sorted terms, redeclared
  `Int` names, incremental scripts, recursive definitions, and untriggered `forall` without
  `--infer-triggers` are
  rejected with an error or panic instead of being silently weakened. Panics inside CaDiCaL callbacks become `abort()`
  across the FFI boundary, which is why `theory_check.rs` runs before the search. On Sunstone,
  a pure-Rust solver, they unwind and the process exits with status 101.
- **Logging.** `debug_println!(level, indent, …)` is gated by `--debug <0-30>`.
  Levels ≥ 10 dump terms and e-graph state.
- **Diagnostics.** `--stats` prints counters (decisions, conflicts, instantiations,
  rounds, arithmetic checks, merges, and so on). `--trail-out` streams every refuted
  Boolean model, plus a variable → atom map, for offline analysis.

## 12. Configuration reference (selected flags, `src/config.rs`)

| Flag | Default | Effect |
|---|---|---|
| `--arithmetic` | `z3incremental` if built with Z3, else `internalincremental` | Arithmetic backend (§8). |
| `--sat-backend` | `sunstone` | `cadical` needs `--features cadical`; both are in the verified configuration (§5.1). `minisat` needs `--features minisat`, is outside the verified configuration, and does not support proofs. |
| `--elevate` | 3 | CaDiCaL `elevate` option; exists only with `--features cadical`, and the other backends ignore it. |
| `--batch-cap` | 85 | Instances materialized per final check (0 = unbounded). |
| `--eager-qi` | 0 | Per-level eager instantiation budget (<0 = one full round). |
| `--infer-triggers` | off | Infer patterns for untriggered `forall`. |
| `--eager-skolem` | off | Skolemize regardless of polarity. |
| `--lazy-dt` | on | Lazy datatype axioms. |
| `--max-arith-conflicts-per-round` | ∞ | Cap on Nelson–Oppen and arithmetic conflicts per final check. |
| `--proof` / `--partial-proof` | — | eDRAT output (mutually exclusive, §10). |
| `--trail-out` | — | Log refuted models. |
| `--timeout` | 0 (none) | Wall-clock deadline. |
| `--ddsmt` | off | Debugging aid for delta-debugging; not for real queries. |
| `--verified-fragment` | off | Run only what the soundness proof covers (§14). Every other option in this table must keep its default value, except the free ones: `--proof`, `--partial-proof`, `--trail-out`, `--timeout`, and also `--debug` and `--stats`. Inputs with parametric datatypes or sorts are rejected. |

## 13. Known gaps and future directions

From the code and from paper §6.3 and §10:

- **Theory coverage.** No bit-vectors, strings, arrays, sets, or non-linear
  arithmetic. *Real*-sorted terms are rejected up front (`theory_check.rs`; a panic in
  `register_arithmetic_and_quantifier` remains as a backstop), even though the internal
  solver has LRA/LIRA machinery and the paper describes mixed integer/real support.
- **Other unsupported input.** Incremental scripts (`push`/`pop`, `check-sat-assuming`, …)
  are rejected, and so are recursive definitions (`define-fun-rec`, `define-funs-rec`),
  which the solver does not unfold. A `distinct` over non-Boolean arguments that is assigned false (for example
  asserted under a `not`) panics during the search (`process_assignment`).
- **No relevancy propagation, no eager instantiation by default, no term garbage
  collection on backtrack.** Terms created during search are permanent. All three are
  listed as future work.
- **E-matching** is the simple Simplify algorithm. Code trees or relational e-matching
  would help very large F⋆ queries.
- **Branch-and-bound is incomplete** on unbounded integer problems. Bromberger's
  bounding transformation is proposed. There are no Gomory cuts and no Hermite normal
  form.
- **Instability research.** The paper pitches Sundance's small, low-heuristic core as
  a platform for studying and controlling SMT instability, and for co-designing
  verifiers with their solver.

## 14. Verification

Sundance's `unsat` answer is verified in place with Verus: the proofs are ghost code in the
solver's own source, erased at compile time, so the verified solver is the one that runs
(no run-time checker; the few checks the verification added cost nothing measurable on the
Verus benchmarks). `SOUNDNESS_CLAIM.md` explains the statement, and
`VERIFICATION_PLAN.md` records the design, the trusted assumptions and the history.

- **What is proved.** If the solver answers `unsat`, the assertions (after let-elimination and
  `define-fun` inlining) have no model. The answer comes only from the verified Sunstone driver
  `solve_sunstone` or, with the `cadical` feature, the verified exit `Glue::unsat_cadical`,
  whose postconditions are that theorem. Every clause the SAT solver receives passes a verified method of `Glue`, which proves it valid, entailed by the input,
  or a sound Skolemization step, and maintains the invariant of the theorem
  (`verification/spec/src/soundness.rs`). The clause producers that prove their clauses are
  the input's Tseitin clauses and side constraints, the e-graph and Nelson–Oppen probe
  conflicts, the arithmetic conflicts of the default backend, the trichotomy clauses, the
  datatype axioms, lemmas and occurs-check conflicts, and the quantifier instances and
  Skolemizations. Heuristics (decisions, e-matching, trigger inference, batching) are
  unverified: they only choose which proved clauses to add.
- **The verified configuration.** The build without default features, run with
  `--verified-fragment` and no other option except `--debug`, `--stats`, `--proof`,
  `--partial-proof`, `--trail-out` and `--timeout`. The flag enforces this (§4, step 0) and
  rejects inputs outside the verified fragment (§4, step 1). In particular, the SAT backend
  must be Sunstone, whose `unsat` comes from the verified driver `solve_sunstone` (S19), or
  CaDiCaL (`--features cadical`), whose `unsat` goes through `Glue::unsat_cadical`. MiniSat's
  goes through neither.
- **What is trusted.** yaspar-ir (parsing, typechecking, let-elimination, inlining, and the
  facts about its terms the proof uses), the SAT solver (by default Sunstone's own Verus proof
  and trusted items, T-SS1; CaDiCaL's `unsat` verdict, T-C1, in the `cadical` configuration),
  dashu's arithmetic, the collections' specs, the hooks into `SolverState` and the simplex search, Verus and its
  standard library specs, the unverified input and configuration checks, and the conditions
  at the unverified call sites of verified code. Each trusted fact has an ID (`TRUSTED (T-…)`
  in the code, the register in `VERIFICATION_PLAN.md`).
- **Not proved.** `sat` answers, termination, and the absence of panics. The eDRAT proof
  output (§10) is independent of the verification and not verified.
- **Checking.** `cargo verus verify --no-default-features -- --triggers-mode silent` checks the
  spec crate, the solver crate and, as dependencies, `sunstone` and `ipasir-spec`; the CI job
  `verify` runs it again with `--features cadical` for the CaDiCaL trust layer.
  `verification/verify.sh` checks the spec alone.
