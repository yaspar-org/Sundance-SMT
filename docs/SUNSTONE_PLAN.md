# Sunstone Integration Plan

Status as of 2026-12-17: **part A is done** (A0–A9; see the results at the end of A0, A3, A4,
A5, A6, A7, A8 and A9). **B0 stopped on 2026-12-17**: every fact is established except the
identity of the input signature `sig0` (see the result at the end of B0). The next steps
suggested on 2026-12-18 are B0a–B0d, right after B0. **B0a was done on 2026-12-18 and is a
no-go** for the ownership split as scoped (see its result). The user then chose to anchor the
signature with a spec constant instead (decision 13). **B0e was done on 2026-12-18 and is a
go**: the anchor and the real-type shell establish P1–P3 and every `push_*` precondition with
no trust beyond the approved T-Y4 text (see its result). **B1 and B2 were done on 2026-12-18**
(see the result at the end of B1); a Verus bug added the call-site obligation S19, which needs
the user's review. B3's lemmas (`lemma_bridge`) and B4's theorem are in the driver already.
**The user approved S19 on 2026-12-19, and B4 was finished the same day**: `--verified-fragment`
accepts Sunstone (see B4's result). **B5 was done on 2026-12-19**: Sunstone is the default, and
CaDiCaL is behind the `cadical` feature (see B5's result). **B6 was done on 2026-12-19**: the user approved
the register text (see B6's result). **B7 was done on 2026-12-19**: everything verifies with
0 errors in both feature sets, and Sunstone verifies at the pin (see B7's result). **B8 was
done on 2026-12-19**: the matrix passes, the benchmarks have no failures, and part B costs
nothing measurable at run time (see B8's result). **Part B is done**: B9's criteria are met.
The user approved the T-C2 text on 2026-12-16. Revised on 2026-12-16: hooking up Sunstone's proof tracer moves from B1 into part A
(A4), so that Sundance keeps producing proofs on the Sunstone backend. Revised on 2026-12-15: part A is
now the smallest change that runs Sunstone, as an opt-in backend whose `unsat` is outside the
verified claim. Making Sunstone the default moves to part B (§2, decisions 9 and 10).

This plan adds the verified SAT solver Sunstone to Sundance (part A). Part B then uses the
proofs and specs Sunstone ships to remove the SAT solver from the trusted computing base of
Sundance's `unsat` claim, and makes Sunstone the default. It is a companion to
`VERIFICATION_PLAN.md` (the soundness proof and its TCB) and `ARCHITECTURE.md`.

The task IDs below (A0, B3, …) belong to this plan only. As for `VERIFICATION_PLAN.md`, code,
comments and specs must not mention them. Register IDs (`T-…`, `S…`) are fine.

## 1. Goal

- **Part A: Sunstone as an opt-in backend.**
  - Sunstone (`/home/bfj/ws/ArgAtsScienceSunstone`, commit `4131da4`) becomes available behind
    Sundance's CDCL(T) loop as `--sat-backend sunstone`.
  - It is reached through one generic adapter. The adapter turns Sundance's pull-style
    propagator (CaDiCaL's IPASIR-UP trait) into Sunstone's response-style one.
  - Sunstone's proof tracer is connected to Sundance's `SMTProofTracer` through a tracer
    adapter (A4), so `--proof` and `--partial-proof` work on Sunstone as they do on CaDiCaL.
  - CaDiCaL stays the default and a normal dependency.
  - Sunstone's `unsat` is outside the verified claim, like MiniSat's, so `--verified-fragment`
    rejects `--sat-backend sunstone`.
  - **Done when:**
    - every unit, regression and rejection test passes;
    - the regression suite also passes on Sunstone;
    - the eDRAT proof checks also pass on Sunstone;
    - the `verus_benchmarks` results of both backends agree with the pre-change baseline under
      the criterion of §3.
- **Part B: Sunstone in the verified claim, then the default.**
  - Sundance's verified code calls Sunstone's verified API.
  - Its propagator implements Sunstone's `ExternalPropagator` spec with verified bodies.
  - A verified bridge turns Sunstone's guarantee into Sundance's `prop_unsat`.
  - `--verified-fragment` then accepts Sunstone. For that configuration, nothing about the SAT
    solver is trusted except that Sunstone itself verifies, together with its own small trusted
    base (T-SS1, B6).
  - Sunstone then becomes the default. CaDiCaL moves behind a new, non-default Cargo feature
    `cadical`, and its claim still rests on T-C1.

Out of scope: `sat` soundness, panic freedom, verifying the eDRAT output, verifying MiniSat,
and any change to Sunstone made by this plan. An upstream change, such as B0b's frame, is
proposed to the user, who takes it to Sunstone (decision 3).

## 2. Decisions and constraints

The user decided on 2026-12-14:

1. **Tests are not modified.**
   - The one exception: tests that need CaDiCaL get `#[cfg(feature = "cadical")]` (an
     attribute only, bodies unchanged), so they run only when the feature is on. B5 fixes the
     list.
   - Tests that this plan adds may change in later steps of the plan (B4).
2. **CaDiCaL stays as an option** behind the `cadical` feature, which is off by default. This
   happens in B5, when Sunstone becomes the default (decision 10).
3. **Sunstone is read-only.** It is used as-is at a pinned commit. If something would need a
   Sunstone change (a bug, a missing hook, performance), it is reported to the user with a
   minimal reproducer and not patched.
4. **Path dependency for now:** `../ArgAtsScienceSunstone` and
   `../ArgAtsScienceSunstone/ipasir-spec`, until Sunstone is published. GitHub CI cannot resolve
   this dependency until then (§8).
5. **Benchmark criterion: only `sat` ↔ `unsat` flips and new errors are failures.** A query
   whose result changes to or from `unknown`, or to or from a timeout, is reported, but it is
   not a failure (§3).
6. **A temporary trust layer in part A (T-C2) is approved** in principle.
   - Since decision 9, it covers only the adapter's trait methods, and it is outside the claim
     (A5).
   - The exact register text is shown to the user together with the change.
7. **The type-invariant prototype (B0) comes right after part A**, before any other part B
   work. **There is no fallback to a human-reviewed argument.** If the prototype cannot carry
   the invariant with Verus checking it, the work stops and the findings go to the user (B0).
8. **GitHub CI stays as it is.** It cannot build while Sunstone is a path dependency, and that
   is accepted. No workaround is needed.

The user decided on 2026-12-15:

9. **The smallest part A.**
   - Part A adds a `Backend::Sunstone` variant and one generic adapter (A2, A3), and leaves the
     rest of Sundance as it is.
   - Sunstone's `unsat` is outside the verified claim until part B, as MiniSat's is today.
   - Part A therefore has no Sunstone spec handle and no verified `unsat` exit for Sunstone.
10. **Sunstone is opt-in during part A.**
    - CaDiCaL stays the default and a normal dependency until Sunstone's `unsat` is in the
      claim (B4). Then B5 makes Sunstone the default and moves CaDiCaL behind `cadical`.
    - **Why:** three existing tests require the default configuration to be the verified one:
      `defaults_are_verified` and `unconstrained_options_are_observational` (`src/config.rs`),
      and `verified_configuration_is_enforced` (`tests/verified_configuration_test.rs`). So the
      default can change only once Sunstone is in the claim.

These constraints from `VERIFICATION_PLAN.md` §1 still apply:

- Verify the real code in place.
- Zero run-time overhead: any exec restructuring that verification forces is benchmarked.
- No plan numbering in code.
- Every trusted assumption gets a register ID, and register changes need user review.
- Build, test and lint with `--no-default-features` (`CLAUDE.md`).

The user decided on 2026-12-16:

11. **Proofs on Sunstone in part A.** Sunstone's proof tracer is hooked up in part A (A4),
    not in B1, so that the Sunstone backend produces eDRAT proofs from the start. Proof output
    stays outside the verified claim.

The user decided on 2026-12-17:

12. **No Sundance workaround for Sunstone's larger proofs** (A7). Sunstone cites every
    root-level reason in the empty clause's hint, so its trimmed proofs keep unused clauses.
    An upstream Sunstone change is expected to fix this. Proof size and proof-generation time
    are not a concern for now; overall solving time is.

The user decided on 2026-12-18:

13. **Anchor the input signature with a spec constant** (option 2 of B0a's result).
    - The B0 blockers are P2's `sig0` and the signature preconditions of `push_*`. Both are
      settled by an uninterpreted `input_sig()` and a type invariant tying each signature that
      `push_*` reads to it, plus an exec list of Skolem constants.
    - The ownership split (item 3), the upstream frame (B0b) and the `Sig` encoder (B0d) are
      not pursued.
    - It needs one register change: T-Y4's single-`Context` assumption, extended to signatures
      (`ctx_sig(ctx) == input_sig()` at `CNFCache::new_for` and `Glue::new`). It is approved in
      principle. The exact text is shown to the user before code relies on it (B0e).
    - The producers stay at unverified call sites, so S3 at the producers and S5–S18 stay as
      they are on CaDiCaL.

## 3. Acceptance: tests and benchmarks

### Test matrix

A0 records the baseline; A6 and B8 re-run the matrix.

| # | Command | Covers |
|---|---|---|
| 1 | `cargo test --no-default-features -- --skip regression_test` | unit tests, default build (CaDiCaL in part A, Sunstone from B5 on) |
| 2 | `cargo test --release --no-default-features -- --nocapture` | `regression_test`, `rejection_test`, `edrat_proof_test`, `verified_configuration_test`, `test_datatypes`, `lira_incremental_test` |
| 3 | Part A only: `cargo test --release --no-default-features --test regression_test -- --nocapture` with `SUNDANCE_SAT_BACKEND=sunstone` | the regression suite on Sunstone, while it is not the default |
| 4 | From B5 on: 1 and 2 with `--features cadical` and `SUNDANCE_SAT_BACKEND=cadical` | the CaDiCaL path, including the gated tests |
| 5 | `cargo check --no-default-features --features minisat`, and 2 with `--features minisat` and `SUNDANCE_SAT_BACKEND=minisat` | MiniSat, as CI runs it (if it builds today; A0 records this) |
| 6 | `cargo clippy --no-default-features --tests -- -D warnings`, also with `--features cadical` from B5 on | lints |
| 7 | `cargo verus verify --no-default-features -- --triggers-mode silent`, also with `--features cadical` from B5 on | verification |
| 8 | `.github/copyright-check.sh` | banner on every new `.rs` file |

If a local Z3 is available, also run `cargo check --no-default-features --features local-z3`,
which is what CI builds. The regression suite's expected results must match exactly, including
the `sat` answers.

### Benchmarks

- **Suite:** `verus_benchmarks/`, 3,763 `.smt2` files under `anvil`, `atmosphere`,
  `splinterdb`, `verismo` and `verussystems`.
- **Command:** identical for every run, on the same idle machine (32 cores) with the same `-j`.
  The only exception: a run on a non-default backend adds `--sat-backend <backend>` to the
  solver command.
  ```bash
  python3 scripts/run_verus.py --solver-command "<binary> --arithmetic internalincremental" \
      --timeout 10 -j 16 -o <run>.out verus_benchmarks 2>&1 | tee <run>.log
  ```
  The per-file categories are in `<run>.out`. The per-file times are in the `<run>.log` lines
  `… -> CATEGORY [t s]`. A run takes up to about 40 minutes.
- **Runs:**
  - `baseline-cadical` (A0): built from the unmodified tree.
  - `partA-sunstone` (A7): the part A binary with `--sat-backend sunstone`.
  - `partA-cadical` (A7): the same binary with its default backend, CaDiCaL. This run
    separates the effect of the part A changes from the effect of changing solvers.
  - `partB-sunstone` (B8): the part B binary with its default backend, Sunstone.
  - `partB-cadical` (B8): built with `--features cadical`, run with `--sat-backend cadical`.
    B1 restructures callback code that CaDiCaL also runs.
  - Optional: a second `baseline-cadical` run, to see how many timeout flips two identical
    binaries produce (the noise floor).
- **Classification.** The comparison script is written in A0. It starts from the categories of
  `run_verus.py`: `unsat`, `unknown`, `timeout`, `error` and `other`. `run_verus.py` has no
  `sat` category: a `sat` answer lands in `other`, together with any output it does not
  recognize. So the script re-runs every file that is `other` in either run, with that run's
  binary and options, and records the actual answer.
  - **Failure (answer flip):** `sat` in one run and `unsat` in the other.
  - **Failure (new error):** an `error` (including a panic) in the new run that the baseline
    did not have, or an `other` output that is neither `sat` nor a baseline `other`.
  - **Reported, not a failure:** any change to or from `unknown`, and any change to or from
    `timeout`.
  - Each failure is investigated (A7, B8).
  - **Also reported:**
    - the counts per category;
    - every change to or from `unknown` or `timeout`, with both times;
    - the total and median time ratio over the queries that both runs answer;
    - a time CDF: `uv run --with matplotlib scripts/plot_cdf.py <logs> -o <png>`.

## 4. Background: the boundary today and in Sunstone

### Today: CaDiCaL

- **Backends.**
  - There is no shared solver trait. `cdcl.rs` has a `Backend` enum (CaDiCaL, plus MiniSat
    under `feature = "minisat"`), and every call site matches on it.
  - MiniSat comes from `sat-interface`. Its `ExternalPropagator` trait is a copy of CaDiCaL's
    pull-style trait, and Sundance's MiniSat impl forwards to its CaDiCaL impl
    (`cadical_propagator.rs`).
  - MiniSat's `unsat` does not go through `Glue::unsat`, and `--verified-fragment` rejects it.
- **Setup.** `cdcl.rs` builds `CaDiCal` with `cadical_spec::new` and sets `elevate`. It then
  connects three things by raw pointer:
  - the proof tracer, inside an `Rc<RefCell<SMTProofTracer>>`;
  - the terminator;
  - the propagator (`CustomExternalPropagator`, `cadical_propagator.rs`).

  The input CNF and the side constraints go in through `Glue::add_buffered` →
  `cadical_spec::add_clause`.
- **Pull-style IPASIR-UP.**
  - Theory clauses are queued in the `ClauseQueue` of `Glue`.
  - CaDiCaL pulls them one literal at a time: `cb_has_external_clause`, then
    `cb_add_external_clause_lit` → the verified `ClauseQueue::next_lit`.
  - New observed variables are registered mid-callback through a raw pointer to the solver
    (`ObservedSink`).
- **Trust.**
  - T-C1 (`src/verified/cadical_spec.rs`):
    `unsat_certificate(s, q) ⇒ prop_unsat(added(s) + q.delivered())`.
  - S4 covers the call-site discipline.
  - `Glue::unsat` turns T-C1 into the top-level theorem.

### Sunstone (commit `4131da4`)

- **Solver API.** `sunstone::Solver<'a, P: ExternalPropagator>` (`src/incremental.rs`):
  - `new(&[Vec<i32>])` and `add_clause(&[i32])`;
  - `connect_proof_tracer(&'a mut dyn Tracer)`, allowed only while the proof is empty;
  - `connect_terminator(&'a mut dyn Terminator)`;
  - `connect_external_propagator(p)`, which **moves `p` into the solver** and backjumps to the
    root; `disconnect_external_propagator() -> Option<P>` gives it back;
    `connected_propagator[_mut]` borrows it;
  - `add_observed_var(var)`;
  - `solve() -> SolveResult`;
  - `stats()`.
- **Why `Solver` and not the trait.** `SunstoneIpasirUp` (the `IpasirUpSolver` implementation)
  fixes the tracer lifetime to `'static` and has no tracer or terminator methods, so Sundance
  programs against `Solver` directly.
- **Response-style propagator** (`ipasir_spec::external_propagator::ExternalPropagator`):
  - Every callback returns a `CallbackResponse { new_external_clauses: Vec<ExternalClause { lits,
    forgettable }>, new_observed_vars }`.
  - `cb_check_found_model` returns `CheckFoundModelOutcome::{Accept, Reject(resp)}`. A reject
    must carry a non-empty response; otherwise Sunstone panics.
  - `cb_decide` returns `DecideResponse { lit, r }`. The literal must belong to an observed,
    unassigned variable; Sunstone checks this at run time and panics otherwise
    (`panic_bad_decision`).
  - `cb_propagate` has a default body (no propagation), which is what Sundance wants.
  - The trait's spec state is `notifications_received`, `observed_variables`,
    `external_clauses_added` and `accepted_model`. These are spec functions the implementer
    defines, and each method's `ensures` relates them to the method's arguments and response.
  - **There is no propagator invariant**, and a trait impl cannot add `requires` (B0).
- **What Sunstone proves.** These come from the `Solver::solve` ensures and `solver_invariant` /
  `state_invariant`:
  - `final.clauses() == old.clauses() + returned_since(old.propagator(), final.propagator())`:
    the clauses added directly, followed by the clauses the propagator returned.
  - State `Unsat` ⇒ every assignment that satisfies `clauses()` falsifies a failed assumption.
    Failed assumptions are drawn from the assumptions, and Sundance has none, so `clauses()` is
    unsatisfiable.
  - `new(&[])` has `clauses() == []`, `add_clause` pushes one clause, and connecting, observing,
    the tracer and the terminator leave `clauses()` unchanged.
- **Tracer** (`src/tracer.rs`): CaDiCaL's method set with the same signatures, but it is a
  Verus trait: a spec fn `received`, `requires` on each method, and `requires false` on the
  unused ones (`weaken_minus`, `strengthen`, …). The terminator is a plain Rust trait.
- **Heuristics:**
  - initial phase `true` (the same as CaDiCaL and as Sundance's MiniSat setting);
  - Luby restarts;
  - LBD-based clause deletion;
  - chronological backtracking;
  - a minimal backjump on external clauses (`prepare_external_clause`, the effect `elevate`
    gives CaDiCaL);
  - new variables in external clauses are handled.
- Both crates pin vstd `=0.0.0-2026-11-01-0251` and edition 2024.

### Mapping

The last column says where each row is done.

| CaDiCaL (today) | Sunstone | Step |
|---|---|---|
| `cadical_spec::new()`, `set("elevate", 3)` | `Solver::new(&[])`. There is no `elevate`: Sunstone already backjumps minimally on external clauses | A2 |
| `connect_proof_tracer1(&mut t, true)` | `connect_proof_tracer(&mut tracer)` (`SunstoneTracer`), right after `new`, before any clause | A4 |
| `connect_terminator(&mut t)` | `connect_terminator(&mut t)` (`sunstone::Terminator`) | A2 |
| `clause6` (`cadical_spec::add_clause`) | `add_clause` | A2 (unverified), B1 (verified) |
| `connect_external_propagator(&mut p)` | `connect_external_propagator(p)` (by value), then `disconnect_external_propagator()` after `solve` | A2 |
| `add_observed_var` through `ObservedSink` during callbacks | `CallbackResponse::new_observed_vars`, and `Solver::add_observed_var` before `solve` | A3 |
| `cb_has_external_clause` + `cb_add_external_clause_lit` | `CallbackResponse::new_external_clauses` (whole clauses, `forgettable: false`) | A3 |
| `cb_check_found_model -> bool` | `-> CheckFoundModelOutcome` (`Reject` must be non-empty) | A3 |
| `cb_decide -> i32` | `-> DecideResponse` (an observed, unassigned literal, or `None`) | A3 |
| `cb_propagate`, `cb_add_reason_clause_lit` (both return 0) | the trait's default `cb_propagate` | A3 |
| `cadical_sys::Status` | `SolveResult` (`IpasirState`) | A2 |
| T-C1 | `Solver::solve`'s ensures and `solver_invariant` | B1–B4 |

## 5. Part A: Sunstone as an opt-in backend (S)

### A0. Baseline, before any change to Sundance

- **Record versions:**
  - the Sundance commit: `e5dc48b` on `bfj/verus-spec`, plus untracked files;
  - the Sunstone commit: `4131da4`;
  - `verus --version`: the local install is `0.2026.11.04.f049e6d`, and CI pins
    `0.2026.11.02.8bf68ee`;
  - `rustc --version`.
- **Save the baseline binary.** Build `cargo build --release --no-default-features` and copy
  `target/release/sundance-smt` to `bench-results/baseline-cadical/` (untracked; list the
  directory in `.git/info/exclude`), so later builds cannot overwrite it.
- **Run the matrix (§3)** on the unmodified tree:
  - items 1, 2, 5 (if MiniSat builds), 6 and 7;
  - record the pass and fail counts, and the Verus counts (expected: spec 359 and solver 852
    verified, 0 errors);
  - pre-existing failures are recorded, not fixed.
- **Run the `baseline-cadical` benchmark.**
- **Write the comparison script** `scripts/compare_verus_results.py` (new).
  - It reads two `.out`/`.log` pairs.
  - It re-runs the `other` files with the binary and options of the run they came from.
  - It prints the failures and the reported differences as defined in §3, and exits non-zero
    on any failure.
  - Sanity-check it by comparing the baseline with itself.
- **Check Sunstone on its own** at the pin, with the Verus version Sundance's CI uses:
  - run `cargo test` and `cargo verus verify` in its checkout, and record the time;
  - Sunstone is read-only, so leave its files untouched. If a build would write into its tree,
    point it elsewhere with `CARGO_TARGET_DIR`.
- **Branch:** work on a new branch, e.g. `bfj/sunstone`.

**Result (2026-12-15).** Details and logs are in `bench-results/NOTES.md` (untracked).
- Branch `bfj/sunstone` from `e5dc48b`; `rustc 1.99.1`; Verus `0.2026.11.04.f049e6d`.
- Matrix: items 1, 2, 5, 6, 7 and 8 pass, with no pre-existing failures. Item 1: 299 tests.
  Item 2: 491 regression files. Item 5 (MiniSat builds): 492 regression files. Item 7: spec
  359, solver 852, 0 errors.
- `baseline-cadical`: UNSAT 3118, UNKNOWN 24, TIMEOUT 620, ERROR 1 (a parse error in
  `verismo/tspec_e__array.smt2`), OTHER 0, in 453 s. `scripts/compare_verus_results.py`
  compares the baseline with itself without failures.
- Sunstone `4131da4`: `cargo test` passes (65 tests); `cargo verus verify` with the local Verus
  passes (ipasir-spec 6, sunstone 824, 0 errors, 36 s cold). The CI pin's prebuilt
  `0.2026.11.02.8bf68ee` needs glibc 2.39, which this host lacks, so the user accepted the local
  Verus instead (2026-12-16).

### A1. Dependency

- **`Cargo.toml`:**
  - add `sunstone = { path = "../ArgAtsScienceSunstone" }` and
    `ipasir-spec = { path = "../ArgAtsScienceSunstone/ipasir-spec" }`, with a comment that
    names the pinned commit;
  - `cadical-sys` stays as it is; B5 makes it optional.
- **Check:**
  - `cargo build --no-default-features` works;
  - clap unifies across both crates (Sunstone asks for 4.6.7, Sundance for 4.5.40);
  - `cargo verus verify --no-default-features` builds Sunstone as a Verus crate (it has
    `[package.metadata.verus] verify = true`). Find out whether cargo-verus re-verifies it on
    every Sundance run, and how long that takes.

### A2. Backend selection and the Sunstone driver

- **`config.rs`:**
  - add `SatBackend::Sunstone` (`--sat-backend sunstone`); the default stays `Cadical`;
  - `search_options` keeps counting `sat_backend` as verified for `Cadical` only, so
    `--verified-fragment` rejects Sunstone, as it rejects MiniSat;
  - update the doc comment that explains why MiniSat is excluded, so that it names Sunstone
    too;
  - `--elevate` stays CaDiCaL-only, and Sunstone ignores it, as MiniSat does.
- **`cdcl.rs`:**
  - **`Backend::Sunstone`** holds no solver. The Sunstone solver owns its propagator, so
    `run_sunstone` (below) builds it after the propagator.
  - **Observed variables:** the Sunstone backend's sink is `ObservedSink::Pending` (A3).
  - **Proofs:** `--proof` and `--partial-proof` are rejected with Sunstone, with the same check
    and message as for MiniSat, until A4 connects the proof tracer.
  - **The CaDiCaL and MiniSat code** stays as it is.
- **`run_sunstone`** (new, unverified) takes the built `CustomExternalPropagator`. It returns
  the status, and the propagator for the shared post-processing:
  1. `Solver::new(&[])`. From A4 on, `connect_proof_tracer` follows right away.
  2. `connect_terminator`, with `--timeout`. The terminator must outlive the solver.
  3. Every input clause, then every side constraint. Each one is recorded with the proof
     tracer as today, then added with `Solver::add_clause(glue.buffered(side, j))`, as the
     MiniSat arm does. It does not use `Glue::add_buffered`, which is the CaDiCaL-specific
     verified path.
  4. `sync_new_vars`, then take the pending observed variables out of the sink.
  5. `connect_external_propagator(SunstoneAdapter::new(propagator))`.
  6. `Solver::add_observed_var` for each variable from step 4.
  7. `solve()`. `SolveResult` maps to `cadical_sys::Status`. `Unsat` maps to `UNSATISFIABLE`
     directly, as for MiniSat.
  8. `disconnect_external_propagator()`, then `into_inner()`, to get the propagator back. The
     shared post-processing follows: the `arith_incomplete` / `is_exact` downgrade, the trail
     log and the stats.

  The clauses go in before the propagator is connected, while today's CaDiCaL code connects
  first. The reason: once the propagator is connected, the solver owns it, and with it the
  glue.
- **Terminator:** `DeadlineTerminator` also implements `sunstone::Terminator`, a plain Rust
  trait. The branch-and-bound deadline is unchanged.
- **`--stats`:** optionally, append Sunstone's `Stats` (conflicts, propagations, learned
  clauses, chronological backtracks).

### A3. The adapter

The adapter goes in a new file, `src/sunstone_adapter.rs`. It is outside `src/verified/`,
because it is not part of the claim.

- **`SunstoneAdapter<P>`** implements Sunstone's `ExternalPropagator`. It wraps any
  `P: cadical_sys::ExternalPropagator + PendingObservedVars`.
  - `PendingObservedVars` is a new one-method Sundance trait:
    `take_observed_vars(&mut self) -> Vec<i32>`.
  - The adapter also keeps the set of variables it has reported as observed, as an exec
    `Vec<bool>`.
- **Building a response** (`respond`), after each callback:
  - **Clauses.**
    - Call `cb_has_external_clause` until it returns `false`. For each clause, call
      `cb_add_external_clause_lit` until it returns `0`.
    - Each clause becomes an `ExternalClause { lits, forgettable }`, with the flag `P` set.
    - This is how CaDiCaL pulls clauses, so three things stay as they are today: the order
      (the last queued clause first), the counts of binary and longer clauses, and the
      registration of each literal with the proof tracer.
  - **Observed variables.** The variables from `take_observed_vars` that are not yet observed
    become `new_observed_vars`, and are marked observed. Repeats are a no-op in both solvers,
    but they would bloat the responses.
- **The trait methods:**
  - **`add_observed_var`** (called by `Solver::add_observed_var` before `solve`): marks the
    variable observed.
  - **`notify_assignment`, `notify_new_decision_level`, `notify_backtrack`:** forward to `P`,
    then `respond()`.
  - **`cb_check_found_model`:** forward. `true` gives `Accept`; `false` gives
    `Reject(respond())`.
    - An empty reject panics with a clear message. Sunstone would panic on it anyway, with a
      less clear one.
    - Audit every `return false` path of `CustomExternalPropagator::cb_check_found_model`, to
      confirm it queues a clause: the queued-clause check, `materialize_pending(1) > 0`, the
      arithmetic conflicts, the Nelson–Oppen conflicts, the occurs check, the deferred splits,
      and the final materialization.
    - Turn its `debug_assert!(materialized > 0)` into a real check.
    - Also check that a `true` never leaves clauses queued, since `Accept` would drop them.
  - **`cb_decide`:** forward. `0` gives `None`. Any other literal is returned only if its
    variable is observed; otherwise the result is `None`.
    - `CustomExternalPropagator::cb_decide` already returns only unassigned literals,
      according to its `assignments` array.
    - Sunstone panics on an unobserved or assigned decision.
  - **`cb_propagate`:** the trait's default.
- **`into_inner()`** gives `P` back after `disconnect_external_propagator`.
- **`CustomExternalPropagator`** changes in two places only, and its callback code stays as it
  is:
  - the new sink `ObservedSink::Pending(Vec<i32>)`, which `add_observed_variable` pushes to;
  - the `PendingObservedVars` impl, which drains it.

**Result (2026-12-16).**
- A1: the build works with `cadical-sys` and Sunstone side by side, and clap unifies.
  `cargo verus verify` does not re-verify Sunstone on each Sundance run (it is cached); a
  Sundance run takes about 20 s.
- A2/A3 as planned, plus `assert!` for the former `debug_assert!(materialized > 0)`. `--stats`
  does not yet include Sunstone's `Stats` (optional, skipped).
- Audit of `cb_check_found_model`: every `return false` path queues at least one clause.
- The adapter's impl is inside `verus!`: closed spec fns over ghost fields, `external_body`
  methods tagged `TRUSTED (T-C2)`, and two empty `external_trait_specification`s, which Verus
  needs to accept the impl's bounds (`cadical_sys::ExternalPropagator`,
  `PendingObservedVars`). The T-C2 register entry is still to be written (A5).
- Checks: item 1 (299 tests), item 6 and item 8 pass; `cargo check --features minisat`
  passes; `cargo verus verify`: solver 852 verified, 0 errors. Item 3, the regression suite
  on Sunstone: 485 files, 0 incorrect, and the same answers as CaDiCaL on every file. The
  only difference is `eq_diamond/eq_diamond19.smt2`, which Sunstone solves in 9.7 s and
  CaDiCaL in about 14 s (over the suite's 10 s limit, as for the baseline binary).

### A4. The proof tracer

Sunstone reports its proof to a connected `sunstone::Tracer`. This step connects one that
forwards to Sundance's `SMTProofTracer`, so that the clause registration, core tracking,
trimming and eDRAT output work on Sunstone as they do on CaDiCaL.

- **`SunstoneTracer`** (new, in `src/sunstone_adapter.rs` or a sibling file, inside `verus!`):
  - It holds the `Rc<RefCell<SMTProofTracer>>` and a ghost `received: Ghost<Seq<ProofStep>>`.
  - The `Rc<RefCell<…>>` goes in a small newtype outside `verus!`, made opaque to Verus with
    `external_type_specification` and `external_body`, as `cadical_spec.rs` does for `CaDiCal`.
  - **Constructor:** `new(handle)` ensures `received().len() == 0`, as `connect_proof_tracer`
    requires (B1 relies on this).
  - **Each `Tracer` method** calls an `external_body` forwarder, then pushes its step on
    `received`, so the trait's ensures verify. The forwarders claim nothing (no `ensures`), so
    they need no register entry, and T-C2 does not grow.
  - **The forwarders** call the existing `cadical_sys::ProofTracer` impl of `SMTProofTracer`
    (`proof_callbacks.rs`), by its trait path, because `SMTProofTracer` also has an inherent
    `add_original_clause` with another signature. CaDiCaL is a normal dependency in part A;
    B5 moves those bodies into inherent methods.
  - **The `requires false` methods** (`weaken_minus`, `strengthen`, `finalize_clause`,
    `add_assumption`, `add_constraint`, `reset_assumptions`) get empty bodies. They verify
    vacuously, and Sunstone never calls them.
  - `add_assumption_clause` forwards like `add_derived_clause`, although Sundance makes no
    assumptions, so Sunstone does not call it.
- **Wiring in `run_sunstone`:**
  - Build the `SunstoneTracer` before the solver, so it outlives it.
  - `connect_proof_tracer(&mut tracer)` right after `Solver::new(&[])`, before any clause
    (Sunstone panics if something is already recorded). Then the terminator.
  - Connect it in every run, as CaDiCaL's tracer is today, not only with `--proof`: the
    registration protocol consumes a registration when the clause is echoed, and
    `config.rs` counts `--proof` as observational because the tracer is always connected.
  - `track_core()` is called with `--proof` as today; it is backend-independent.
  - Drop the A2 rejection of `--proof` and `--partial-proof` with Sunstone. The MiniSat
    rejection stays. Update the message so it names the backends that support proofs.
- **No double borrow.** Sunstone calls the tracer only from inside `add_clause` and `solve`,
  and in `solve` only between propagator callbacks. So:
  - `run_sunstone` releases its `borrow_mut()` of the proof tracer before each
    `Solver::add_clause` (the A2 code already does);
  - the propagator's own `borrow_mut()`s end before each callback returns.
- **Check Sunstone's tracer behaviour** against what Sundance expects:
  - input clauses and the clauses of each response are echoed through
    `add_original_clause`, with the literals as given and `restored = false` (Sundance's
    registration protocol consumes them; an unregistered clause becomes `t bg`). Sunstone's
    `record_input` passes the literals as given, which suggests this holds; confirm it for
    external clauses, including ones that arrive unit or falsified;
  - clause ids are consecutive over original and derived clauses, as `record_clause` expects;
  - derived clauses carry LRUP antecedents. Trimming uses only the set of antecedent ids, so
    LRUP hints instead of CaDiCaL's LRAT hints should not matter; confirm it;
  - `conclude_unsat(CONFLICT, [id of the empty clause])`, including for a conflict at the
    root (an input clause that is empty or falsified at level 0);
  - deletions come from `reduce_db`, with the clause's literals;
  - `strengthen` and the assumption callbacks are never called.
- **Proof cost.** The tracer adds a forwarded call per clause event, as on CaDiCaL. A7
  measures it.

**Result (2026-12-16).**
- `SunstoneTracer` and the opaque `ProofHandle` are in a sibling file,
  `src/sunstone_tracer.rs`. The tracer impl verifies with no trusted item. `add_equisat_clause`,
  which Sunstone never calls, panics in its forwarder, because eDRAT has no step for an
  equisatisfiable clause.
- `run_sunstone` connects the tracer in every run, right after `Solver::new(&[])`. The A2
  rejection of `--proof`/`--partial-proof` with Sunstone is gone, and the MiniSat message now
  names both backends that support proofs.
- Tracer behaviour, from Sunstone's code: input clauses and external clauses go through
  `record_input`, which echoes `lits` as given (external clauses are recorded before
  `react_to_external`, so unit and falsified ones too). Ids come from `fresh_clause_id`. A root
  conflict ends in `finish_unsat`: an LRUP step for the empty clause, then
  `conclude_unsat(CONFLICT, [id])`. Deletions come from `record_delete` (`reduce_db`), with the
  clause's literals.
- Checks:
  - `(assert false)` and `p ∧ ¬p` give the same proof on both backends;
  - `edrat_proof_test`'s checks pass on Sunstone (a temporary copy with
    `--sat-backend sunstone`; A6 adds it for good);
  - with `--partial-proof`, the answers of the two backends agree on all 485 regression
    files. The count of `t bg` lines (clauses without a registration) is of the same order on
    both backends, so the registration protocol works on Sunstone. The `t bg` lines that do
    occur come from callback code that does not register its clauses, on CaDiCaL too.
- Trimmed proofs on Sunstone keep a few more input units than on CaDiCaL: a root-level LRUP
  refutation cites the reason of every root assignment, used or not. They are still well
  formed.
- Matrix: items 1 (299 tests), 2, 3 (485 files, 0 incorrect), 6 and 8 pass;
  `cargo check --features minisat` passes; `cargo verus verify`: solver 867 verified (852
  before), 0 errors.

### A5. Verus and the register

- **Where the impl lives.** Sunstone's `ExternalPropagator` is a Verus trait. Under
  `cargo verus`, its spec fns are real trait items, so the adapter's impl lives inside
  `verus!`.
  - Its spec fns read ghost fields, and its methods are `external_body`.
  - Nothing in the adapter touches the glue's ghost state.
  - Settle the exact attributes when it first compiles under `cargo verus verify`.
- **T-C2 (temporary, outside the claim).**
  - These `external_body` methods carry the trait's postconditions. By the rule of
    `VERIFICATION_PLAN.md` §2, each one is therefore tagged `TRUSTED` with a register entry.
  - Only Sunstone's verified code relies on these postconditions, and Sunstone's `unsat` is not
    in the claim. So T-C2 is not part of the claim's TCB (§2.2 there).
  - B2 deletes it.
- **`VERIFICATION_PLAN.md`:**
  - add the T-C2 entry;
  - list Sunstone next to MiniSat among the excluded backends (§2.1).

  `SOUNDNESS_CLAIM.md` needs no change: it already says that another SAT backend is an error
  under `--verified-fragment`.
- **The tracer impl (A4)** is verified, and adds nothing to the register.
- **Check:** `cargo verus verify --no-default-features -- --triggers-mode silent` passes.
  Record the counts and the time, including Sunstone's share.
- **Review:** show the user the T-C2 register text together with the diff (§2, decision 6).

**Result (2026-12-16).**
- The attributes were settled in A3. T-C2 is in the register of `VERIFICATION_PLAN.md` §2.1,
  marked temporary and outside the claim, and approved by the user on 2026-12-16. It separates the exec parts of the
  trait's postconditions (well-formed responses, filtered decisions), which hold by review and
  run-time checks, from the ghost parts, which nothing maintains. So the Sunstone backend's
  `unsat` rests on Sunstone's exec code, as MiniSat's does.
- `VERIFICATION_PLAN.md` also lists Sunstone among the excluded backends (§2.1, and the
  configuration-check row of §2), and gives the new solver count and the six T-C2 methods
  outside the claim (§2). `SOUNDNESS_CLAIM.md` is unchanged.
- `--verified-fragment --sat-backend sunstone` is rejected; `--sat-backend sunstone` alone
  answers `unsat` on `(assert false)`.
- `cargo verus verify`, cold, in a fresh target dir: vstd 2159, ipasir-spec 6, spec 359,
  sunstone 824, solver 867, 0 errors, 80 s wall in total. Cargo-verus does not print
  per-crate times. Sunstone alone took 36 s cold (A0), and a Sundance-only run takes about
  20 s (A3). A warm run with Sunstone cached takes under 1 s.

### A6. Tests

Part A only adds tests. It changes no existing test and gates none.

- **Adapter unit tests**, with a toy pull-style propagator:
  - clauses come out whole, in CaDiCaL's order, with `P`'s forgettable flag;
  - observed variables are deduplicated;
  - `cb_decide` drops an unobserved literal;
  - an empty reject panics.
- **Configuration:** `--verified-fragment --sat-backend sunstone` is rejected, and
  `--sat-backend sunstone` alone is accepted. B4 turns the rejection into an acceptance.
- **Proofs on Sunstone (A4):**
  - Sunstone-tracer versions of the four trimming tests of `proof_tracer.rs`, driving
    `SunstoneTracer` through the same steps;
  - a new test that runs the checks of `tests/edrat_proof_test.rs` with
    `--sat-backend sunstone`. The existing test is not changed; it runs on Sunstone once
    Sunstone is the default (B5);
  - `--partial-proof` with Sunstone on a `sat` and a timeout input: the header and a prefix
    with no empty clause;
  - inspect a few trimmed proofs by hand, against CaDiCaL's for the same input.
- **Protocol inputs**, run with `--sat-backend sunstone`:
  - a theory conflict in `notify_assignment`;
  - a rejected model;
  - a quantifier batch;
  - a datatype decision through `cb_decide`.
- **Run the matrix (§3),** including item 3, the regression suite on Sunstone.

**Result (2026-12-17).**
- Adapter: six unit tests in `src/sunstone_adapter.rs` with a toy pull-style propagator (pull
  order and flags, delivery after every callback, deduplicated observed variables, the
  decision filter, accept/reject, the empty-reject panic).
- Tracer: the four trimming tests, driven through `SunstoneTracer`, in
  `src/sunstone_tracer.rs`. They have their own helpers, so B5's gating leaves them untouched.
- Configuration: `rejects_sunstone_backend` in `src/config.rs`, and a binary-level test.
- `tests/sunstone_backend_test.rs` (new, 8 tests): the configuration check; the
  `edrat_proof_test` checks on Sunstone (a copy of `check_well_formed`, since the existing
  test is not changed); `--partial-proof` on a `sat` input and on a timeout (`eq_diamond19`,
  `--timeout 1`); and the four protocol inputs. Each protocol test also checks the answer on
  CaDiCaL, and checks that the path ran: the debug line of a partial arithmetic conflict and
  no checked model; a `t` line in `--trail-out` for the rejected model; `--stats`
  instantiations for the batch; and a new level-7 debug line of the adapter,
  `SUNSTONE: propagator decision`, for the datatype decision. (`--stats` goes to stderr, and
  its `num_checks` is always 1, so it cannot show model checks.)
- Trimmed proofs by hand (both `edrat_trimming` files): Sunstone's are 1–4 lines longer. They
  keep the extra root input units noted in A4, and the unit for `true` twice, and go straight
  from the inputs to the empty clause where CaDiCaL first derives units. Both are well formed.
- Matrix: item 1 (lib 290 tests, 279 before; all test binaries pass), 2 (485 files, 0
  incorrect), 3 (485 files, 0 incorrect), 5 (builds; 485 files, 0 incorrect), 6, 7 (solver 867
  verified, 0 errors) and 8 pass.

### A7. Benchmarks after part A

- **Runs.** Build with `--no-default-features` and copy the binary to `bench-results/partA/`.
  - `partA-sunstone`: run with `--sat-backend sunstone`, and compare with `baseline-cadical`.
  - `partA-cadical`: run with the default backend, and compare with `baseline-cadical`. Expect
    no answer flips; any flip here is a bug in the part A changes.
- **Investigate every failure.**
  - Reproduce it on a single file, with `--debug`, `--trail-out` and `--stats`, and compare
    with the CaDiCaL run.
  - Check the A3 points: empty rejects, the decision filter, when variables become observed,
    and the order of clause delivery.
  - Fix it in Sundance. If the root cause is in Sunstone, write a minimal reproducer and report
    it to the user (§2, decision 3).
- **Report of the differences:** every change to or from `unknown` or `timeout` with both
  times, the category totals, the median time ratio and a CDF plot.
- **Proof spot check:** on a sample of the `unsat` benchmark files (for example 50, spread over
  the five directories), run both backends with `--proof` and check that each run still
  answers `unsat` and writes a well-formed trimmed proof (the checks of
  `edrat_proof_test.rs`). Report the proof sizes and the time overhead of `--proof`.
- **Optional tuning, Sundance side only, and only if it helps:** the adapter's clause order
  (LIFO or FIFO) and response batching. Any tuning must leave the answers unchanged.

**Result (2026-12-17).** Details are in `bench-results/NOTES.md` (untracked).
- **No failures** in either run: no answer flips, no new errors, and the comparison script
  exits 0 for both.

  | Run | UNSAT | UNKNOWN | TIMEOUT | ERROR | Differences |
  |---|---|---|---|---|---|
  | `baseline-cadical` | 3118 | 24 | 620 | 1 | – |
  | `partA-cadical` | 3118 | 24 | 620 | 1 | 0 |
  | `partA-sunstone` | 3146 | 26 | 590 | 1 | 54 |
- **`partA-cadical`** has the same category as the baseline on every file. Over the common
  `unsat` files, the total time ratio is 0.98 and the median per-file ratio is 1.00. So the
  part A changes cost nothing on CaDiCaL. This also gives the noise floor: no timeout flips at
  all.
- **`partA-sunstone`:** TIMEOUT→UNSAT 36, UNSAT→TIMEOUT 8, TIMEOUT→UNKNOWN 6, UNKNOWN→TIMEOUT 4
  (the splinterdb files appear twice, once under `anvil/`). Over the 3110 common `unsat` files,
  the total time ratio is 0.92 and the median per-file ratio is 1.00. The one fast
  UNKNOWN→TIMEOUT (`betree__FilteredBetreeRefinement_v.6`, 0.15 s on CaDiCaL) takes a
  different search path on Sunstone: 80 instantiation rounds against 8. With `--timeout 10`
  it answers `unknown`, so this is not a protocol error. The CDF is `bench-results/partA-cdf.png`.
- **Proof spot check:** 50 files, 10 per directory, that are `unsat` in all three runs.
  - On both backends, all 50 answer `unsat` with and without `--proof`, and all 50 trimmed
    proofs are well formed and contain the empty clause.
  - The `--proof` time overhead over the 50 files is ×1.02 on CaDiCaL (median per file ×1.05)
    and ×1.11 on Sunstone (median ×1.18).
  - Sunstone's trimmed proofs are much larger: median 305 KiB against 45 KiB, with a maximum
    of 95 MiB against 2.1 MiB. The median ratio of clause lines is ×8.5 (range ×1.7–×252).
  - **The cause is in Sunstone.** `finish_unsat` cites the reason of every root-level
    assignment in the empty clause's LRUP hint, used or not. Trimming keeps every antecedent,
    so it keeps all of them, together with the theory lemmas, instances and literal
    definitions behind them. This is the effect noted in A4, at scale. A minimal reproducer
    is `a ∧ b ∧ ¬b`: Sunstone's trimmed proof keeps the unused unit `a`. It was reported to
    the user (§2, decision 3), who chose to leave it to an upstream Sunstone change
    (§2, decision 12).
- **Tuning:** none. Sunstone is already faster overall, and no answer differs.

### A8. Docs and CI

- **Docs:**
  - `ARCHITECTURE.md`: the §3 layout (the adapter file), §5.1–5.2 (Sunstone as an opt-in
    backend, the adapter) and §10 (the Sunstone tracer adapter);
  - `CLAUDE.md`: the Sunstone backend, and the requirement of a sibling Sunstone checkout;
  - `README.md`: build instructions (the sibling checkout);
  - `VERIFICATION_PLAN.md`: done in A5;
  - `main.rs`: the comment about panics inside CaDiCaL callbacks. With Sunstone they unwind
    (§8).
- **CI** (`.github/workflows/build.yaml`): add `sunstone` to the `sat_backend` matrix of the
  test job.
  - From A1 on, Sunstone is a non-optional path dependency, so every job stays red until GitHub
    can reach it. The user accepted this (§2, decision 8).
  - Push only when the user asks.

**Result (2026-12-17).**
- `ARCHITECTURE.md`:
  - the §2 diagram names Sunstone;
  - §3 lists the adapter and the tracer files, and the `sunstone` and `ipasir-spec` crates;
  - §5.1 describes the Sunstone backend and `run_sunstone`, and §5.2 the adapter;
  - §10 describes `SunstoneTracer` and gives the proof-size limitation of A7;
  - §11 and §12 cover panics on Sunstone and the `--sat-backend` and `--elevate` rows;
  - §14 says that the verified configuration needs CaDiCaL, and that T-C2 is outside the claim.
- `CLAUDE.md`: the Sunstone backend and its two files, the required sibling checkout, the
  regression suite on Sunstone, and Sunstone's verification as a cached dependency.
- `README.md`: the sibling checkout, and a table of the SAT backends.
- `main.rs`: the comment on panics. A panic during the search (a negated `distinct` over
  `Int`s) exits with status 134 (abort) on CaDiCaL and with 101 on Sunstone.
- CI: `sat_backend: [ cadical, sunstone ]` in the test job. Not pushed.

### A9. Exit criteria for part A

- [x] The matrix passes (items 1–3 and 5–8), and every new file has the banner.
- [x] `--proof` and `--partial-proof` work on Sunstone; the proof tests pass on Sunstone, and
      the proof spot check is reported.
- [x] No failures against the baseline in either `partA-sunstone` or `partA-cadical`; the
      timing report is written.
- [x] The docs are updated, and the user has seen the register text for T-C2.
- [x] Next step: B0, right away (done 2026-12-17; it stopped, see its result).
- [ ] Commits only when the user asks.

**Result (2026-12-17).** Logs: `bench-results/matrix/a9-*.log` (untracked).
- Item 1: 318 tests passed, 0 failed (299 at the baseline).
- Item 2: all test binaries pass; regression suite 485 files, 0 incorrect (477 correct,
  6 over the suite's time limit, as at the baseline); 14 of 14 rejections.
- Item 3, on Sunstone: 485 files, 0 incorrect (478 correct, 5 over the limit).
- Item 5: `cargo check --features minisat` passes; item 2 on MiniSat: all pass, 485 files,
  0 incorrect.
- Item 6: clippy `-D warnings` is clean, also with `--features minisat`.
- Item 7, cold for Sundance's crates: spec 359 and solver 867 verified, 0 errors.
- Item 8: the copyright check passes.
- Two of CI's lints are not in the matrix, so they were run as well:
  - `cargo fmt --check` found formatting differences in the A6 tests (`src/sunstone_adapter.rs`,
    `tests/sunstone_backend_test.rs`). `cargo fmt` fixed them, and items 1 and 6 and
    `sunstone_backend_test` passed again afterwards.
  - The rustdoc lint (`cargo doc --workspace … -D warnings`) fails on three unresolved links in
    `verification/spec/src/occurs.rs`. That crate is unchanged since the baseline, so the
    failure predates this work. At the user's request, the three links (to spec and proof
    functions, which a doc build erases) became plain code spans; the lint now passes.
- Nothing is committed.

## 6. Part B: Sunstone in the verified claim, then the default (M–L)

### The proof to build

```
shell type invariant (B0), read from the propagator Sunstone hands back
  ⇒ Glue::inv() of its glue
  ⇒ db_sound(sig0, F, sig, lits, base + queued)   (existing)
queue.wf() ⇒ db_implies(queued, delivered)        (existing)
solver.clauses() == base + delivered              (new: Sunstone's ensures, plus the shell's
                                                   external_clauses_added and its invariant)
solver.state() is Unsat, no assumptions
  ⇒ ∀a. ¬formula_satisfied(a, solver.clauses())   (Sunstone's state_invariant)
  ⇒ prop_unsat(base + delivered)                  (new bridge lemma)
  ⇒ prop_unsat(base + queued)                     (lemma_unsat_transfer)
  ⇒ ¬satisfiable(sig0, F)                         (theorem_top_level_unsat)
```

### B0. Prototype: carry the propagator's invariant through Sunstone (first, right after part A)

This is the main risk of part B, so nothing else in part B starts until it is settled. There is
no fallback to a human-reviewed argument (§2, decision 7).

**What has to be carried.** The propagator here is the verified shell `SunstonePropagator`;
in B2 it replaces part A's adapter. During `solve()`, Sunstone owns the propagator and calls it
only through the trait. The trait has no invariant, and an impl method cannot add a
`requires`. The driver still needs the following facts, and Verus must check each one:

- **P1, the glue invariant at the end:** `Glue::inv()`, and with it `queue.wf()`, of the glue
  inside the propagator that `disconnect_external_propagator` returns.
- **P2, the frame:**
  - that glue has the same `sig0`, `inputs` and `base` as the glue the driver connected;
  - its `delivered()` is exactly the clauses returned to Sunstone, so the propagator's
    `external_clauses_added()` matches it.
- **P3, decisions:** `cb_decide`'s ensures. The state used to filter a decision agrees with
  `notifications_received()`.

**What may be used and what may not:**
- **Allowed:**
  - Verus type invariants;
  - verified code;
  - Sunstone's verified specs;
  - run-time checks that make the driver answer `unknown`, never `unsat`, when they fail.
- **Not allowed:**
  - a new shim obligation;
  - a new trusted `ensures`, on `cb_decide` or on anything else;
  - an `assume`;
  - widening an existing register item.

**The design to prototype:**

1. **A type invariant on the propagator shell.** `SunstonePropagator` gets
   `#[verifier::type_invariant]`, which states P1–P3 against ghost fields recorded by the
   constructor:
   - snapshots of `sig0`, `inputs` and `base`;
   - the clauses returned so far;
   - the notification history.

   Sunstone hands the shell back by value. In the driver, `use_type_invariant` on the returned
   value gives P1 and P2, and at the start of every method it gives the premise of P3.
2. **Avoiding the unwinding restriction.**
   - **The restriction:** Verus rejects passing a `&mut` borrow of a field of a type-invariant
     value to a call that may unwind, such as `Vec::push`. Almost nothing in vstd is marked
     `no_unwind`, and `Vec::push` is not. This is why `Glue` has no type invariant today; see
     its module comment.
   - **The workaround:** never borrow a field.
     - Each trait method first swaps the whole shell out for a placeholder
       (`core::mem::swap(self, &mut placeholder)`).
     - It then works on the owned parts.
     - Finally it writes back a newly built shell, whose invariant Verus checks.
   - **Precedent:** Sunstone's `Proof::take` (`src/proof_log.rs`) uses the same pattern on its
     own type-invariant type.
   - **The placeholder** is a "taken" state that the invariant allows. For example, the live
     state is an `Option<Box<…>>`, and the placeholder holds `None`. If a method ever unwinds,
     the shell is left as the placeholder. The driver's final check then finds no live state and
     answers `unknown`. Nothing catches panics (T-P1), so in practice the process exits.
   - **Cost:** a few pointer-sized moves per callback. B8 measures it.
3. **The callback code must not touch what P2 is about.**
   - **The problem:** inside each method, unverified callback code (the theory solvers,
     quantifier instantiation, datatypes) runs between the verified steps. Verus learns nothing
     about what unverified code did through a `&mut`. So if that code holds `&mut Glue`, P2
     cannot be re-established.
   - **Today:** the callback code holds `&mut Glue` and pushes clauses itself, and S2 and S4
     cover this by review.
   - **The split to test instead:**
     - the callback code gets the glue by shared reference only (`&Glue`; both Rust and Verus
       know it stays unchanged);
     - it returns what it wants pushed: the clause buffers, instances, Skolem batches and
       conflicts it builds today;
     - the verified shell makes the `push_*` calls, in the same order, and takes clauses with
       `take_clause`, so P2 is proved;
     - the notification mirror for P3 lives in the verified part of the shell, and the callback
       code gets it by shared reference.
4. **The preconditions of `push_*`.** At a verified call site they must be proved instead of
   reviewed:
   - **`wf()` of `Instance`, `SkolemBatch` and `EufConflict`.** These values are never mutated
     after construction (S2), so type invariants on them should not hit the unwinding
     restriction. The prototype checks this.
   - **The `ClauseBuf` conditions of `push_buffered` and `push_proved`.** Handled the same way,
     if a type invariant fits.
   - **`tracks(cache)`: the `CNFCache` has only grown since the glue's last snapshot.**
     - The callback code mutates the cache through `SolverState` (Tseitin variables for new
       instances).
     - Growth is a two-state fact, which a type invariant cannot express.
     - Today S3 covers it by review, and T-S2 covers it for the named hooks that verified code
       calls.

   `tracks(cache)` is the fact most likely to be impossible to machine-check without verifying
   how the theory code uses the cache. The prototype finds out. Some fact may only be
   establishable by an existing reviewed argument (S2, S3 or S4) restated as a trusted
   `ensures`. In that case it is reported to the user with the prototype for a decision. It is
   not adopted.

**Deliverable.** A prototype of a few hundred lines, verified with Sundance's Verus. It lives in
the Sundance tree, either in `src/verified/` or in a scratch workspace crate that is deleted
afterward. It contains:
- a call into the real `sunstone::Solver` with a toy shell. If that is impractical, a generic
  `solve`-like function that owns a `P: ExternalPropagator` and calls it the way Sunstone does;
- the shell, with its type invariant and the swap-out pattern in every trait method;
- a stub of the callback code that gets the shared state by `&` and returns push requests;
- the driver, using `use_type_invariant` on the value `disconnect_external_propagator`
  returns to prove a fact shaped like P1 and P2;
- type invariants on a never-mutated stand-in for `Instance` and on a mutated stand-in for
  `ClauseBuf`;
- a written result: for each of P1–P3 and each `push_*` precondition, how it is established,
  or why it cannot be. Record it here and in `VERIFICATION_PLAN.md`.

**Exit.** Either every fact is established in an allowed way and B1 starts, or the work stops
and the user gets the result and the prototype.

**Result (2026-12-17): stop. Every fact except one is established in an allowed way. The one
that is not is the identity of the input signature `sig0`.**

The prototype was the scratch workspace crate `verification/sunstone-proto` (`proto.rs`, about
2,100 lines, verified; `theory.rs`, unverified). Its verification result was 68 verified,
0 errors. It had no `assume`, no `admit`, and no trusted `ensures`. Its only `external_body`
items were the five theory hooks. They have no `requires` and no `ensures`, so they claim
nothing. It was never committed. On 2026-12-18 it was moved out of the tree, and the root
`Cargo.toml` was reverted.

The prototype has these parts:
- the real `sunstone::Solver`;
- Sundance's real `ClauseQueue`;
- a toy glue (`ToyGlue`). Its terms are `u64` uids, its literal map is `var → uid`, and its
  signature is a `Vec<u64>` of symbols;
- a toy validity notion. Like `valid_clause`, it is monotone in the signature and the literal
  map, and local to a clause's variables.

Eleven scenario tests run the driver on the real Sunstone, and all of them pass:
- `unsat` from a lemma, from a buffer, from a Skolem batch, and after a rejected model;
- `sat` after a rejected model;
- `unknown` after a mismatched request, and after a silent refusal;
- improper decisions filtered out;
- variables observed from a callback.

For each fact:

- **P1, `inv()` at the end: established.**
  - The shell is `Shell { live: Option<Box<Live>>, ghost frame, notifications, observed,
    added, accepted }`. `Live` holds the glue, the theory state, the assignment mirror and a
    `poisoned` flag.
  - The type invariant says that if `live` is `Some`, then:
    - the glue's `inv()` holds;
    - the glue's frame equals the ghost frame;
    - `emitted() == []`;
    - the mirror's invariant holds;
    - the `returned_clauses` equation below holds.
  - Every trait method does the same steps in order:
    1. swap the shell out (`take`);
    2. `use_type_invariant`;
    3. run the verified mirror update;
    4. call the theory hook with `&glue` and `&mirror`;
    5. apply the requests in `respond`;
    6. write back a new `Shell`, whose invariant Verus checks.
  - The driver calls `use_type_invariant` on the shell that
    `disconnect_external_propagator` returns.
  - The unwinding restriction never comes up.
- **P2, `base` and `delivered`: established.** The shell's initial `external_clauses_added()`
  is `[(frame_clause(frame), false)] ++ base`. The invariant keeps
  `returned_clauses(added) == [frame_clause(frame)] ++ glue.base() ++ glue.delivered()`. Then:
  - Sunstone's `added_grew` shows the initial sequence is a prefix of the final one;
  - `returned_since` gives `solver.clauses() == base ++ delivered`;
  - the injectivity of `frame_clause` gives back the frame.

  `delivered()` is exactly what Sunstone received, because `respond` pulls each clause whole
  with `next_lit` and the queue's `emitted()` is empty between callbacks.
- **P2, `inputs`: established, provided they can be given as exec uids.** Only integer data
  survives `solve` (see the next item). `inputs == view_all(sig0, assertions)`, and
  `assertions` are exec `Term`s. So the frame can carry their uids, and the existing T-Y4
  (`axiom_uid_injective`) gives back the same terms. That last step is not exercised, because
  the toy's terms are uids. Even then, the `inputs` follow only once `sig0` does.
- **P2, `sig0`: not established. This fact is what stops the work.**
  - Sunstone relates the propagator it gives back to the one it was given only through the
    four trait spec functions.
  - `notifications_received` and `observed_variables` must be empty at connect, and
    `accepted_model` is reset.
  - `external_clauses_added` is the only one that keeps an arbitrary initial value, and it is
    `Seq<(Seq<int>, bool)>`. So whatever must survive `solve` has to be encoded injectively
    as integers.
  - Ghost tokens do not help: an `InstanceId` (`Loc`) has no integer view.
  - The prototype carries a toy `sig0: Seq<u64>` this way (`frame_clause`,
    `lemma_frame_clause_injective`). The real `Sig` has no such encoding today.
- **P3, `cb_decide`: established.**
  - The assignment mirror is `Mirror { level, values: Vec<i32>, observed: Vec<bool> }`. Its
    invariant is stated against `view_levels(notifications)`: every literal at level `k` has
    `values[var] == ±(k+1)`, and the observed flags are exactly `observed_variables()`.
  - `assign`, `new_level` and `backtrack` are verified. `backtrack` is the same full scan as
    `CustomExternalPropagator::assignments` today.
  - `may_decide` proves `cb_decide`'s ensures. A proposed decision that fails the check is
    dropped.
  - A level that would overflow `i32` kills the shell, and the driver then answers `unknown`.
- **`wf()` of the requests: established.**
  - `ToyInstance` and `ToySkolem` are never mutated, and they have type invariants.
  - `ToyBuf` is mutated, and `ToyBuf::add` uses the swap-out pattern. Lending a field
    directly fails with: "this function call takes a mutable reference to a field of a
    datatype with a user-defined type invariant; thus, this function should be marked
    `no_unwind`". Marking the hook `no_unwind` would be a trusted claim.
- **`tracks(cache)`, literal part, and `lits_extend(b.lits(), cache.lits())`: established by
  run-time checks.**
  - A precondition that relates a request to the glue cannot be proved after unverified code
    held the cache: the assertion fails, as expected.
  - Instead, the glue keeps an exec mirror of its literal map (`var → uid`), and each request
    carries the uid of each of its literals, tied to its ghost map by its type invariant.
  - `push_checked` checks each literal: it either agrees with the mirror or extends it with a
    new variable. On a mismatch it drops the clause and poisons the shell, and the driver then
    answers `unknown`, never `sat`. Dropping a clause is sound for `unsat`.
  - The cost is O(|clause|) per clause. In the real code, `CNFCache` already anchors `lits()`
    to exec uids (`var_map_reverse`, `denotes_uid`, T-Y4).
- **The signature preconditions: not established in the real code. They have the same cause as
  `sig0`.** The preconditions are:
  - `b.sig() == glue.sig()` for `push_buffered` and `push_proved`;
  - `batch.sig_before() == glue.sig()` for `push_skolem_batch`;
  - `cache.sig() == glue.sig()` in `tracks`.

  The toy checks these at run time, by a prefix comparison of exec symbol lists. That works
  only because the toy's signature is exec data. In Sundance every signature is ghost:
  `sig0 = ctx_sig(ctx)` with `ctx_sig` uninterpreted, and `Sig` is a ghost field of `Glue`,
  `CNFCache`, `ClauseBuf` and `SkolemBatch`. Verified code cannot check ghost provenance of a
  value that unverified code hands it, so a request built from another cache or context
  cannot be detected.
- **Producer call-site obligations** (S3 at the producers, S6, S11, S12, `inst_pre`) are
  unchanged. They are not part of the `push_*` list.

**What would unblock it.** Both blocked facts need an anchor for the signature. The user
decides which, if any:
1. **For P2 only, an upstream Sunstone spec change.** For example, an associated ghost
   `Frame` type on `ExternalPropagator`, kept by every method, with `solve` and `disconnect`
   ensuring it is unchanged. This is clean and small in Sundance, but Sunstone is read-only
   here.
2. **For P2 only, a verified structural encoder of `Sig` into `Seq<int>`, with an
   injectivity proof.** It adds no trust:
   - vstd's `Set` and `Map` are finite, and `to_seq().to_set()` is the identity;
   - `Sym` is characters and nats.

   It covers about ten types: `IndexV`, `Sym`, `Sort`, `FunDecl`, `CtorDecl`, `DtFun`,
   `DtSig`, `Map`, `Set` and `Sig`. Estimated at several hundred lines of proof. It does
   nothing for the request preconditions.
3. **For the request preconditions, the verified shell owns the cache, and the requests are
   built inside the shell.**
   - The unverified code returns raw descriptions (instances, conflicts, Skolemization
     requests), and the verified shell builds the `Instance`, `ClauseBuf` and `SkolemBatch`
     values against its own cache and signature.
   - `tracks` and the signature equalities then become unary invariants of the live state.
   - Today the callback code needs `&mut` access to the context and the cache, for example
     to allocate terms and Tseitin variables, so this is a re-architecture of the callback
     path beyond the split in item 3 of the design above.
4. **An exec mirror of the signature, tied to `ctx_sig`.** This would need `ctx_sig` to be
   computable from the exec `Context`, or a stronger input precondition. Both widen a
   register item, which is not allowed without the user's approval.

Items 1 or 2 settle P2, and item 3 or 4 is still needed for the signature preconditions.
Without one of items 3 and 4, those preconditions stay reviewed (S3, S4), which B0 rules out.

### Next steps after B0 (suggested 2026-12-18, to pick up in a later session)

**Superseded on 2026-12-18 by decision 13** (after B0a's result): the signature is anchored
with a spec constant, and the next step is B0e. The text below up to B0a's result is kept as
the reasoning that led there.

On 2026-12-18 the user said they prefer item 1 (the upstream frame) for P2. The suggestion
below follows that preference. It was not formally decided.

- **Items 1 and 2 both add no trust.** Sunstone would verify the upstream change, and Verus
  would check the encoder. So the choice between them comes down to cost and ownership.
- **Item 1 is preferred.** It is general, and on Sundance's side it shrinks to a few lines.
  Item 2 is kept as a fallback.
- **The real risk is the signature preconditions** (items 3 and 4), not P2. To add no trust,
  that has to be item 3. Item 4 widens a register item.
- **The order matters.** If item 3 turns out to be infeasible, Sunstone's `unsat` stays
  outside the claim however P2 is solved. So item 3 is scoped first, before any work on P2.

The steps, in order:

1. **B0a. Scoping study of the ownership split (item 3).** This is a read-only survey, with no
   code change.
   - **List every place the callback path mutates the following:**
     - the yaspar `Context`, for example term allocation in instantiation, the datatype
       axioms, and the Skolem symbols;
     - the `CNFCache`, for example Tseitin variables for new instances, and the NNF cache;
     - anything else that feeds a `Sig` or a `LitMap` that a request records.

     Start from `cadical_propagator.rs`, `quantifiers/`, `datatypes/`, `egraphs/` and
     `arithmetic/nelsonoppen.rs`, and the verified producers in `src/verified/` (`instance.rs`,
     `skolem.rs`, `clause_buf.rs`, the EUF conflict, `cnf_cache.rs`).
   - **For each request kind** (an instance, an EUF conflict, a Skolem batch, an arithmetic
     conflict, a buffered clause), record three things:
     - which verified constructor builds it today;
     - what that constructor needs `&mut` access to;
     - which raw description the unverified code could return instead, so that the verified
       shell builds the request against its own cache and signature.
   - **Settle where the `Context` lives.** One option is that the shell owns the cache, and the
     context stays outside the shell. Then the shell's signature is `sig0` plus the Skolem
     constants it added itself, not `ctx_sig` of the current context. Check whether
     `skolem_clauses` and `encode_input` can be restated that way (they relate
     `ctx_sig(ctx)` to `cache.vsig()` today). The other option is that the shell also owns the
     context, and the callback code reads it through `&`.
   - **Look for read-only callback code** that needs `&` access to the shell's cache or
     context.
   - **Deliverable:** a written result in this section. It gives:
     - the list above;
     - a proposed split;
     - an estimate of the change, in files and in lines;
     - the expected cost at run time, measured under the zero-overhead rule by B8;
     - a go or no-go for the ownership split.

     The user decides.

   **Result (2026-12-18): no-go for the ownership split as scoped. The user decides how to go
   on.** It was a read-only survey, and no code changed.

   Building the requests inside the verified shell does turn the frame facts (`tracks`,
   `ss_ok`, the signature equalities, the translator's `tracks`) into unary invariants of the
   live state. But it also moves every producer call to a verified call site. Then the
   producers' own call-site obligations (S5, S6, S7, S8, S10, S13, S17 and S18) must be
   proved. B0 assumed they would stay as they are. They are facts about the e-graph and the
   term table, which unverified theory code builds and mutates through `&mut`. So item 3 works
   only together with two more changes:
   - the e-graph's registration, union and disequality paths, and the literal
     classification of `process_assignment`, are verified;
   - the shell owns the whole `SolverState`.

   **What the callback path mutates.** This is for the verified configuration
   (`--arithmetic internalincremental`, `lazy_dt`, no `--ddsmt`).
   - **The `CNFCache`.** No unverified callback code mutates it directly. Every change is in
     verified code: the producers below, `term_lits::make_eq` (from `explanation_lits` and
     `push_merges`), and the hook `ss_insert_predecessor`. The unverified mutators are reached
     only from tests or outside the verified configuration:
     - `get_or_allocate_lit_for_term` (tests only);
     - `SolverState`'s `CNFConversion` impl and the eager datatype axioms of `axioms.rs`, behind
       `ss_unverified_side` and `ss_eager_ctor_selectors` (`requires false`);
     - `lp.rs`'s `make_eq` (the other `--arithmetic` backends).
   - **The `Context`** allocates terms in these places:
     - in the producers;
     - in `Instance::new` and `Skolemization::new`, both called from the unverified e-matching
       in `instantiate_quantifiers` (`Skolemization::new` also interns the fresh names);
     - in `term_of_lit`, which allocates negations. `get_term_from_lit` calls it, also for
       debug output and `--trail-out`;
     - in `Term::get_sort(&mut context)`, the sort check in e-matching.
   - **The term table** changes only in `insert_predecessor` (`set_term`, `map_id`), which the
     producers reach through `ss_insert_predecessor` (T-S2).
   - **The e-graph**, with the verified `ProofForest` inside it, changes in these places:
     - `process_assignment` (`assert_equal`, `assert_disequal`, `assert_distinct`);
     - the Nelson–Oppen probe (speculative merges and backtracks);
     - `notify_new_decision_level` and `notify_backtrack`;
     - `drain_arithmetic_equalities`;
     - registration through `insert_predecessor`.
   - **Other unverified bookkeeping:**
     - `term_constructors`, written directly by `process_assignment` and through the T-S2
       hooks;
     - `added_instantiations` and `quantifiers[i].skolemized`;
     - `hash_at_level` and `current_hash`;
     - `nelson_oppen_ineq_literals`;
     - the statistics.

   **The request kinds.** The last column lists the producer obligations that become proof
   obligations in the shell.

   | Request | Verified producer | Needs `&mut` to | Raw description | Obligations to prove |
   |---|---|---|---|---|
   | E-graph conflict (`process_assignment`, the probe) | `euf::conflict_clause` | `Context`, cache (`make_eq`) | the `EufConflict` (verified; `wf()` can be a type invariant) | S6 `slots_link` over the whole forest; S7 `claims_ok`; `pairs_ok`/`pair_ok` (each class has one sort) |
   | Tester exclusion | `dt_lazy::tester_exclusion` | `Context`, cache, term table and e-graph (`ss_insert_predecessor`) | the uids of the two testers | S13 |
   | Constructor–selector axiom | `dt_lazy::ctor_selector_axiom` | the same, and the T-S2 bookkeeping hooks | the tester's uid | S13. S11 becomes a run-time check |
   | Arithmetic conflict (partial, final) | `ArithTranslator::check_partial`, `check_backend` | nothing (`&SolverState`). Only `push_merges`, from `drain_merges`, needs it, for `make_eq` | none: the shell owns the translator | S8b becomes an invariant and S8c a run-time check. S8d (each merge pair has one sort) is an e-graph fact |
   | Trichotomy | `trichotomy::trichotomy_clause` | `Context`, cache, term table and e-graph | the two uids | S10 (S13 for both terms; the `Int` sort is already checked) |
   | Occurs-check conflict | `dt_occurs::occurs_clause` | `Context`, cache | the cycle: parents, children, testers, and the `Link`s from `Egraph::explain_link` | S6 per link; `pairs_ok`; S13 (`eid_closed`) |
   | Deferred split | `dt_lazy::deferred_split` | `Context`, cache, term table and e-graph | the uid | S13 (`stored_closed`) |
   | Quantifier instance | `Instance::new`, `instance_clauses`, `instance_side` | `Context`, cache, term table and e-graph | the quantifier's uid, and the matched term uid of each binder | S17 (its term part is S13). S12 becomes automatic, and S11 a run-time check |
   | Skolem batch | `Skolemization::new`, `skolem_clauses` | `Context` (fresh names), cache (`extend_sig`), term table and e-graph | the quantifier's uid | S18. S5 becomes provable if the shell owns the queue of pending Skolemizations |

   **Where the `Context` lives: in the shell.**
   - Keeping it outside does not work. Every producer allocates terms through `ss_parts` and
     the hooks, and Skolem freshness (`interned(ctx)`, S5) is a fact about the `Context`'s
     string table. `ss_ok` and `skolem_grows` could be restated against `sig0` plus the
     shell's own Skolem constants, but the allocation would still have to happen in the shell.
   - The shell in fact has to own the whole `SolverState`. The producers take
     `&mut SolverState`, and `ss_insert_predecessor` writes the e-graph and the term table
     together.
   - The unverified theory code would get `&mut` only to the rest: the e-graph's search state
     and the bookkeeping. That needs a split `SolverState`, with T-S1 and T-S2 restated over
     the split, which is a register change.

   **Read-only callback code.** `&` access is enough for:
   - `sync_new_vars` and `add_lit_to_proof_tracer`;
   - the decision heuristic and the occurs-check search;
   - the probe's `value_of_root`;
   - e-matching's term reads;
   - debug output.

   Two uses need a read-only variant: `get_sort(&mut context)` in e-matching, and
   `get_term_from_lit`.

   **Why it is a no-go.** The obligations in the last column rest on three facts about the
   e-graph and the term table, which unverified code builds:
   - **F1:** every term with an e-graph id, a literal or a model variable is a closed term of
     the fragment (S10, S13, S17, S18);
   - **F2:** every e-graph slot matches its term (S6);
   - **F3:** the disequality claims are true, and every e-graph class has one sort (S7,
     `eq_ok`, S8d).

   `insert_predecessor` and `build_pattern_tree` establish F1 and F2. `process_assignment`,
   `find_if_eq_diseq` and the e-graph's assertion and union code establish F3. A verified call
   site can rely on these facts in only two ways:
   - **(a) They are invariants of a structure that only verified code mutates.**
     - This means verifying those paths of `solver_state.rs` and `egraphs/basic/egraph.rs`.
     - The shell must also own the e-graph, and the theory code reaches it only through
       verified methods.
     - F1–F3 mention the viewing signature. So while unverified code holds the e-graph by
       `&mut`, B0's signature-identity problem comes back for the e-graph.
   - **(b) They are checked at run time.** This is cheap for only some of them:
     - S11, S8c and the per-pair sort checks are O(1);
     - closedness (F1) is O(|t|) per new term, with memoization;
     - `slots_link` (F2) quantifies over the whole forest. A per-conflict check would mean
       re-proving the e-graph lemmas from a local premise.

   **Estimate of item 3 with (a).** About 5,000–8,000 lines changed or added, in about 15
   files. The size is that of phases 4 and 6 of `VERIFICATION_PLAN.md` together (L–XL):
   - the shell and the driver (B0's toy needed 2,100 lines);
   - most of `cadical_propagator.rs` (1,156 lines);
   - about 450 lines of `solver_state.rs` moved into `verus!`: `insert_predecessor`, the
     pattern and quantifier registration, `process_assignment` and `find_if_eq_diseq`;
   - most of `egraph.rs` (1,469 lines): registration, assertions, union and backtracking;
   - `quantifiers/quantifier.rs`, where e-matching returns descriptions;
   - `cdcl.rs` and `main.rs`, for the ownership;
   - T-S1 and T-S2, restated over a split `SolverState`.

   **Expected cost at run time.** The swap-out pattern and the requests cost little, since the
   requests are the buffers built today. Two risks remain open:
   - building `Instance` and `Skolemization` values in the shell, at materialization, changes
     the order in which terms and names are allocated, so the search can change;
   - verifying `egraph.rs` may force changes to its data structures (its hash maps,
     `bimap`). B8 would measure them under the zero-overhead rule.

   **A cheaper alternative, which changes the register.** Both B0 blockers come from one gap:
   every `Sig` is ghost and unanchored. The fix would be a spec constant for the input
   signature (e.g. `uninterp spec fn input_sig() -> Sig`), plus a type invariant on every
   object that carries a signature: its signature is `input_sig()` extended by the Skolem
   constants in an exec list it holds. Then:
   - **P2's `sig0`** holds of the shell that Sunstone returns, by `use_type_invariant`. No
     upstream change is needed, so neither B0b nor B0d is.
   - **The `inputs`** follow by comparing the returned glue's assertion handles with the
     driver's copy (T-Y4).
   - **The signature preconditions of `push_*`** become an exec comparison of two Skolem lists,
     O(number of Skolem constants), as in B0's toy. B0's run-time check covers the literal
     part.
   - **The producers stay at unverified call sites**, so S5–S18 stay as they are on CaDiCaL,
     as B0 assumed.

   The price is one trusted fact: the one `Context` of the run has `ctx_sig == input_sig()`.
   - It is required at `CNFCache::new_for` and `Glue::new`, which `SolverState::new` and
     `main` call.
   - T-Y4 already assumes the single `Context`. This states the same assumption for
     signatures, so it widens T-Y4 (or adds a T-Y entry). B0's rules need the user's approval
     for that.
   - The type invariant on the cache's signature part meets the unwinding restriction only in
     `extend_sig` (once per Skolemization), where the swap-out pattern works.

   Estimate: B0's design against the real types, about 2,000–3,000 lines, then B1–B4 as
   planned. A prototype like B0c would confirm it.

   **For the user to decide:**
   1. Item 3 at full scope: verify the e-graph registration and the literal classification.
      L–XL, then B0c.
   2. The signature constant above: a register change, then a prototype in place of B0b–B0d.
   3. Stop part B here: Sunstone stays an opt-in backend outside the claim.

   The recommendation is option 2. It is the smallest change that settles both P2 and the
   `push_*` preconditions, and its one trusted fact restates what T-Y4 already assumes.

   **The user chose option 2 on 2026-12-18** (§2, decision 13). B0b–B0d below are not
   pursued; B0e replaces them.
2. **B0b. Propose the upstream frame (item 1). Not pursued (decision 13).** It was a proposal
   for Sunstone's maintainers: an associated `type Frame` on `ExternalPropagator`, with a
   `spec fn frame`, kept by every trait method and by `Solver::solve`. With the signature
   constant of B0e, P2 needs no frame. The idea can still be offered upstream later, as a
   general improvement, if the user wants.
3. **B0c. A second prototype of the ownership split. Not pursued (decision 13).** B0a found
   the ownership split infeasible at a reasonable size.
4. **B0d. A structural encoder of `Sig` into `Seq<int>`. Not pursued (decision 13).** B0e's
   signature constant makes it unnecessary for P2, and it never helped with the `push_*`
   preconditions.
5. **B0e. Prototype: anchor the signature with a spec constant (option 2 of B0a).** This step
   starts in a fresh session.
   - **The register text comes first** (decision 13). Draft the T-Y4 extension (or a new T-Y
     entry), and show the user its exact text before any code relies on it. Its substance:
     - `input_sig()` is an uninterpreted spec constant;
     - `CNFCache::new_for(ctx)` and `Glue::new(ctx, …)` require `ctx_sig(ctx) ==
       input_sig()`. Their unverified callers (`SolverState::new`, `main`) pass the run's one
       `Context`, the one that typechecked the input;
     - the argument: `input_sig()` is unconstrained, so it can stand for the signature of
       that `Context`. The obligation is that no other `Context` reaches these constructors.
       That is T-Y4's existing single-`Context` assumption, stated for signatures.
   - **The anchor** (in `src/verified/`, on a new branch, e.g. `bfj/sunstone-anchor`):
     - **A spec function** `sig_ext(base, syms)`: `base` extended by Skolem constants, and the
       lemmas that `extend_sig` needs (it extends `sig_ext(input_sig(), syms)` by appending to
       `syms`).
     - **A small immutable type** with a Verus type invariant. A suggested name is `SigAnchor`.
       It holds an exec list of the Skolem constants (their names and sorts, or their constant
       terms) and a ghost `Sig`, and its invariant is `sig == sig_ext(input_sig(), syms@)`.
       It is never mutated after it is built, so the unwinding restriction does not apply. Only
       `CNFCache::extend_sig` replaces it, by building a new one.
     - **The objects whose signature `push_*` reads** keep a `SigAnchor`, and their ghost
       signature becomes the anchor's: `CNFCache` (`sig` and `vsig`), `ClauseBuf`
       (`ClauseBuf::new(cache)` copies the cache's anchor), `SkolemBatch` (`sig_before` and
       `sig2`), and `Glue` (`sig`; `sig0` becomes `input_sig()`). The other types keep their
       ghost signatures, because the producers stay at unverified call sites (S3 at the
       producers, and S5–S18, are unchanged).
     - **An exec comparison** of two anchors (lists of the same length, element by element:
       `str_eq`, T-Y4, and hash-consed sorts). It proves the ghost signatures equal.
   - **The shell**, against the real types. Restore B0's toy shell, which the user moved out of
     the tree, and replace the toy glue with the real `Glue`:
     - **`push_checked`** for a `ClauseBuf` and for a `SkolemBatch`. It compares the request's
       anchor with the glue's, and checks each literal against an exec mirror of the literal
       map (`var → uid`, tied to `CNFCache`'s `var_map_reverse` and `denotes_uid`, T-Y4), as
       in B0. A mismatch drops the request and poisons the shell, so the driver answers
       `unknown`.
     - **`ClauseBuf::proved()[j]`** must be known of a buffer that unverified code hands over.
       A suggested way: an exec flag that `extend_unproved` clears, with a type invariant (or
       the anchor's) saying that if it is set, every clause is proved.
     - **P2:** the shell's type invariant gives `glue.sig0() == input_sig()` on the shell
       Sunstone returns. The `inputs` follow by comparing the returned glue's assertion handles
       with the driver's copy (T-Y4). `base` and `delivered` go through
       `external_clauses_added`, as in B0.
     - **The real `sunstone::Solver`**, with an unverified stub hook that calls one real
       producer (an e-graph conflict or an instance) and one `skolem_clauses`, and returns the
       requests.
   - **Cost.** The CaDiCaL path uses these types too:
     - measure what the anchor adds: a list copy per `ClauseBuf::new` and a comparison per
       push. If the copies matter, share the list (e.g. `Rc`);
     - `cargo verus verify` and the unit tests must still pass on the CaDiCaL path;
     - B8 does the full benchmark.
   - **Deliverable:** a written result here, with how each of P1–P3 and each `push_*`
     precondition is established. The register text goes in `VERIFICATION_PLAN.md` once the
     user has approved it.
   - **Exit:** either everything is established, with no trust beyond the approved register
     text, and B1 starts; or the work stops and goes to the user, as in B0. Commits only when
     the user asks.

Where the B0 prototype is now: the user moved it out of the tree on 2026-12-18, and back to
`verification/sunstone-proto` the same day (untracked; `Cargo.toml`, `src/lib.rs`,
`src/proto.rs`, `src/theory.rs`). It is back in the root `Cargo.toml`'s workspace `members`,
and it verifies as in B0 (68 verified, 0 errors; 11 tests pass). B0e starts from these files.

#### B0e result (2026-12-18): go

**Everything is established, with no trust beyond the approved T-Y4 text.** The anchor is in
`src/verified/` on the branch `bfj/sunstone-anchor` (uncommitted). The shell against the real
types is in the scratch crate `verification/sunstone-proto` (`src/real.rs`, verified;
`src/real_theory.rs`, the unverified theory and the tests).

- **Verification:** Sundance's library verifies with 946 items (867 before), 0 errors. The
  prototype crate verifies with 99 items (B0's 68, plus 31 for the real-type shell), 0 errors.
  Its only `external_body` items are the five theory hooks and `make_theory`, which claim
  nothing. The only axiom it calls is T-Y4's `axiom_uid_injective`.
- **Tests:** clippy is clean, and Sundance's 318 unit tests pass. The prototype's 17 tests pass:
  B0's 11, and 6 on the real `sunstone::Solver` with Sundance's real front end
  (`Glue::new`, `encode_input`, `side_constraints`) and producers:
  - an EUF conflict (`a = b`, `b = c`, `a ≠ c` over an uninterpreted sort) is `unsat` through
    `process_assignment`'s conflict buffer, and `sat` without the e-graph;
  - `∃x. p(x) ∧ ¬p(x)` is `unsat` through `Skolemization::new` and `skolem_clauses`, and
    `sat` without them;
  - `(assert p)` is `sat`;
  - a buffer built against a second `CNFCache` (`[¬v]` with `v` standing for `false` there, but
    for `p` in the solver's cache) is refused, and the answer is `unknown`, not `unsat`.

**The anchor** (`src/verified/sig_anchor.rs`, `yaspar_spec.rs`):
- `input_sig()` is the uninterpreted spec constant of the approved T-Y4 text.
  `CNFCache::new_for` and `Glue::new` require `ctx_sig(ctx) == input_sig()`.
- `sig_ext(base, entries)` is `skolem_sig` over a list of `(name, sort)` entries, with the
  lemmas `extend_sig` needs (`lemma_sig_ext_append`, `lemma_sig_ext_extends`,
  `lemma_skolem_sig_sorts`).
- `SigAnchor` holds the exec list of Skolem constants (`Vec<(Str, YSort)>`). It is never
  mutated: `extend` builds a new one. Its type invariant is that the names are pairwise
  distinct, and `sig()` is `sig_ext(input_sig(), entries)`. `same` compares two lists element by
  element with `str_eq` and `sort_eq` (T-Y4) and ensures equal signatures.
- `CNFCache`, `ClauseBuf`, `SkolemBatch` (`before`, and `rest`'s anchor for `sig2`) and `Glue`
  hold an `Rc<SigAnchor>`, and their invariants tie their ghost signatures to it.
  `Glue::inv()` now also says `sig0 == input_sig()`. `Skolemization::wf` records the exec
  entries of its constants, so that `skolem_clauses` can call `extend_sig` with them.
- S3 now reads `cache.sig() == input_sig()` (`VERIFICATION_PLAN.md`).

**P1–P3:**
- **P1, the glue invariant at the end:** as in B0. The shell's type invariant (`live_ok`)
  holds `glue.inv()`, `emitted` empty, and `returned_clauses(external_clauses_added()) ==
  base ++ delivered`. `solve_real` reads it back from the shell that
  `disconnect_external_propagator` returns.
- **P2, the frame:** no frame clause is needed.
  - `sig0 == input_sig()` is part of `Glue::inv()`.
  - `inputs`: `Glue::assertions()` ensures `inputs() == view_all(input_sig(), assertions)`.
    The driver keeps a copy of the assertion handles before `solve()` and compares uids with
    the returned glue's (`same_terms`, `axiom_uid_injective`, T-Y4). A mismatch gives
    `unknown`.
  - `base`: not needed. `solver.clauses()` is `glue.base() ++ delivered` of the returned glue,
    directly from `returned_clauses` (P1), and the new `Glue::lemma_unsat_delivered` turns
    `prop_unsat(base ++ delivered)` into `unsat_sound(sig0, inputs)` for whatever `base` the
    returned glue has.
- **P3, the decisions:** B0's assignment `Mirror`, unchanged.

**The `push_*` preconditions.** The shell pushes through three new `Glue` methods,
`push_buf_lits`, `push_skolem_batch_lits` and `push_valid_lits`. They take the literal map as
a ghost argument checked by the shell, instead of `tracks(cache)`:
- **`wf()` of the request: type invariants.**
  - `SkolemBatch` is never mutated after `skolem_clauses` builds it, so `wf()` is its type
    invariant.
  - `ClauseBuf` is mutated. It is now a wrapper around its old fields (`BufParts`) with
    `wf()` as its type invariant. Each of its six mutators uses B0's swap-out pattern
    (`take_parts`): it swaps the parts out for an empty buffer with the same snapshot,
    changes them, and writes a new buffer back. The verified bodies are unchanged.
  - Both invariants hold as long as each constructor's and mutator's preconditions hold at
    its unverified call sites. These are the producer obligations S3 and S5–S18, unchanged.
    What S2 says by review (requests are not mutated outside their methods) is now checked
    for these two types.
- **No hypotheses (`hyps() == []`) and every clause proved (`proved()[j]`):** exec flags of
  `ClauseBuf`. `no_hyps` is set by `new` and clear for `new_with_hyps`; `all_proved` is set by
  both constructors and cleared by the unproved pushes (and by `extend_guarded` from a buffer
  whose flag is clear). The shell refuses a buffer if either flag is clear.
- **The signature equalities** (`b.sig() == glue.sig()`, `glue.sig() == batch.sig_before()`):
  `SigAnchor::same` on the request's anchor and the glue's.
- **The literal part of `tracks(cache)`** (`agree_on`, `lits_extend`, `lits_wf`,
  `lits_ok`): run-time checks, as in B0, against an exec literal mirror (`LitMirror`,
  `var → uid`).
  - A `describing` `CNFCache` records, per variable, the uid of the term it was allocated
    for (`alloc`). Its invariant ties each to the literal map (`var_is`). Buffers made from a
    describing cache record the uids of each proved clause's literals (`describe`), and
    `SkolemBatch` records them for its guarded clause.
  - **Finding:** the mirror cannot use `var_map_reverse`. It is re-pointed to equivalent
    terms, so its uid is not the one the variable's literal-map entry was made from. The exact
    allocation uids are needed.
  - The shell checks each literal's uid against the mirror, or extends the mirror with a
    variable the glue does not have yet. Agreement at the clause's variables is enough, by
    locality (`lemma_valid_agree`, `lemma_skolem_cond_agree`).
  - The CaDiCaL path leaves `describing` off and pays nothing for it.
- **A failed check poisons the shell.** It drops that request and every later one, and the
  driver answers `unknown`, never `sat`. This replaces B0's per-clause drop: it is simpler, and
  dropping clauses is sound for `unsat`.
- **Before `solve()`:** the new `Glue::add_buffered_sunstone` gives a buffered clause to
  `sunstone::Solver::add_clause`, with `solver.clauses() == glue.base()` as the loop
  invariant. On this backend S4 is proved. The driver's own precondition, `glue.tracks(cache)`
  with `sig() == sig0()` before `solve()`, is what `main` establishes today (S3).

**Cost on the CaDiCaL path:** none measurable. On the 485 files of `tests/regression/smt_files`
(release builds, `--no-default-features`, best of 3 per file, the anchored build against
`HEAD`), every answer is the same. The 472 files that both builds answer (the other 13 end
the same way on both, in an error or the 20 s timeout) take 25.94 s before and 25.98 s after
(+0.13%, within noise; per file from −0.6% to +1.3% on the largest ones). The anchor adds one
`Rc` clone per `ClauseBuf` and per `take_parts` swap, and the run-time checks, the comparisons
and the descriptions run only on the Sunstone path. B8 does the full benchmark.

**For B1:** the driver and the shell of `real.rs` are the starting point. What is left is the
real callback code (the push-request split of B1, with the cache made `describing` on the
Sunstone path), the proof tracer, and the stats.


### B1. A verified driver on Sunstone's API, replacing `run_sunstone`

- **The verified driver** (e.g. `src/verified/sat_driver.rs`) replaces part A's unverified
  `run_sunstone`. It runs the sequence of A2 inside `verus!` and calls Sunstone's verified API:
  - `Solver::new(&[])`, which gives `clauses() == []`, `initial(control())` and
    `proof_empty()`;
  - `connect_proof_tracer` (with A4's `SunstoneTracer`, whose constructor ensures
    `received().len() == 0`) and `connect_terminator`;
  - adding the buffered clauses through a Sunstone variant of `Glue::add_buffered` that calls
    `Solver::add_clause`, with the loop invariant `solver.clauses() == glue.base()`. For this
    backend, S4 becomes a proof obligation that Verus discharges;
  - building the shell, which takes ownership of the glue. Its constructor records the
    snapshots of B0 and ensures empty notifications and an empty observed set, as
    `connect_external_propagator` requires;
  - `connect_external_propagator`, the initial `add_observed_var`s (which keep `synced()`),
    `solve()`, and `disconnect_external_propagator()`;
  - the final check (B4).
- **Unverified pieces** come in as `external_body` hooks that claim nothing:
  - recording each buffered clause with the proof tracer;
  - the stats;
  - debug output.

  They never get `&mut` access to the glue, the shell or the solver. The tracer and the
  terminator are passed in.
- **The proof tracer** is A4's `SunstoneTracer`, unchanged. Its tracer-behaviour checks and
  proof tests are done in A4 and A6.
- **Restructure the callback code** (`cadical_propagator.rs`) to the B0 split:
  - **Push requests:** it collects push requests instead of pushing, and reads the glue only
    through `&`.
  - **Decisions:** wherever it now checks whether the glue is empty (to reject a model, or to
    decide whether a round produced clauses), it also counts its pending requests.
  - **CaDiCaL and MiniSat:** they keep today's behaviour. Their wrappers own the glue and apply
    the requests right away, in unverified code as today, so their claims rest on T-C1 and the
    reviewed obligations as before.
  - **Order and cost:** the clause order must not change, and the cost is benchmarked (the
    zero-overhead rule).

**Result (2026-12-18): done, together with B2.** The driver needs the verified shell, so B2
landed in the same change.

- **Files:** `src/verified/sunstone_driver.rs` (`solve_sunstone`, `Verdict`) and
  `src/verified/sunstone_shell.rs` (the shell, the mirror, `LitMirror`, the push requests
  `Req` and `respond`). `src/sunstone_adapter.rs` and its six unit tests are deleted, and with
  them T-C2. `run_sunstone` is gone from `cdcl.rs`.
- **The theorem:** `solve_sunstone` ensures
  `r.0 is Unsat ==> unsat_sound(glue.sig0(), glue.inputs(), Answer::Unsat)`. It needs no
  trusted item beyond the approved T-Y4 anchor. Its hooks claim nothing.
- **A Verus bug moved the connections out of the driver.** Verus rejects a `dyn` of a trait
  from another crate with "trait … not declared to Verus". The delayed dyn-compatibility check
  (`finish_dyn_compatability_checks`, `vir/src/well_formed.rs`) builds its trait map from the
  local crate's traits only. Upstream `main` (`f049e6dc1`) still has it. A `dyn` of a local
  trait passes. `connect_proof_tracer` and `connect_terminator` take
  `&mut dyn sunstone::Tracer` and `&mut dyn Terminator`, so on 2026-12-18 the user chose this
  layout:
  - `cdcl.rs` builds the solver (`Solver::new(&[])`) and connects the tracer and the
    terminator;
  - the driver takes the solver and requires its state (the invariant, no propagator, no
    assumptions, `clauses() == glue.base()`);
  - that call-site obligation is the new S19 (register review). It is outside the claim, like
    the backend.
- **The push-request split:**
  - The callback code (`CustomExternalPropagator`) pushes through a `ClauseSink`.
  - On CaDiCaL and MiniSat, the sink is the glue itself. The new `CadicalPropagator` owns the
    glue and the assignment vector, and it applies each request right away, in the same order
    as before.
  - On Sunstone, the hooks collect `Req`s, and the shell applies them with the verified
    `push_buffer` and `push_skolem`.
  - Unverified clauses (arithmetic backends outside the verified configuration) are delivered
    in their queue order and taint the shell. Its `unsat` is then `UnsatUnverified`, which is
    never claimed. With the default arithmetic they would poison the shell instead.
  - The mirror's `values()` replaces the assignment vector on Sunstone, so the vector is not
    duplicated.
- **B3 and B4:** the bridge lemmas are `lemma_bridge` in the driver, not in a separate
  `sunstone_bridge.rs`. The driver proves B4's theorem, but `--verified-fragment` still rejects
  Sunstone (the rest of B4, after the review of S19). Sunstone is still opt-in (B5).
- **Checks:**
  - Verus: 1001 verified, 0 errors (946 before).
  - clippy `--tests -D warnings`, the copyright check and rustfmt on the changed unverified
    files pass. `--workspace` clippy and `cargo fmt --check` still report the earlier findings
    in `verification/sunstone-proto` and in `src/verified/`.
  - Unit tests: 312 pass (318 before, minus the adapter's 6).
  - `tests/sunstone_backend_test.rs`: 8 pass.
  - Regression suite, 485 files: 0 incorrect on CaDiCaL (477 correct) and on Sunstone (478
    correct, 5 over the limit), as in part A.
- **Cost on the CaDiCaL path:** none measurable. The setup is the B0e one: 485 files, release
  builds, `--no-default-features`, best of 3 per file, this change against `HEAD`. Every answer
  is the same. 13 files end the same way on both builds: 8 in an error and 5 at the 20 s
  timeout. The other 472 take 25.92 s before and 25.96 s after (+0.19%, within noise). On the
  largest files the change is between −0.7% and +0.7%.

### B2. Verified trait methods of `SunstonePropagator`

The verified shell replaces part A's `SunstoneAdapter`, and T-C2 is deleted with it.

- **Spec functions:**
  - `notifications_received`, `observed_variables` and `accepted_model` are ghost fields of
    the shell;
  - `external_clauses_added` is the ghost list of returned clauses, each with `forgettable =
    false`. The type invariant equates it with the glue's `delivered()`.
- **Each method:**
  1. Swap the shell out (B0).
  2. Feed the notification to the mirror (verified).
  3. Run the callback code: an `external_body` call that claims nothing. It gets `&Glue` and
     `&mirror`, and `&mut` only to unverified state (solver state, theory solvers, stats).
  4. Apply the returned push requests with the verified `push_*`.
  5. Build the response with a `take_clause` loop:
     - `ClauseQueue::take_clause()` (new, verified) removes the next pending clause whole, in
       the order CaDiCaL saw (the last queued clause first), and appends it to `delivered()`.
       `wf()` is kept: the clause was queued, so `db_implies(queued, delivered)` still holds.
       `Glue::take_clause()` wraps it and, like `next_lit`, changes no other ghost state.
       `next_lit` stays, for CaDiCaL and MiniSat;
     - each literal is registered with the proof tracer, and the binary and longer clauses are
       counted, as part A's adapter did through the pull-style methods;
     - the response's clauses are exactly the newly delivered ones;
     - the pending observed variables become `new_observed_vars`;
     - `well_formed()` follows from `lits_ok` and a range check on the variables.
  6. Update the ghost fields, build the new shell (Verus checks the invariant), and prove the
     trait's ensures.
- **`cb_check_found_model`:** `Reject` only with a non-empty response. This is enforced by a
  run-time check, plus a panic helper with `ensures false` (T-P1).
- **`cb_decide`:** the callback code proposes a literal. The shell returns it only if the
  mirror says that it is observed and unassigned; otherwise it returns `None`.
  - **The mirror** keeps the assigned literals per level and an assigned/observed bitmap. Its
    invariant relates it to `view_levels(notifications_received())` and to `var_notified`.
  - **Lemmas** are needed for `Assigned` (from the trait's `lits_unassigned` precondition), for
    `NewLevel`, and for `Backtrack { level }` (`take(level + 1)`).
  - **Zero overhead:** the mirror replaces `CustomExternalPropagator::assignments`, which has
    the same `(level + 1) * sign` encoding and the same backtrack loop. It does not duplicate
    it. The callback code reads it through `&`.
- **Tracer adapter:** B1.

### B3. Bridge lemmas

These go in a new `src/verified/sunstone_bridge.rs`, so the spec crate stays independent of
`ipasir-spec`. This task does not depend on the others. Do it after B0, so that B0 has full
focus.

- `view_clause` (ipasir-spec) is `clause_of` (Sundance). Both are `Seq<int>`.
- **Assignments.** For clauses without the literal 0:
  `(∀a: int → bool. ¬formula_satisfied(a, f)) ⇒ prop_unsat(f)`. Map a Sundance assignment
  (`nat → bool`) to an `int → bool` one; `lit_satisfied` and `lit_true` agree on non-zero
  literals.
- **The verdict.** After `solve`, three facts give `∀a. ¬formula_satisfied(a, clauses())`:
  - the state is `Unsat`;
  - there were no assumptions at the solve;
  - `is_failed(l) ⇒ l` is an assumption.
- **The external clauses.** If `p0.external_clauses_added() == []`, then
  `returned_since(Some(p0), Some(p1))` equals `returned_clauses(p1.external_clauses_added())`.

**Result (2026-12-18): done, in B1's driver** (`src/verified/sunstone_driver.rs`), not in a
separate file; the spec crate still does not depend on `ipasir-spec`.

- `view_clause` and `clause_of` have the same definition (`map_values(|l| l as int)`), so they
  are interchangeable with no lemma; the shell and the glue use this (`=~=`).
- The assignments: `lemma_bridge`.
- The verdict: proved inline after `solve()`, from `Unsat`, no assumptions, and `is_failed`.
- The external clauses: proved inline for any `added0` (the clauses the shell started with), a
  generalization of the `[]` case, using `lemma_returned_append` from the shell.

### B4. The `unsat` exit for Sunstone

The final check is a verified driver step. It ensures
`r ==> unsat_sound(sig0, inputs, SolveResult::Unsat)`, where `sig0` and `inputs` are those of
the glue built by `Glue::new`.

- **It returns `unsat` only if:**
  - `solve()` returned `Unsat`;
  - the returned shell is live (B0).
- **The proof** chains P1 and P2 (from `use_type_invariant`), B3, `lemma_unsat_transfer` and
  `theorem_top_level_unsat`.
- **For the Sunstone backend,** `unsat` comes only from this exit.
- **`--verified-fragment` accepts Sunstone:** `sat_backend` counts as verified for `Sunstone`
  and for `Cadical`. A6's rejection test becomes an acceptance test:
  `--verified-fragment --sat-backend sunstone` answers `unsat` on a small input.

**Result (2026-12-19): done.** The user approved S19 as worded.

- **The theorem and the exit** were done in B1 (`solve_sunstone`). `UnsatUnverified` cannot
  happen under `--verified-fragment`. Only a shell with `allow_unverified` gets tainted, and
  `cdcl.rs` sets that only for an arithmetic backend other than `internalincremental`, which
  the flag rejects.
- **`config.rs`:** `sat_backend` is verified for `Cadical | Sunstone`, and the message reads
  "only cadical or sunstone". The test `rejects_sunstone_backend` is now
  `accepts_sunstone_backend`.
- **`tests/sunstone_backend_test.rs`:** `verified_fragment_rejects_sunstone` is now
  `verified_fragment_accepts_sunstone`: with and without the flag, three small inputs (two
  `unsat`, one `sat`) get the expected answer.
- **Docs:** the statements that `--verified-fragment` rejects Sunstone are fixed in
  `VERIFICATION_PLAN.md` (§2.1, S19, the check table), `ARCHITECTURE.md` (§5.1, §14),
  `SOUNDNESS_CLAIM.md`, `README.md` and `CLAUDE.md`. The register entry T-SS1, for the trust in
  Sunstone's own verification, is left to B6 and is noted as pending in §2.1. `ARCHITECTURE.md`
  §5.2 still describes part A's `run_sunstone`; that is B5's update.
- **Checks:** unit tests 312 pass; `sunstone_backend_test` 8 pass; clippy `--tests -D warnings`,
  rustfmt and the copyright check pass. No `verus!` code changed. On 121 regression files
  (every fourth), `--verified-fragment` gives the same answer on Sunstone as on CaDiCaL
  (release build, 10 s limit).

### B5. Make Sunstone the default; CaDiCaL behind `cadical`

- **`Cargo.toml`:** make `cadical-sys` optional, and add the feature
  `cadical = ["dep:cadical-sys"]`, not enabled by default.
- **`config.rs`:**
  - `SatBackend { Sunstone (default), #[cfg(feature = "cadical")] Cadical, Minisat }`;
  - the `elevate` field and option exist only with `feature = "cadical"`;
  - `search_options` returns a `Vec`, so that the cfg'd entries work and
    `every_option_is_classified` holds in both builds;
  - update the doc comments.

  The three tests of decision 10 pass with the new default, because Sunstone is in the claim
  since B4.
- **Result type:** a Sundance-owned `SolveStatus { Sat, Unsat, Unknown }` replaces
  `cadical_sys::Status` in `main.rs` and `cdcl.rs`.
- **CaDiCaL-only code goes under `#[cfg(feature = "cadical")]`:**
  - `src/verified/cadical_spec.rs`;
  - the CaDiCaL variants of `Glue::add_buffered` and `Glue::unsat`, renamed
    `add_buffered_cadical` and `unsat_cadical`;
  - `impl cadical_sys::ExternalPropagator`. MiniSat's impl must stop forwarding to it: both
    impls call the same inherent methods, so `--features minisat` builds without `cadical`;
  - `ObservedSink::Cadical`;
  - `impl cadical_sys::ProofTracer` (`proof_callbacks.rs`). Move its bodies into inherent
    methods (e.g. `on_original_clause`, `on_derived_clause`, `on_delete_clause`,
    `on_conclude_unsat`), which it and `SunstoneTracer` both call;
  - `DeadlineTerminator`'s `cadical_sys::Terminator` impl;
  - the CaDiCaL driver code in `cdcl.rs`.
- **Gate the tests that need CaDiCaL** (attribute only, bodies unchanged):
  - `src/proof/proof_callbacks.rs`: the whole `tests` module, since all four of its tests call
    `cadical_sys::ProofTracer` methods.
  - `src/proof/proof_tracer.rs`, `tests` module:
    - the import `use cadical_sys::ProofTracer;`;
    - the helpers that only the gated tests use: `pqr_tracer`, `add_input_clause`, `trimmed`;
    - the tests `trims_proof_to_lrat_core`, `trimming_keeps_premises_of_derived_instances`,
      `trimming_keeps_a_rederived_clause_only_under_its_own_id` and
      `trimming_falls_back_to_full_proof_without_core`.

    `orders_defined_functions_by_dependency` and
    `introduces_skolem_parent_before_declaration_and_child_after` stay ungated, together with
    their helpers `parse_assertions` and `tracer_for`. A6's Sunstone-tracer tests keep the
    trimming coverage in the default build.
  - `src/config.rs`: `accepts_defaults_given_explicitly` and `rejects_each_search_option`,
    which pass `--sat-backend cadical` and `--elevate`.
    `tests/verified_configuration_test.rs` still covers the other options in the default
    build.
- **Add a test** (an addition only): `--verified-fragment --sat-backend minisat` is rejected,
  because the gated `rejects_each_search_option` covered it.
- **Docs:**
  - `ARCHITECTURE.md`: the §2 diagram, the §3 layout, §5.1–5.2 (Sunstone as the default,
    response-style callbacks, the `cadical` feature), and §10 (the tracer adapter is the only
    one in the default build);
  - `CLAUDE.md`: backends and features;
  - `README.md`: build instructions;
  - `SOUNDNESS_CLAIM.md`: name the backend.
- **CI** (`.github/workflows/build.yaml`):
  - the `sat_backend` matrix becomes `sunstone`;
  - add a `cadical` job with `--features cadical`;
  - keep the MiniSat jobs and the `verify` job.

  These jobs stay red until GitHub can reach the Sunstone dependency (§2, decision 8). Push
  only when the user asks.

**Result (2026-12-19): done.**

- **Build:** `cadical-sys` is optional, behind `cadical = ["dep:cadical-sys"]`, and is not in
  the default dependency tree. The default `--sat-backend` is `sunstone`. `SatBackend::Cadical`,
  `--elevate` and `DEFAULT_ELEVATE` exist only with the feature. `search_options` returns a
  `Vec`, and the sat-backend check is `SatBackend::is_verified`.
- **`SolveStatus`** (`cdcl.rs`) replaces `cadical_sys::Status`.
- **`cdcl.rs`:** the CaDiCaL and MiniSat path moved into `solve_pull`, gated on
  `any(cadical, minisat)`. `DeadlineTerminator` has one `expired()` that its three trait impls
  call.
- **Gated under `cadical`:**
  - `cadical_spec.rs`;
  - `Glue::add_buffered_cadical` and `Glue::unsat_cadical` (renamed);
  - `ObservedSink::Cadical`;
  - the `cadical_sys::ExternalPropagator`, `ProofTracer` and `Terminator` impls.
- **The CaDiCaL and MiniSat trait impls:** both forward to inherent methods of
  `CadicalPropagator` (the struct is gated on `any(cadical, minisat)`). MiniSat's impl returns
  the trait defaults for `is_lazy` and `are_reasons_forgettable` itself (both `false`, as in
  `cadical-sys`).
- **The tracer events:** the bodies of the CaDiCaL tracer impl are now
  `SMTProofTracer::on_original_clause`, `on_derived_clause`, `on_delete_clause` and
  `on_conclude_unsat`. `SunstoneTracer` calls them. `conclude_sat` and `conclude_unknown` were
  no-ops and still are.
- **Tests:**
  - Gated as listed: 4 in `proof_callbacks.rs`, 4 in `proof_tracer.rs` with their helpers,
    and 2 in `config.rs`.
  - Added `rejects_minisat_backend`.
  - `assert_both_answer` (`sunstone_backend_test.rs`) runs CaDiCaL only with the feature.
- **Docs:** `ARCHITECTURE.md` (§2, §3, §5.1, §5.2, §5.3, §10, §12, §14; this also replaces
  part A's adapter text), `CLAUDE.md`, `README.md` and `SOUNDNESS_CLAIM.md`. The register
  itself (T-SS1, T-C1, S2, S3, S4) is left to B6.
- **CI:**
  - The test matrix is `sat_backend: [sunstone, cadical]`. The `cadical` jobs add
    `--features cadical`; the others test the default build. The MiniSat jobs are unchanged
    and now build without CaDiCaL.
  - `check` and `clippy` run once without and once with `cadical`; rustdoc runs with it.
  - The `verify` job has a second run with `--features cadical`, so the CaDiCaL trust layer
    stays checked. This is a change to the `verify` job beyond the plan, which said to keep it
    as it was.
  - Not pushed.
- **Two rustdoc links fixed:** a link to `CadicalPropagator` (absent in the default build), and
  a link to `lemma_bridge` that was already broken at `HEAD` (proof functions are erased).
- **Checks:**
  - Verus: 998 verified, 0 errors in the default build (the three CaDiCaL-only functions are
    gone), and 1001 verified, 0 errors with `--features cadical`.
  - clippy `--tests -D warnings` passes with no features, `cadical`, `minisat`, and both.
    rustdoc `-D warnings` passes with no features and with `minisat,cadical`. rustfmt and the
    copyright check pass.
  - Unit and integration tests: 303 pass in the default build and with `minisat`; 313 pass
    with `cadical`.
  - Regression suite, 485 files, 0 incorrect on both: Sunstone (default build) 478 correct, 5
    over the limit; CaDiCaL (`--features cadical`) 477 correct, 6 over the limit. These are
    the numbers of B1.
  - Not run: the `local-z3` builds (no `z3.h` on this machine).

### B6. Trust register and docs (user review)

- **The default configuration's TCB:**
  - Remove T-C1; it stays for the `cadical` configuration. T-C2 is already gone (B2).
  - Add **T-SS1**: Sunstone and `ipasir-spec` at the pinned commit verify with Verus
    (`cargo verus verify` in the Sunstone checkout), and Sunstone's own trusted items hold.
    Audit these items and list them:
    - `src/specs/standard_library.rs`;
    - the `assume_specification`s in `internal/decide.rs` (f64 operations, used by heuristics
      only) and in `internal/clausedb.rs` (activity bits);
    - `ProofRecorder::take_proof`;
    - the `external_body` panic helpers;
    - `Terminator`, which Sunstone calls as external code.

    `lrat.rs`, Sunstone's unverified LRAT writer, is not on Sundance's path.
  - Add nothing else (B0's rule). The only exception is an entry the user explicitly approved
    after seeing B0's result, worded as they approved it. Decision 13's signature anchor is
    such an entry: the T-Y4 extension, worded as approved in B0e.
  - **S3:** its push-side part (`tracks(cache)` and the signature equalities at `push_*`) is
    no longer needed for the default configuration, because the shell checks it at run time
    against the anchor (B0e). Its producer-side part stays, as do S5–S18.
- **Existing items:**
  - **S4:** no longer needed for the default configuration, because the driver discharges it.
    It stays for the `cadical` and MiniSat paths.
  - **S2:** the parts for `Instance`, `SkolemBatch`, `EufConflict` and `ClauseBuf` that type
    invariants now cover become machine-checked, so say so in S2. The `Glue` part stays for the
    CaDiCaL and MiniSat paths.
- **Keep T-C1 for the `cadical` configuration.** `VERIFICATION_PLAN.md` §2.2 then lists two
  verified configurations:
  - the default build, which trusts nothing about the SAT solver beyond T-SS1;
  - `--features cadical` with `--sat-backend cadical`, which still trusts T-C1.
- **Update the docs:**
  - `VERIFICATION_PLAN.md`:
    - the status;
    - §1 ("CaDiCaL trusted for now");
    - the §2 table, §2.1 (Sunstone leaves the list of excluded backends) and §2.2;
    - the FFI-shim text in §5 (items 3 and 4);
    - S2 and S4;
    - P8.3, which this supersedes for the default build;
    - the result of B0.
  - `SOUNDNESS_CLAIM.md` and `ARCHITECTURE.md` §14.

**Result (2026-12-19): done.** The user approved items 1–5 as worded on 2026-12-19: T-SS1, the
`cadical` scope of T-C1, the S2 correction, the S3 and S4 updates, and the S19 extension.

- **The audit of Sunstone's trusted items** at `4131da4` found more than the list above. These
  make a claim:
  - `global size_of usize == 8`;
  - the `ensures false` panic helpers;
  - the `std` contracts of `standard_library.rs`;
  - `sort_worst_first` (a permutation);
  - `take_proof`.

  The rest claim nothing:
  - about 25 `assume_specification`s with no `ensures` (heuristics, statistics, debug
    checks; the f64 and activity-bit ones among them);
  - the `requires false` panic helpers;
  - the opaque types;
  - `Terminator`;
  - four `exec_allows_no_decreases_clause` loops (termination only).

  `ipasir-spec` has none, and Sunstone has no `unsafe` code. T-SS1 lists them all.
- **S2 was corrected:** only `ClauseBuf` and `SkolemBatch` have type invariants. `Instance`,
  `InstanceTerms`, `Skolemization`, `EufConflict` and `ProofForest` still rest on
  encapsulation. `Glue::inv()` is machine-checked on Sunstone during `solve` only.
- **A gap closed:** `solve_sunstone` requires that the glue's queue has delivered and emitted
  nothing, and no S-entry said so. `Glue::new` now ensures both (verified: 998, 0 errors), and
  S19 has a paragraph on the glue at the call.
- **Register:**
  - T-SS1 added (proposed);
  - T-C1 scoped to the `cadical` configuration;
  - S2, S3 and S4 updated as planned, with the S2 correction;
  - S19 extended;
  - §2 table, §2.1 (the Sunstone history condensed), and §2.2 (two verified configurations);
  - the status and the claim, §1, §5 items 3 and 4, and P8.3 (superseded for the default
    build).
- **Other docs:** `SOUNDNESS_CLAIM.md` and `ARCHITECTURE.md` §14. A `TRUSTED (T-SS1)` note is
  in the driver's module docs and the `Cargo.toml` pin.

### B7. Verification

- Run `cargo verus verify --no-default-features -- --triggers-mode silent` locally, with both
  feature sets. It verifies Sundance against Sunstone's exported specs.
- Also verify Sunstone at the pin (T-SS1).
- Record the counts and the times.
- GitHub CI gets no changes beyond A8 and B5 (§2, decision 8).

**Result (2026-12-19): done.** Verus `0.2026.11.04.f049e6d` (the local Verus, as accepted in
A0). Cold runs used a fresh target dir each, one after the other on the same host.

| Run | vstd | ipasir-spec | spec | sunstone | solver | Errors | Wall (cold) |
|---|---|---|---|---|---|---|---|
| Sundance, default | 2159 | 6 | 359 | 824 | 998 | 0 | 56 s |
| Sundance, `--features cadical` | 2159 | 6 | 359 | 824 | 1001 | 0 | 69 s |
| Sunstone at `4131da4` (T-SS1) | 2159 | 6 | – | 824 | – | 0 | 35 s |

- Each run also prints `0 verified, 0 errors` for a target with no `verus!` code: the
  `sundance-smt` binary, or Sunstone's binary.
- **Warm runs** (all dependencies cached, nothing changed): under 1 s. Re-verifying only
  `sundance-smt` takes 19 s (default) and 20 s (`cadical`).
- **The prototype crate** `verification/sunstone-proto`, which the root run does not cover:
  99 verified, 0 errors, as in B0e.
- **No `admit()` and no `assume(`** in `src/`, `verification/spec` or
  `verification/sunstone-proto` (B9's first item).
- **One fix:** the first run warned that `lemma_induced_agree` in `src/verified/glue.rs` had a
  parameter named `I` (`non_snake_case`), added in B0. It is now `interp`, and both feature sets
  re-verify with the same counts and no warnings.
- CI is unchanged.

### B8. Re-run the tests and benchmarks

- Run the whole matrix (items 1, 2 and 4–8).
- **Why:** part B changes exec code: the driver, the swap-out pattern, push requests instead
  of direct pushes (also on the CaDiCaL and MiniSat paths), the mirror, and how responses are
  built.
- **Compare:**
  - `partB-sunstone` with `baseline-cadical` and with `partA-sunstone`;
  - `partB-cadical` with `baseline-cadical` and with `partA-cadical`.
- **Expected result:** no failures under the §3 criterion.
- **Zero-overhead check:** the run-time cost of these changes is measured here.

**Result (2026-12-19): done.** Details are in `bench-results/NOTES.md` (untracked); the logs
are `bench-results/matrix/b8-*.log`.

- **Matrix:** every item passes.
  - Item 1: 303 tests. Item 4 (unit, `cadical`): 313 tests.
  - Item 2, and items 4 and 5 for the release tests on CaDiCaL and MiniSat: every test binary
    passes, and the regression suite has 485 files and 0 incorrect on each backend.
  - Item 5: `cargo check --features minisat` passes.
  - Item 6: clippy `-D warnings` is clean with no features, `cadical`, `minisat`, and both.
    CI's rustdoc command also passes (without `local-z3`).
  - Item 7 is B7. Item 8: the copyright check passes.
  - `cargo fmt --check` found formatting differences in 12 files that part B added or changed
    (import and `mod` order, line wrapping). `cargo fmt --all` fixed them. Items 1, 6 and 7
    passed again afterwards, with the same counts.
- **Benchmarks:** no failures in any of the four comparisons (the script exits 0 for all).

  | Run | UNSAT | UNKNOWN | TIMEOUT | ERROR | Differences from part A, same backend |
  |---|---|---|---|---|---|
  | `partB-cadical` | 3118 | 24 | 620 | 1 | 0 |
  | `partB-sunstone` | 3147 | 26 | 589 | 1 | 1 |

  - `partB-cadical` has the same category as `partA-cadical` and as the baseline on every
    file.
  - The one difference between `partB-sunstone` and `partA-sunstone` is a TIMEOUT→UNSAT
    file at the limit (`verussystems/ironkv-smt-delegation_map_v.16`, 10.02 s → 9.87 s).
    Against the baseline, `partB-sunstone` has A7's 54 differences plus this one.
- **Zero-overhead check: no measurable cost.** Time over the `unsat` files both runs answer
  (total ratio, median per-file ratio):

  | Comparison | All common `unsat` | Files of 1 s or more |
  |---|---|---|
  | `partB-cadical` / `partA-cadical` | 1.003, 1.000 | 1.001, 1.000 (231 files) |
  | `partB-sunstone` / `partA-sunstone` | 0.989, 1.000 | 0.995, 0.997 (215 files) |

  A7's noise floor (`partA-cadical` / baseline) was 0.984.
- **The median ratio of `partB-sunstone` against the baseline is 0.86** (A7: 1.00). This is
  start-up time, not search:
  - the default build no longer links CaDiCaL or libstdc++, and starts faster: 1.05 ms per
    run on `(assert false)` against 1.56 ms;
  - times have 0.01 s resolution, and most files take 0.04–0.05 s, so the 0.5 ms moves many
    of them down a bucket. The CDF is `bench-results/partB-cdf.png`.
- **Proof spot check** (A7's sample, with the `cadical` build): all 50 files answer `unsat`,
  with well-formed proofs, on both backends. The `--proof` overhead is as in A7 (×1.02 on
  CaDiCaL, ×1.11 on Sunstone). All 100 proofs have the same size as in A7, byte for byte.

### B9. Exit criteria for part B

- [x] `cargo verus verify` passes with no `admit` and no `assume` (B7).
- [x] In the default configuration, nothing about the SAT solver is trusted beyond T-SS1, and
      part B added no other trusted or reviewed item, unless the user approved it after B0.
      The exceptions are the T-Y4 extension (B0e) and S19 (B4), both approved (B6).
- [x] Sunstone is the default, and CaDiCaL is behind the `cadical` feature (B5).
- [x] The matrix and the benchmarks pass, as in A9 (B8).
- [x] The user has approved the register and doc changes (B6).
- [ ] Commits only when the user asks.

## 7. Order and checkpoints

- **Part A:** A0 → A1 → A2 with A3 (they compile together) → A4 → A5 → A6 → A7 → A8.
- **Part B:**
  - **B0 comes first, right after A9.** It gates the rest of part B.
  - After B0's stop: B0a (scoping, done: a no-go) → user decision (decision 13) → B0e (the
    signature-anchor prototype). B0b–B0d are not pursued.
  - Then B1 → B2 → B4 → B5 → B6 → B7 → B8.
  - B3 is independent, and is done after B0.
- **Natural checkpoints:**
  1. A0: the comparison script and the baseline.
  2. A1–A3: Sunstone runs.
  3. A4: proofs on Sunstone.
  4. A5: verification passes, and the T-C2 register text.
  5. A6.
  6. The A7 report.
  7. **The B0 result: go, or stop and decide.** Stopped on 2026-12-17, on the signature
     anchor (see the result at the end of B0).
  7a. The B0a result: is the ownership split feasible? Done on 2026-12-18: a no-go as scoped,
      with three options for the user (see B0a's result).
  7b. The register text for the signature anchor (approved by the user), then the B0e result:
      go, or stop and decide. Done on 2026-12-18: a go (see B0e's result).
  8. B1–B4: Sunstone's `unsat` is in the claim.
  9. B5: Sunstone is the default.
  10. B6.

## 8. Risks and open questions

- **The type-invariant prototype (B0)** is the main risk of part B. Part B stops at B0 and the
  user decides if either of these happens:
  - the swap-out pattern does not get past the unwinding restriction;
  - a `push_*` precondition cannot be machine-checked. `tracks(cache)` is the most likely one.

  B0 stopped on the second condition. The literal part of `tracks(cache)` is checked at run
  time. The signature equalities, and P2's `sig0`, need an anchor for the signature (B0's
  result).
- **The ownership split (B0a)** is not pursued. B0a found it infeasible as scoped: moving the
  producers into the shell also makes their call-site obligations (S5–S18) proof obligations
  about the unverified e-graph and term registration.
- **The signature anchor (B0e)** is now the main risk of part B. Three things can go wrong:
  - the anchor may not fit the real types without a type invariant on a mutated value (the
    unwinding restriction);
  - `ClauseBuf::proved` may not be knowable of a buffer that unverified code hands over;
  - copying and comparing the Skolem lists may cost too much on the CaDiCaL path.

  If any of these happens, the work stops and goes to the user. The one trusted fact it adds
  (decision 13) needs the user's approval of its exact text. There is no fallback to a reviewed
  argument.

  None of the three happened (B0e's result): `ClauseBuf` takes a type invariant with the
  swap-out pattern, its `proved` flags are known through an exec flag, and the lists are shared
  (`Rc`) and compared only on the Sunstone path.
- **Restructuring the callback code** (B1) to use push requests instead of direct pushes
  touches every theory path. It must keep the clause order, and it is benchmarked.
- **CI and the path dependency.** From A1 on, Sunstone is a non-optional path dependency, so
  GitHub CI cannot build until Sunstone is reachable. The user accepted this (§2, decision 8).
  Everything is checked locally.
- **Verus versions.**
  - Sundance's CI pins `0.2026.11.02.8bf68ee`; the local install is `0.2026.11.04.f049e6d`.
  - Both crates pin vstd `=0.0.0-2026-11-01-0251`.
  - Sunstone verifies with the local Verus. The CI pin's prebuilt binary does not run on this
    host, and the user accepted the local Verus (A0).
- **Verification time.** cargo-verus caches Sunstone's verification, so a Sundance run does
  not verify it again (A1, see the result at the end of A3).
- **Performance.**
  - Sunstone has none of CaDiCaL's inprocessing, rephasing or target phases, and it cannot be
    tuned, because it is read-only.
  - Timeout differences are allowed, but they are quantified (A7).
  - The levers on Sundance's side are clause order, response batching and deduplicated observed
    variables.
- **Protocol strictness.** Sunstone checks the propagator protocol at run time. It panics on a
  bad decision, an empty reject or a non-literal, where CaDiCaL may have been lenient. Three
  things catch these: the A3 audit and decision filter, the `error` category of the comparison,
  and the protocol tests (A6).
- **Panics now unwind** on the Sunstone backend, through Rust, instead of aborting at the FFI
  boundary: the exit status is 101 instead of SIGABRT.
  - `rejection_test` counts a normal exit without an answer as a rejection, and a signal as a
    crash, so this can only help.
  - T-P1 (nothing catches a panic) still holds; do not introduce `catch_unwind`.
  - Update the comment in `main.rs` about panics inside CaDiCaL callbacks (A8).
- **Clause delivery semantics.**
  - Clauses are now delivered whole and in a response, after every callback, instead of being
    pulled literal by literal at the points CaDiCaL chooses. Their order is kept, and they stay
    non-forgettable. A clause may reach Sunstone sooner than it reached CaDiCaL.
  - Variables observed through a response take effect when Sunstone processes it: right after
    the callback returns, before any further assignment.
- **Proof output** (A4). Small differences in what the tracer echoes (clause ids, literal
  order) can affect trimming. `edrat_proof_test` checks only well-formedness, so trimmed proofs
  are also inspected by hand.
- **Name clash.** Sunstone and Sundance both export a `SolverState`: Sunstone's is its protocol
  state, Sundance's is `solver_state::SolverState`. Use qualified paths.
