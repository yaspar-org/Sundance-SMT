// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Checks the Sunstone backend (`--sat-backend sunstone`) through the solver binary: that
//! `--verified-fragment` accepts it, that its trimmed and partial eDRAT proofs are well formed,
//! and that the propagator protocol works on inputs that exercise each kind of callback.

use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const SUNSTONE: [&str; 2] = ["--sat-backend", "sunstone"];
const EDRAT_DIR: &str = "tests/regression/smt_files/edrat_trimming";
/// An unsat input that takes Sunstone several seconds.
const SLOW_UNSAT: &str = "tests/regression/smt_files/eq_diamond/eq_diamond19.smt2";
const SKOLEM_PREFIX: &str = "skolem-variable-";

/// A file in the temporary directory, unique to this process and `name`, removed on drop.
struct TempFile(PathBuf);

impl TempFile {
    fn new(name: &str) -> Self {
        TempFile(std::env::temp_dir().join(format!(
            "sundance-sunstone-test-{}-{name}",
            std::process::id()
        )))
    }

    /// A temporary `.smt2` file containing `contents`.
    fn input(name: &str, contents: &str) -> Self {
        let file = TempFile::new(&format!("{name}.smt2"));
        fs::write(&file.0, contents).expect("Failed to write the input");
        file
    }

    fn path(&self) -> &str {
        self.0.to_str().unwrap()
    }

    fn read(&self) -> String {
        fs::read_to_string(&self.0).expect("Failed to read the output file")
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn run(input: impl AsRef<Path>, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_sundance-smt"))
        .arg(input.as_ref())
        .args(args)
        .output()
        .expect("Failed to execute solver")
}

fn sunstone(input: impl AsRef<Path>, args: &[&str]) -> Output {
    let mut argv = SUNSTONE.to_vec();
    argv.extend_from_slice(args);
    run(input, &argv)
}

/// The answer: the last line on stdout.
fn answer(o: &Output) -> String {
    let stdout = String::from_utf8_lossy(&o.stdout);
    stdout.lines().last().unwrap_or("").trim().to_string()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).to_string()
}

/// The value of the top-level counter `name` in the `--stats` output (on stderr).
fn stat(o: &Output, name: &str) -> u64 {
    let stats = stderr(o);
    let key = format!("\"{name}\": ");
    let line = stats
        .lines()
        .find(|l| l.starts_with(&format!("  {key}")))
        .unwrap_or_else(|| panic!("no {name} in {stats}"));
    line.trim()
        .trim_start_matches(&key)
        .trim_end_matches(',')
        .parse()
        .unwrap()
}

/// Asserts that Sunstone answers `expected` on `input`, and so does CaDiCaL if it is built in
/// (the `cadical` feature).
fn assert_both_answer(input: &TempFile, expected: &str) {
    let o = sunstone(&input.0, &[]);
    assert_eq!(answer(&o), expected, "Sunstone: {o:?}");
    if cfg!(feature = "cadical") {
        let o = run(&input.0, &["--sat-backend", "cadical"]);
        assert_eq!(answer(&o), expected, "CaDiCaL: {o:?}");
    }
}

/// Sunstone's `unsat` comes from the verified driver, so `--verified-fragment` accepts it.
#[test]
fn verified_fragment_accepts_sunstone() {
    let inputs = [
        ("unsat-false", "(assert false)\n(check-sat)\n", "unsat"),
        (
            "unsat-euf",
            "(declare-sort U 0)\n(declare-fun f (U) U)\n(declare-const a U)\n\
             (declare-const b U)\n(assert (= a b))\n(assert (not (= (f a) (f b))))\n\
             (check-sat)\n",
            "unsat",
        ),
        (
            "sat-euf",
            "(declare-sort U 0)\n(declare-fun f (U) U)\n(declare-const a U)\n\
             (declare-const b U)\n(assert (not (= (f a) (f b))))\n(check-sat)\n",
            "sat",
        ),
    ];
    for (name, contents, expected) in inputs {
        let input = TempFile::input(name, contents);
        for args in [&["--verified-fragment"][..], &[]] {
            let o = sunstone(&input.0, args);
            assert!(o.status.success(), "{name} {args:?}: {o:?}");
            assert_eq!(answer(&o), expected, "{name} {args:?}: {o:?}");
        }
    }
}

/// The Skolem constants mentioned in `line`.
fn skolem_constants(line: &str) -> impl Iterator<Item = &str> {
    line.split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .filter(|token| token.starts_with(SKOLEM_PREFIX))
}

/// Panics with the offending line if `proof` is not well-formed: each Skolem constant is
/// declared before it is used, and each literal in a clause is defined before the clause and
/// occurs in it once. The same check as `edrat_proof_test.rs`.
fn check_well_formed(name: &str, proof: &str) {
    let mut literals: HashSet<i32> = HashSet::new();
    let mut skolems: HashSet<&str> = HashSet::new();
    for (i, line) in proof.lines().enumerate() {
        let context = || format!("{name}, proof line {}: {line}\n{proof}", i + 1);
        let tokens: Vec<&str> = line.split_whitespace().collect();
        if let Some(rest) = line.strip_prefix("(declare-skolem ") {
            skolems.insert(rest.split_whitespace().nth(2).unwrap());
        } else if let Some(rest) = line.strip_prefix("(edrat-literal ") {
            for skolem in skolem_constants(line) {
                assert!(
                    skolems.contains(skolem),
                    "undeclared {skolem} in {}",
                    context()
                );
            }
            literals.insert(rest.split_whitespace().next().unwrap().parse().unwrap());
        } else if !line.starts_with('(') && !line.starts_with(';') && !tokens.is_empty() {
            let clause = match tokens[0] {
                "d" => continue,
                "t" => &tokens[2..],
                "a" | "q" | "s" => &tokens[1..],
                _ => &tokens[..],
            };
            let (zero, clause) = clause.split_last().unwrap();
            assert_eq!(*zero, "0", "{}", context());
            let mut clause_literals = HashSet::new();
            for lit in clause {
                let lit: i32 = lit.parse().unwrap();
                assert!(
                    literals.contains(&lit.abs()),
                    "literal {lit} used before its definition in {}",
                    context()
                );
                assert!(
                    clause_literals.insert(lit),
                    "repeated literal {lit} in {}",
                    context()
                );
            }
        }
    }
}

/// Whether `proof` contains the empty clause.
fn has_empty_clause(proof: &str) -> bool {
    proof.lines().any(|l| l.trim() == "0")
}

#[test]
fn trimmed_edrat_proofs_are_well_formed_on_sunstone() {
    let mut files: Vec<_> = fs::read_dir(EDRAT_DIR)
        .expect("Failed to read the eDRAT test directory")
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|e| e == "smt2"))
        .collect();
    files.sort();
    assert!(!files.is_empty());
    for file in files {
        let stem = file.file_stem().unwrap().to_str().unwrap();
        let proof_file = TempFile::new(&format!("{stem}.edrat"));
        let o = sunstone(&file, &[&format!("--proof={}", proof_file.path())]);
        assert_eq!(answer(&o), "unsat", "{}: {o:?}", file.display());
        let proof = proof_file.read();
        assert!(has_empty_clause(&proof), "{}:\n{proof}", file.display());
        check_well_formed(&file.display().to_string(), &proof);
    }
}

/// Runs Sunstone with `--partial-proof` and returns the answer and the proof.
fn partial_proof(input: impl AsRef<Path>, name: &str, args: &[&str]) -> (String, String) {
    let proof_file = TempFile::new(&format!("{name}.edrat"));
    let mut argv = vec![format!("--partial-proof={}", proof_file.path())];
    argv.extend(args.iter().map(|a| a.to_string()));
    let argv: Vec<&str> = argv.iter().map(String::as_str).collect();
    let o = sunstone(input, &argv);
    (answer(&o), proof_file.read())
}

#[test]
fn partial_proof_on_sat_is_a_prefix() {
    let input = TempFile::input(
        "partial-sat",
        "(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun f (U) U)
(assert (or (= a b) (distinct (f a) (f b))))
(check-sat)
",
    );
    let (answer, proof) = partial_proof(&input.0, "partial-sat", &[]);
    assert_eq!(answer, "sat");
    assert!(
        proof.starts_with("; PARTIAL eDRAT proof (result: unknown)"),
        "{proof}"
    );
    assert!(proof.contains("(declare-fun f (U) U)"), "{proof}");
    assert!(!has_empty_clause(&proof), "{proof}");
    check_well_formed("partial-sat", &proof);
}

#[test]
fn partial_proof_on_timeout_is_a_prefix() {
    let (answer, proof) = partial_proof(SLOW_UNSAT, "partial-timeout", &["--timeout", "1"]);
    assert_eq!(answer, "unknown");
    assert!(
        proof.starts_with("; PARTIAL eDRAT proof (result: timeout/interrupt)"),
        "{}",
        &proof[..proof.len().min(500)]
    );
    assert!(!has_empty_clause(&proof));
    check_well_formed(SLOW_UNSAT, &proof);
}

/// An arithmetic conflict found on a partial assignment, so its clause is returned from
/// `notify_assignment`, and no model is ever checked.
#[test]
fn theory_conflict_in_notify_assignment() {
    let input = TempFile::input(
        "notify-conflict",
        "(set-logic QF_LIA)
(declare-const x Int)
(assert (< x 0))
(assert (> x 0))
(check-sat)
",
    );
    assert_both_answer(&input, "unsat");
    let trail = TempFile::new("notify-conflict.trail");
    let o = sunstone(
        &input.0,
        &[
            "--arithmetic",
            "internalincremental",
            "--debug",
            "21",
            "--trail-out",
            trail.path(),
        ],
    );
    assert_eq!(answer(&o), "unsat", "{o:?}");
    assert!(
        stderr(&o).contains("Partial arithmetic inconsistency detected"),
        "{o:?}"
    );
    assert!(
        !trail.read().lines().any(|l| l.starts_with("t ")),
        "no model is checked"
    );
}

/// The first model sets `a = b` and `a = c`, which contradicts `f(a) != f(b)`, so it is
/// rejected with a clause; the next one is accepted.
#[test]
fn rejected_model() {
    let input = TempFile::input(
        "rejected-model",
        "(set-logic QF_UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-fun f (U) U)
(assert (distinct (f a) (f b)))
(assert (or (= a b) (= a c)))
(check-sat)
",
    );
    assert_both_answer(&input, "sat");
    let trail = TempFile::new("rejected-model.trail");
    let o = sunstone(&input.0, &["--trail-out", trail.path()]);
    assert_eq!(answer(&o), "sat", "{o:?}");
    let rejected = trail.read().lines().filter(|l| l.starts_with("t ")).count();
    assert!(rejected >= 1, "no model was rejected:\n{}", trail.read());
}

/// A round of instances, returned as a batch of clauses.
#[test]
fn quantifier_batch() {
    let input = TempFile::input(
        "quantifier-batch",
        "(set-logic ALL)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(assert (forall ((x U)) (! (= (f x) a) :pattern ((f x)))))
(assert (or (not (= (f b) a)) (not (= (f c) a))))
(check-sat)
",
    );
    assert_both_answer(&input, "unsat");
    let o = sunstone(&input.0, &["--stats"]);
    assert_eq!(answer(&o), "unsat", "{o:?}");
    assert!(stat(&o, "instantiation_rounds") >= 1, "{o:?}");
    assert!(stat(&o, "instantiations") >= 2, "{o:?}");
}

/// A recursive datatype: the propagator decides the base-case testers through `cb_decide`,
/// and the adapter passes the decisions on, because their variables are observed.
#[test]
fn datatype_decision() {
    let input = TempFile::input(
        "datatype-decision",
        "(set-logic ALL)
(declare-datatypes ((List 0)) (((nil) (cons (hd Int) (tl List)))))
(declare-const l List)
(declare-const m List)
(assert (= (tl l) m))
(assert ((_ is cons) l))
(check-sat)
",
    );
    assert_both_answer(&input, "sat");
    let o = sunstone(&input.0, &["--debug", "7"]);
    assert_eq!(answer(&o), "sat", "{o:?}");
    assert!(
        stderr(&o).contains("SUNSTONE: propagator decision"),
        "no decision was passed on"
    );
}
