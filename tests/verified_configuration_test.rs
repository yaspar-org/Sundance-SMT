// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Checks that the solver binary enforces the verified configuration: with
//! `--verified-fragment`, a search option other than its default is an error, and no answer is
//! printed; output options and the timeout are accepted.

use std::fs;
use std::process::{Command, Output};

/// An unsat input that needs the arithmetic backend.
const UNSAT_LIA: &str = "(set-logic QF_LIA)
(declare-const x Int)
(assert (< x 0))
(assert (> x 0))
(check-sat)
";

fn run(input: &str, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_sundance-smt"))
        .arg(input)
        .args(args)
        .output()
        .expect("Failed to execute solver")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).trim().to_string()
}

/// Whether `text` contains `option` as a whole (`--arithmetic internal` is not mentioned by
/// `--arithmetic internalincremental`).
fn mentions(text: &str, option: &str) -> bool {
    text.match_indices(option).any(|(i, _)| {
        text[i + option.len()..]
            .chars()
            .next()
            .is_none_or(|c| !c.is_alphanumeric())
    })
}

#[test]
fn verified_configuration_is_enforced() {
    let input = std::env::temp_dir().join(format!(
        "sundance-verified-config-{}.smt2",
        std::process::id()
    ));
    fs::write(&input, UNSAT_LIA).expect("Failed to write the input");
    let input = input.to_str().unwrap().to_string();

    // The verified backend, named explicitly because a build with Z3 defaults to another one.
    let verified = ["--verified-fragment", "--arithmetic", "internalincremental"];

    // Output options and the timeout are free.
    let mut free = verified.to_vec();
    free.extend(["--stats", "--timeout", "10"]);
    let o = run(&input, &free);
    assert_eq!(stdout(&o), "unsat", "{o:?}");

    // Every non-default search option is rejected before solving.
    let rejected: [&[&str]; 6] = [
        &["--verified-fragment", "--arithmetic", "internal"],
        &["--verified-fragment", "--arithmetic", "none"],
        &["--ddsmt"],
        &["--eager-qi", "-1"],
        &["--eager-skolem"],
        &["--infer-triggers"],
    ];
    for extra in rejected {
        let mut argv = if extra.contains(&"--verified-fragment") {
            vec![]
        } else {
            verified.to_vec()
        };
        argv.extend_from_slice(extra);
        let o = run(&input, &argv);
        let stderr = String::from_utf8_lossy(&o.stderr);
        assert_eq!(stdout(&o), "", "{argv:?} must not answer: {o:?}");
        assert!(!o.status.success(), "{argv:?} must fail: {o:?}");
        let shown: Vec<&str> = extra
            .iter()
            .copied()
            .filter(|a| *a != "--verified-fragment")
            .collect();
        assert!(
            stderr.contains("--verified-fragment") && mentions(&stderr, &shown.join(" ")),
            "{argv:?}: {stderr}"
        );
        // Without --verified-fragment, the same options are accepted. (Not every answer is
        // right: `--arithmetic none` ignores the arithmetic and answers `sat` here.)
        let without: Vec<&str> = argv
            .iter()
            .copied()
            .filter(|a| *a != "--verified-fragment")
            .collect();
        let o = run(&input, &without);
        assert!(
            o.status.success() && ["sat", "unsat", "unknown"].contains(&stdout(&o).as_str()),
            "{without:?}: {o:?}"
        );
    }

    // The options are checked before the input is read.
    let o = run(
        "/nonexistent/input.smt2",
        &["--verified-fragment", "--ddsmt"],
    );
    let stderr = String::from_utf8_lossy(&o.stderr);
    assert!(
        stderr.contains("--ddsmt") && !stderr.contains("Error reading file"),
        "{stderr}"
    );

    let _ = fs::remove_file(&input);
}
