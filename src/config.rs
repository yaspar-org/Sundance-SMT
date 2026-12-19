// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Solver configuration and command line parsing

use crate::arithmetic::lp::ArithSolver;
use clap::{Parser, ValueEnum};
use std::path::PathBuf;

/// Default of `--eager-qi` (eager quantifier instantiation off).
pub const DEFAULT_EAGER_QI: i32 = 0;
/// Default of `--elevate` (the `cadical` feature).
#[cfg(feature = "cadical")]
pub const DEFAULT_ELEVATE: i32 = 3;
/// Default of `--max-arith-conflicts-per-round` (uncapped).
pub const DEFAULT_MAX_ARITH_CONFLICTS_PER_ROUND: usize = usize::MAX;
/// Default of `--batch-cap`.
pub const DEFAULT_BATCH_CAP: usize = 85;

/// Sundance is an SMT solver for program verification
#[derive(Parser, Debug)]
#[command(version, about, long_about = None)]
pub struct Args {
    /// input SMT file name
    #[arg()]
    pub smt_file: PathBuf,
    /// Enable debug output. Level 0-5 controls verbosity
    #[arg(short, long, default_value_t = 0, value_parser = clap::value_parser!(u8).range(0..=30))]
    pub debug: u8,
    /// Enable eDRAT proof production and write to specified file
    #[arg(long)]
    pub proof: Option<PathBuf>,
    /// Dump the eDRAT proof forest at termination for any result; complete on unsat, else a prefix. Mutually exclusive with --proof
    #[arg(long, conflicts_with = "proof")]
    pub partial_proof: Option<PathBuf>,
    /// Log each refuted propositional model to this file. Line-tagged format, streamed as the search runs: `t <signed lits>` per refuted model, then `m <var> <atom>` map lines appended at the end
    #[arg(long)]
    pub trail_out: Option<PathBuf>,
    // /// Set the maximum activation depth for quantifier instantiations
    // #[arg(long, default_value_t = 5)]
    // pub max_activation_depth: usize,
    // /// Enable instantiation based on goal
    // #[arg(long)]
    // pub goal_based_instantiation: bool,
    #[cfg_attr(feature = "z3-solver", arg(long, default_value_t = ArithSolver::Z3Incremental, value_enum))]
    #[cfg_attr(not(feature = "z3-solver"), arg(long, default_value_t = ArithSolver::InternalIncremental, value_enum))]
    pub arithmetic: ArithSolver,
    /// Run only what the Verus soundness proof covers: reject inputs outside its fragment
    /// (parametric datatypes and sorts) and any search option other than its default
    /// (`--arithmetic internalincremental`, `--sat-backend sunstone` or `cadical`, and no
    /// `--ddsmt`, `--eager-qi`, `--eager-skolem`, `--infer-triggers`, `--elevate`, `--batch-cap`
    /// or `--max-arith-conflicts-per-round`). See VERIFICATION_PLAN.md.
    #[arg(long, default_value_t = false)]
    pub verified_fragment: bool,
    /// Turns on lazy datatype instantiation for certain axioms
    #[arg(long, default_value_t = true)]
    pub lazy_dt: bool,
    /// Turns on certain (buggy) features to get ddsmt to properly shrink features (WARNING: do not use for real queries)
    #[arg(long, default_value_t = false)]
    pub ddsmt: bool,
    /// Eagerly skolemize every quantifier
    #[arg(long, default_value_t = false)]
    pub eager_skolem: bool,
    /// Max quantifier instantiations to add eagerly at each decision level.
    /// A negative value exhausts one fresh matching round per level; 0 disables eager QI.
    #[arg(long, default_value_t = DEFAULT_EAGER_QI, allow_negative_numbers = true)]
    pub eager_qi: i32,
    /// Infer triggers for `forall` quantifiers that lack a `:pattern` annotation
    /// (Simplify/Z3-style auto-trigger inference). When off (default), an
    /// untriggered `forall` panics instead.
    #[arg(long, default_value_t = false)]
    pub infer_triggers: bool,
    /// Propositional search engine driving the theory propagator
    #[arg(long, default_value_t = SatBackend::Sunstone, value_enum)]
    pub sat_backend: SatBackend,
    /// CaDiCaL elevate setting for lazy quantifier instantiation (0 to disable). Ignored by the
    /// other SAT backends
    #[cfg(feature = "cadical")]
    #[arg(long, default_value_t = DEFAULT_ELEVATE)]
    pub elevate: i32,
    /// Set timeout in seconds (0 means no timeout)
    #[arg(long, default_value_t = 0)]
    pub timeout: u64,
    /// Print solver statistics after solving
    #[arg(long, default_value_t = false)]
    pub stats: bool,
    /// Max arithmetic-model conflicts collected per model-check (usize::MAX = uncapped).
    #[arg(long, default_value_t = DEFAULT_MAX_ARITH_CONFLICTS_PER_ROUND)]
    pub max_arith_conflicts_per_round: usize,
    /// Max pending quantifier materialization steps per complete-model check (instantiations + skolemizations).
    /// 0 = unbounded (materialize all pending).
    #[arg(long, default_value_t = DEFAULT_BATCH_CAP)]
    pub batch_cap: usize,
}

impl Args {
    /// The options that steer the search, each with whether this run has the value of the
    /// verified configuration and, if it does not, the option as given and what is required.
    ///
    /// The soundness proof covers only the default configuration (VERIFICATION_PLAN.md):
    /// - `--arithmetic`: only the incremental LIRA backend's conflicts are proved; the other
    ///   backends' go through `Glue::push_unverified`, which requires `false` (S16). This is
    ///   also required in a build with Z3, whose default is `z3incremental`.
    /// - `--sat-backend`: Sunstone's `unsat` comes from the verified driver `solve_sunstone`
    ///   (S19), and CaDiCaL's (the `cadical` feature) from the verified exit
    ///   `Glue::unsat_cadical` (T-C1). MiniSat's comes from neither.
    /// - `--lazy-dt`: when false, the unverified eager constructor-selector axioms would be added
    ///   (S11). Clap cannot set it to false today; it is checked anyway.
    /// - `--ddsmt`: `Glue::side_constraints` and the lazy datatype lemmas require it off, and its
    ///   quantifier constraints are unproved (S12).
    /// - `--eager-qi`, `--eager-skolem`, `--infer-triggers`, `--elevate` (with the `cadical`
    ///   feature), `--batch-cap`, `--max-arith-conflicts-per-round`: search heuristics. Their clauses go through the same
    ///   verified choke points, but the call-site obligations were reviewed, and the solver
    ///   benchmarked, with their defaults only.
    ///
    /// Every other option is free (`UNCONSTRAINED` in the tests lists them): `--debug`,
    /// `--stats`, `--proof`, `--partial-proof` and `--trail-out` only write output (the proof
    /// tracer is connected in every run, and the debug and trail code only reads the solver
    /// state, or calls the verified `get_term_from_lit`, which keeps the cache and the term
    /// table); `--timeout` stops the SAT solver (`unknown`) and branch-and-bound (`unknown`, the exit it
    /// also takes at its depth limit).
    fn search_options(&self) -> Vec<(&'static str, bool, String)> {
        vec![
            (
                "arithmetic",
                matches!(self.arithmetic, ArithSolver::InternalIncremental),
                format!(
                    "--arithmetic {} (only internalincremental)",
                    self.arithmetic
                ),
            ),
            (
                "sat_backend",
                self.sat_backend.is_verified(),
                format!(
                    "--sat-backend {} (only sunstone or cadical)",
                    self.sat_backend
                ),
            ),
            (
                "lazy_dt",
                self.lazy_dt,
                "--lazy-dt false (only true)".to_string(),
            ),
            ("ddsmt", !self.ddsmt, "--ddsmt".to_string()),
            (
                "eager_qi",
                self.eager_qi == DEFAULT_EAGER_QI,
                format!("--eager-qi {} (only {DEFAULT_EAGER_QI})", self.eager_qi),
            ),
            (
                "eager_skolem",
                !self.eager_skolem,
                "--eager-skolem".to_string(),
            ),
            (
                "infer_triggers",
                !self.infer_triggers,
                "--infer-triggers".to_string(),
            ),
            #[cfg(feature = "cadical")]
            (
                "elevate",
                self.elevate == DEFAULT_ELEVATE,
                format!("--elevate {} (only {DEFAULT_ELEVATE})", self.elevate),
            ),
            (
                "max_arith_conflicts_per_round",
                self.max_arith_conflicts_per_round == DEFAULT_MAX_ARITH_CONFLICTS_PER_ROUND,
                format!(
                    "--max-arith-conflicts-per-round {} (only the default, uncapped)",
                    self.max_arith_conflicts_per_round
                ),
            ),
            (
                "batch_cap",
                self.batch_cap == DEFAULT_BATCH_CAP,
                format!("--batch-cap {} (only {DEFAULT_BATCH_CAP})", self.batch_cap),
            ),
        ]
    }

    /// Under `--verified-fragment`, rejects every search option whose value is not the verified
    /// configuration's (see `search_options`), so that an answer given with `--verified-fragment`
    /// is always one the soundness proof covers. Without `--verified-fragment`, accepts anything.
    pub fn reject_outside_verified_configuration(&self) -> Result<(), String> {
        if !self.verified_fragment {
            return Ok(());
        }
        let outside: Vec<String> = self
            .search_options()
            .into_iter()
            .filter(|(_, verified, _)| !verified)
            .map(|(_, _, given)| given)
            .collect();
        if outside.is_empty() {
            Ok(())
        } else {
            Err(format!(
                "--verified-fragment: the soundness proof does not cover {}. Drop these options, \
                 or drop --verified-fragment (see VERIFICATION_PLAN.md).",
                outside.join(", ")
            ))
        }
    }
}

/// Propositional search engine behind the IPASIR-UP propagator
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum SatBackend {
    /// Sunstone (CDCL, verified in Verus), the default
    Sunstone,
    /// CaDiCaL (CDCL; needs the `cadical` feature)
    #[cfg(feature = "cadical")]
    Cadical,
    /// Minisat-UP (needs the `minisat` feature)
    Minisat,
}

impl SatBackend {
    /// Whether the backend's `unsat` is in the verified claim.
    fn is_verified(self) -> bool {
        match self {
            SatBackend::Sunstone => true,
            #[cfg(feature = "cadical")]
            SatBackend::Cadical => true,
            SatBackend::Minisat => false,
        }
    }
}

impl std::fmt::Display for SatBackend {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            #[cfg(feature = "cadical")]
            SatBackend::Cadical => write!(f, "cadical"),
            SatBackend::Minisat => write!(f, "minisat"),
            SatBackend::Sunstone => write!(f, "sunstone"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::CommandFactory;

    /// The options `--verified-fragment` leaves free: the input file, the flag itself, output
    /// and the timeout (see `Args::search_options`).
    const UNCONSTRAINED: [&str; 8] = [
        "smt_file",
        "verified_fragment",
        "debug",
        "stats",
        "proof",
        "partial_proof",
        "trail_out",
        "timeout",
    ];

    fn parse(args: &[&str]) -> Args {
        let mut argv = vec!["sundance-smt", "input.smt2"];
        argv.extend_from_slice(args);
        Args::try_parse_from(argv).expect("arguments should parse")
    }

    fn check(args: &[&str]) -> Result<(), String> {
        parse(args).reject_outside_verified_configuration()
    }

    /// Every option is either checked by `search_options` or deliberately left free, so a new
    /// option cannot slip past `--verified-fragment` unclassified.
    #[test]
    fn every_option_is_classified() {
        let args = parse(&[]);
        let mut classified: Vec<&str> = args.search_options().iter().map(|o| o.0).collect();
        classified.extend(UNCONSTRAINED);
        classified.sort_unstable();
        let mut declared: Vec<String> = Args::command()
            .get_arguments()
            .map(|a| a.get_id().to_string())
            .filter(|id| id != "help" && id != "version")
            .collect();
        declared.sort_unstable();
        assert_eq!(declared, classified);
    }

    /// The defaults are the verified configuration (in the build without Z3, whose default
    /// backend is `internalincremental`).
    #[cfg(not(feature = "z3-solver"))]
    #[test]
    fn defaults_are_verified() {
        assert!(parse(&[]).search_options().iter().all(|o| o.1));
        assert_eq!(check(&["--verified-fragment"]), Ok(()));
    }

    #[cfg(feature = "cadical")]
    #[test]
    fn accepts_defaults_given_explicitly() {
        let explicit = [
            "--verified-fragment",
            "--arithmetic",
            "internalincremental",
            "--sat-backend",
            "cadical",
            "--lazy-dt",
            "--eager-qi",
            "0",
            "--elevate",
            "3",
            "--batch-cap",
            "85",
            "--max-arith-conflicts-per-round",
            "18446744073709551615",
        ];
        assert_eq!(check(&explicit), Ok(()));
    }

    #[test]
    fn unconstrained_options_are_observational() {
        let observational = [
            "--verified-fragment",
            "--arithmetic",
            "internalincremental",
            "--debug",
            "5",
            "--stats",
            "--timeout",
            "10",
            "--proof",
            "out.edrat",
            "--trail-out",
            "trail.txt",
        ];
        assert_eq!(check(&observational), Ok(()));
        let partial = [
            "--verified-fragment",
            "--arithmetic",
            "internalincremental",
            "--partial-proof",
            "out.edrat",
        ];
        assert_eq!(check(&partial), Ok(()));
    }

    #[cfg(feature = "cadical")]
    #[test]
    fn rejects_each_search_option() {
        let cases: [(&[&str], &str); 11] = [
            (&["--arithmetic", "internal"], "--arithmetic internal"),
            (&["--arithmetic", "none"], "--arithmetic none"),
            (&["--sat-backend", "minisat"], "--sat-backend minisat"),
            (&["--ddsmt"], "--ddsmt"),
            (&["--eager-qi", "5"], "--eager-qi 5"),
            (&["--eager-qi", "-1"], "--eager-qi -1"),
            (&["--eager-skolem"], "--eager-skolem"),
            (&["--infer-triggers"], "--infer-triggers"),
            (&["--elevate", "0"], "--elevate 0"),
            (&["--batch-cap", "0"], "--batch-cap 0"),
            (
                &["--max-arith-conflicts-per-round", "1"],
                "--max-arith-conflicts-per-round 1",
            ),
        ];
        for (extra, shown) in cases {
            let mut argv = vec!["--verified-fragment"];
            if !extra.contains(&"--arithmetic") {
                // The verified backend, also in a build with Z3, whose default differs.
                argv.extend(["--arithmetic", "internalincremental"]);
            }
            argv.extend_from_slice(extra);
            let err = check(&argv).expect_err("a non-default search option must be rejected");
            assert!(err.contains(shown), "{err:?} should mention {shown:?}");
            // Without --verified-fragment, the same options are accepted.
            assert_eq!(check(&argv[1..]), Ok(()));
        }
    }

    #[test]
    fn rejects_lazy_dt_false() {
        // Clap gives `--lazy-dt` no value and no negated form (S11) ...
        assert!(Args::try_parse_from(["sundance-smt", "input.smt2", "--lazy-dt=false"]).is_err());
        // ... and the check would catch it if it could be set.
        let mut args = parse(&["--verified-fragment", "--arithmetic", "internalincremental"]);
        args.lazy_dt = false;
        let err = args.reject_outside_verified_configuration().unwrap_err();
        assert!(err.contains("--lazy-dt false"), "{err:?}");
    }

    /// Sunstone's `unsat` comes from the verified driver, so `--verified-fragment` accepts it.
    #[test]
    fn accepts_sunstone_backend() {
        let argv = [
            "--verified-fragment",
            "--arithmetic",
            "internalincremental",
            "--sat-backend",
            "sunstone",
        ];
        assert_eq!(check(&argv), Ok(()));
        assert_eq!(check(&argv[1..]), Ok(()));
    }

    /// MiniSat's `unsat` is outside the verified claim.
    #[test]
    fn rejects_minisat_backend() {
        let argv = [
            "--verified-fragment",
            "--arithmetic",
            "internalincremental",
            "--sat-backend",
            "minisat",
        ];
        let err = check(&argv).expect_err("MiniSat must be rejected");
        assert!(err.contains("--sat-backend minisat"), "{err:?}");
        assert_eq!(check(&argv[1..]), Ok(()));
    }

    #[test]
    fn lists_every_violation() {
        let err = check(&[
            "--verified-fragment",
            "--arithmetic",
            "none",
            "--ddsmt",
            "--eager-skolem",
        ])
        .unwrap_err();
        for shown in ["--arithmetic none", "--ddsmt", "--eager-skolem"] {
            assert!(err.contains(shown), "{err:?} should mention {shown:?}");
        }
    }
}
