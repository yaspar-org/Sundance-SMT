// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Up-front rejection of inputs Sundance cannot reason about.
//!
//! Any operator that `SolverState::extract_op` does not recognise is registered in the egraph as an
//! ordinary application (`Op::App`), so it is only constrained by congruence closure. For a theory
//! operator, that is unsound. Rather than answer incorrectly, we reject the input with an error
//! naming the theory and the offending term.
//!
//! The same applies to non-linear multiplication, which the arithmetic frontend cannot translate.
//! Rejecting it before the search rather than mid-solve matters: by the time
//! `extract_linear_expression` runs we are inside a CaDiCaL external-propagator callback, and cxx
//! turns any panic crossing that FFI boundary into `abort()`, a SIGABRT and a core dump instead of
//! an error message. Unlike the sort check, that one runs a little later (after let and `define-fun`
//! inlining) and is necessarily incomplete; see [`NonlinearityCheck`].
//!
//! These checks also delimit the fragment covered by the Verus soundness proof
//! (`VERIFICATION_PLAN.md`, "Trusted assumptions"): the proof assumes, without verifying this
//! module, that every input reaching the solver lies in that fragment. `Real` and `match` are
//! rejected for that reason. [`reject_outside_verified_fragment`] adds the restrictions that only
//! the verified configuration (`--verified-fragment`) imposes.

use crate::utils::{FastDeterministicHashMap, FastDeterministicHashSet};
use yaspar_ir::ast::alg::Constant;
use yaspar_ir::ast::{ATerm, Command, Context, FetchSort, Repr, Term, alg};
use yaspar_ir::statics::{ABS, ADD, GE, GT, IDIV, INT, LE, LT, MOD, MUL, SUB};
use yaspar_ir::statics::{ARRAY, BITVEC, REAL, REGLAN, SET, STRING};

/// The `Int` operators that Sundance, and the view of the soundness proof (`verified/view.rs`,
/// `arith_op`), recognise by name.
const INT_OPERATORS: [&str; 10] = [ADD, SUB, MUL, IDIV, MOD, ABS, LE, LT, GE, GT];

/// Reject declarations that reuse the name of the sort `Int` or of an `Int` operator.
///
/// Sundance recognises integer arithmetic by name: a sort named `Int` is the integers, and an
/// application of `<` is integer comparison, whatever its arguments. So does the view of the
/// soundness proof, which relies on these names not being redefined ("Trusted assumptions" in
/// `VERIFICATION_PLAN.md`, T-Y7). With the `Ints` theory in the logic, yaspar rejects such a
/// declaration itself ("already defined"). Without it (`QF_UF`, `QF_BV`, `QF_UFLRA`, ...) the
/// names are free, and `(declare-fun < (U U) Bool)` would be solved as integer `<`, which makes
/// the satisfiable `(< a b)`, `(< b a)` `unsat`. Runs in every configuration.
pub fn reject_reserved_names(commands: &[Command]) -> Result<(), String> {
    fn reserved(name: &str, kind: &str, is_sort: bool) -> Result<(), String> {
        let taken = if is_sort {
            name == INT
        } else {
            INT_OPERATORS.contains(&name)
        };
        if taken {
            return Err(format!(
                "the {kind} `{name}` is declared, but Sundance reads `{name}` as integer \
                 arithmetic; use another name, or a logic with the Ints theory."
            ));
        }
        Ok(())
    }
    fn datatype<So>(
        name: &str,
        dec: &alg::DatatypeDec<yaspar_ir::ast::Str, So>,
    ) -> Result<(), String> {
        reserved(name, "datatype", true)?;
        for param in &dec.params {
            reserved(param.as_str(), "sort parameter", true)?;
        }
        for ctor in &dec.constructors {
            reserved(ctor.ctor.as_str(), "constructor", false)?;
            for sel in &ctor.args {
                reserved(sel.0.as_str(), "selector", false)?;
            }
        }
        Ok(())
    }
    fn function<So, T>(def: &alg::FunctionDef<yaspar_ir::ast::Str, So, T>) -> Result<(), String> {
        reserved(def.name.as_str(), "function", false)?;
        for param in &def.sort_params {
            reserved(param.as_str(), "sort parameter", true)?;
        }
        Ok(())
    }
    for command in commands {
        match command.repr() {
            alg::Command::DeclareSort(name, _) => reserved(name.as_str(), "sort", true)?,
            alg::Command::DefineSort(name, params, _) => {
                reserved(name.as_str(), "sort", true)?;
                for param in params {
                    reserved(param.as_str(), "sort parameter", true)?;
                }
            }
            alg::Command::DeclareDatatype(name, dec) => datatype(name.as_str(), dec)?,
            alg::Command::DeclareDatatypes(defs) => {
                for def in defs {
                    datatype(def.name.as_str(), &def.dec)?;
                }
            }
            alg::Command::DeclareConst(name, _)
            | alg::Command::DeclareFun(name, _, _)
            | alg::Command::DefineConst(name, _, _) => reserved(name.as_str(), "function", false)?,
            alg::Command::DefineFun(def) | alg::Command::DefineFunRec(def) => function(def)?,
            alg::Command::DefineFunsRec(defs) => {
                for def in defs {
                    function(def)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// The theory name for a sort Sundance has no decision procedure for, or `None` if the sort is
/// supported.
fn unsupported_theory(sort_name: &str) -> Option<&'static str> {
    match sort_name {
        BITVEC => Some("fixed-size bitvectors"),
        STRING => Some("strings"),
        REGLAN => Some("regular expressions"),
        ARRAY => Some("arrays"),
        SET => Some("sets"),
        // The arithmetic backends only handle `Int` (see `register_arithmetic_and_quantifier`).
        REAL => Some("real arithmetic"),
        _ => None,
    }
}

/// Reject `assertions` if any subterm belongs to an unsupported theory.
///
/// Detection is by sort rather than by operator.
///
/// Call this as early as possible: it wants the raw typechecked assertions, before let-elimination,
/// NNF, or any egraph registration, so detecting an unsupported input costs little beyond parsing.
/// `sub_terms` descends into let bindings and quantifier bodies, so nothing has to be expanded
/// first for the walk to be complete.
pub fn reject_unsupported_theories(
    assertions: &[Term],
    context: &mut Context,
) -> Result<(), String> {
    let mut stack: Vec<&Term> = assertions.iter().collect();
    // Terms are hash-consed, so subterms are shared within and across assertions. Memoizing on
    // uid keeps the walk linear in the number of distinct subterms.
    let mut seen = FastDeterministicHashSet::default();

    while let Some(term) = stack.pop() {
        if !seen.insert(term.uid()) {
            continue;
        }

        let sort = term.get_sort(context);
        if let Some(theory) = unsupported_theory(sort.sort_name().as_str()) {
            return Err(format!(
                "unsupported theory: {theory}. The term `{term}` has sort `{sort}`, \
                 and Sundance has no decision procedure for this theory."
            ));
        }

        // `match` is not supported by the egraph (`SolverState::extract_op`), and is outside the
        // fragment of the soundness proof.
        if let ATerm::Matching(..) = term.repr() {
            return Err(format!("match expressions are not supported: `{term}`."));
        }

        stack.extend(term.repr().sub_terms());
    }

    Ok(())
}

/// Reject inputs that Sundance supports but that lie outside the fragment covered by the Verus
/// soundness proof. Only called under `--verified-fragment`.
///
/// Currently this rejects parametric (`par`) datatypes and uninterpreted sorts with parameters
/// (`declare-sort S n` with `n > 0`): the proof's view keys sorts and datatype symbols by name
/// only, so it cannot tell apart, e.g., `head` on `(List Int)` and on `(List Bool)`, or
/// `(S Int)` and `(S Bool)`.
pub fn reject_outside_verified_fragment(commands: &[Command]) -> Result<(), String> {
    for command in commands {
        let parametric = match command.repr() {
            alg::Command::DeclareDatatype(name, dec) => {
                (!dec.params.is_empty()).then(|| name.to_string())
            }
            alg::Command::DeclareDatatypes(defs) => defs
                .iter()
                .find(|def| !def.dec.params.is_empty())
                .map(|def| def.name.to_string()),
            alg::Command::DeclareSort(name, arity) if *arity > 0 => Some(name.to_string()),
            _ => None,
        };
        if let Some(name) = parametric {
            return Err(format!(
                "parametric sort `{name}` is outside the verified fragment \
                 (--verified-fragment)."
            ));
        }
    }
    Ok(())
}

/// Reject recursive function definitions (`define-fun-rec`, `define-funs-rec`).
///
/// Sundance does not support them. `define-fun` bodies are inlined before solving, but recursive
/// ones cannot be, so their functions would reach the solver as uninterpreted functions, with
/// their definitions dropped: `(define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (f (- x 1))))`
/// with `(assert (= (f 3) 1))` was `sat`. They would also be symbols that the signature of the
/// soundness proof does not declare ("Trusted assumptions" in `VERIFICATION_PLAN.md`, T-F1 and
/// T-Y6). Runs in every configuration.
pub fn reject_recursive_definitions(commands: &[Command]) -> Result<(), String> {
    for command in commands {
        let recursive = match command.repr() {
            alg::Command::DefineFunRec(def) => Some(def.name.to_string()),
            alg::Command::DefineFunsRec(defs) => defs.first().map(|def| def.name.to_string()),
            _ => None,
        };
        if let Some(name) = recursive {
            return Err(format!(
                "recursive function definitions are not supported: `{name}` is defined with \
                 `define-fun-rec` or `define-funs-rec`."
            ));
        }
    }
    Ok(())
}

/// Reject scripts that are not one non-incremental query.
///
/// Sundance answers one question: whether all the script's assertions hold together. That is the
/// script's meaning only if every `assert` is still in scope at the (first) `check-sat`, and that
/// `check-sat` asks about the assertions alone. So this rejects the commands that change the
/// assertion stack or add assumptions (`push`, `pop`, `reset`, `reset-assertions`,
/// `check-sat-assuming`) and any `assert` after a `check-sat` or `exit`. Without it,
/// `(push 1) (assert p) (assert (not p)) (pop 1) (check-sat)` was `unsat` and
/// `(assert p) (check-sat-assuming ((not p)))` was `sat`. The soundness proof is about the
/// conjunction of every `assert` ("Trusted assumptions" in `VERIFICATION_PLAN.md`, T-F2), so it
/// relies on this check. Runs in every configuration.
pub fn reject_incremental_commands(commands: &[Command]) -> Result<(), String> {
    let mut asked: Option<&str> = None;
    for command in commands {
        let unsupported = match command.repr() {
            alg::Command::Push(_) => "push",
            alg::Command::Pop(_) => "pop",
            alg::Command::Reset => "reset",
            alg::Command::ResetAssertions => "reset-assertions",
            alg::Command::CheckSatAssuming(_) => "check-sat-assuming",
            alg::Command::CheckSat => {
                asked.get_or_insert("check-sat");
                continue;
            }
            alg::Command::Exit => {
                asked.get_or_insert("exit");
                continue;
            }
            alg::Command::Assert(_) => match asked {
                Some(first) => {
                    return Err(format!(
                        "an `assert` after `({first})` is not supported: Sundance answers one \
                         query, about all the assertions of the script."
                    ));
                }
                None => continue,
            },
            _ => continue,
        };
        return Err(format!(
            "`({unsupported})` is not supported: Sundance answers one non-incremental query, \
             about all the assertions of the script."
        ));
    }
    Ok(())
}

/// Rejects *ground* non-linear multiplication, one term at a time.
///
/// [`Self::check`] rejects any `*` with two or more factors that do not fold to a constant. That is
/// precisely the condition under which `extract_linear_expression` panics.
///
/// **A product mentioning a bound variable is exempt**, even when it looks non-linear. The Verus
/// prelude asserts `(forall ((x Int) (y Int)) (! (= (Mul x y) (* x y)) :pattern ((Mul x y))))`, and
/// `(* x y)` is never handed to the arithmetic frontend as written, only its instantiations
/// are. Rejecting on the body would reject essentially every Verus input.
///
/// The cost of that exemption is that this check is *not* complete: an instantiation can still
/// produce a genuinely non-linear ground product at solve time, and that still reaches the `panic!`
/// in `extract_linear_expression`.
///
/// Because of the exemption, the check has to run on the assertions the arithmetic frontend will
/// actually see, i.e. *after* let-elimination and global substitution — inlining a `let` or a
/// `define-fun` can turn an exempt product into a ground non-linear one, as in
/// `(let ((y x)) (* x y))`. `main` therefore drives it per assertion inside the preprocessing loop.
/// Sharing one instance across those calls also shares the memo tables below.
///
/// Terms are hash-consed, so a subterm reached along several paths is the same allocation. Keying
/// the tables on `Term::uid` keeps the whole check linear in the number of distinct subterms, rather
/// than quadratic in the nesting depth of products.
#[derive(Default)]
pub struct NonlinearityCheck {
    /// Terms whose subtree [`Self::check`] has already walked.
    walked: FastDeterministicHashSet<u64>,
    /// Memoized [`Self::folds_to_constant`].
    folds: FastDeterministicHashMap<u64, bool>,
    /// Memoized [`Self::contains_bound_variable`].
    bound: FastDeterministicHashMap<u64, bool>,
}

impl NonlinearityCheck {
    /// Does `term` fold to a numeric constant, in exactly the sense
    /// `extract_linear_expression` folds one?
    ///
    /// Deliberately narrow, and kept in step with the `ATerm::Constant` and `App` arms of
    /// `extract_linear_expression` (`arithmetic/lp.rs`):
    ///
    /// * only `Constant::Numeral` counts -- a `Decimal` makes that function panic rather than fold
    /// * only `+`, `-` and `*` fold. `div` and `mod` become `Coefficient::Div`/`Mod` keys and `abs`
    ///   and `/` fall through to the uninterpreted arm, so all four behave like variables even when
    ///   applied to numerals
    /// * everything else (variables, `ite`, uninterpreted applications, annotated terms) becomes its
    ///   own variable
    fn folds_to_constant(&mut self, term: &Term) -> bool {
        if let Some(&cached) = self.folds.get(&term.uid()) {
            return cached;
        }
        let folds = match term.repr() {
            ATerm::Constant(c, _) => matches!(c, Constant::Numeral(_)),
            ATerm::App(identifier, args, _) => {
                matches!(identifier.0.symbol.as_str(), "+" | "-" | "*")
                    && args.iter().all(|arg| self.folds_to_constant(arg))
            }
            _ => false,
        };
        self.folds.insert(term.uid(), folds);
        folds
    }

    /// Does `term` mention a variable bound by an enclosing quantifier, `let`, or `match` arm?
    ///
    /// Such a term is not what the arithmetic frontend will eventually see: quantifier
    /// instantiation substitutes for the bound variable first, and the result is often linear even
    /// when the body is not. See [`NonlinearityCheck`] for why that forces us to defer.
    fn contains_bound_variable(&mut self, term: &Term) -> bool {
        if let Some(&cached) = self.bound.get(&term.uid()) {
            return cached;
        }
        let bound = matches!(term.repr(), ATerm::Local(_))
            || term
                .repr()
                .sub_terms()
                .any(|sub| self.contains_bound_variable(sub));
        self.bound.insert(term.uid(), bound);
        bound
    }

    /// Reject `assertion` if it contains a ground non-linear multiplication.
    pub fn check(&mut self, assertion: &Term) -> Result<(), String> {
        let mut stack: Vec<&Term> = vec![assertion];

        while let Some(term) = stack.pop() {
            if !self.walked.insert(term.uid()) {
                continue;
            }

            if let ATerm::App(identifier, args, _) = term.repr()
                && identifier.0.symbol.as_str() == "*"
                && args.iter().filter(|a| !self.folds_to_constant(a)).count() >= 2
                && !self.contains_bound_variable(term)
            {
                return Err(format!(
                    "non-linear multiplication is not supported: `{term}`."
                ));
            }

            stack.extend(term.repr().sub_terms());
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use yaspar_ir::ast::{GlobalSubst, LetElim, Typecheck, alg};
    use yaspar_ir::untyped::UntypedAst;

    /// Parse and typecheck `input`, returning its assertions along with the context.
    fn assertions_of(input: &str) -> (Vec<Term>, Context) {
        let commands = UntypedAst.parse_script_str(input).expect("parse failed");
        let mut context = Context::new();
        let typed = commands.type_check(&mut context).expect("typecheck failed");
        let assertions: Vec<Term> = typed
            .iter()
            .filter_map(|c| match c.repr() {
                alg::Command::Assert(t) => Some(t.clone()),
                _ => None,
            })
            .collect();
        (assertions, context)
    }

    /// Parse and typecheck `input`, then run the theory check over its assertions.
    fn check(input: &str) -> Result<(), String> {
        let (assertions, mut context) = assertions_of(input);
        reject_unsupported_theories(&assertions, &mut context)
    }

    /// Parse and typecheck `input`, then run the non-linearity check over its raw assertions.
    fn check_linear(input: &str) -> Result<(), String> {
        let (assertions, _context) = assertions_of(input);
        let mut check = NonlinearityCheck::default();
        assertions.iter().try_for_each(|a| check.check(a))
    }

    /// Like [`check_linear`], but eliminating lets and inlining global definitions first, as `main`
    /// does. Only this order catches products that inlining creates.
    fn check_linear_expanded(input: &str) -> Result<(), String> {
        let (assertions, mut context) = assertions_of(input);
        let let_free: Vec<Term> = assertions
            .iter()
            .map(|a| a.let_elim(&mut context))
            .collect();
        let mut check = NonlinearityCheck::default();
        let_free
            .gsubst_all(&mut context)
            .iter()
            .try_for_each(|t| check.check(t))
    }

    /// Wrap `term` in a minimal script declaring `x`, `y`, `z` so the cases below stay readable.
    fn with_int_vars(term: &str) -> String {
        format!(
            "(declare-const x Int)\n(declare-const y Int)\n(declare-const z Int)\n\
             (assert (= {term} 0))\n(check-sat)\n"
        )
    }

    #[test]
    fn rejects_real_arithmetic() {
        let input = "(declare-const r Real)\n(assert (> r 0.5))\n(check-sat)\n";
        let err = check(input).expect_err("Real should be rejected");
        assert!(err.contains("real arithmetic"), "{err}");
    }

    #[test]
    fn rejects_match() {
        let input = "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))\n\
                     (declare-const l L)\n\
                     (assert (= 0 (match l ((nil 0) ((cons h t) h)))))\n(check-sat)\n";
        let err = check(input).expect_err("match should be rejected");
        assert!(err.contains("match"), "{err}");
    }

    /// Parse and typecheck `input`, then run the verified-fragment check on its commands.
    fn check_verified_fragment(input: &str) -> Result<(), String> {
        let commands = UntypedAst.parse_script_str(input).expect("parse failed");
        let mut context = Context::new();
        let typed = commands.type_check(&mut context).expect("typecheck failed");
        reject_outside_verified_fragment(&typed)
    }

    #[test]
    fn verified_fragment_rejects_parametric_datatypes() {
        let par = "(declare-datatypes ((List 1)) ((par (T) ((Nil) (Cons (head T) (tail (List T)))))))\n\
                   (check-sat)\n";
        let err = check_verified_fragment(par).expect_err("par should be rejected");
        assert!(err.contains("List"), "{err}");
        let single = "(declare-datatype Opt (par (T) ((None) (Some (val T)))))\n(check-sat)\n";
        assert!(check_verified_fragment(single).is_err());
        let mono = "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))\n(check-sat)\n";
        assert!(check_verified_fragment(mono).is_ok());
        let sort1 = "(declare-sort S 1)\n(check-sat)\n";
        assert!(check_verified_fragment(sort1).is_err());
        let sort0 = "(declare-sort S 0)\n(check-sat)\n";
        assert!(check_verified_fragment(sort0).is_ok());
    }

    /// Parse and typecheck `input`, then run the recursive-definition check on its commands.
    fn check_recursive(input: &str) -> Result<(), String> {
        let commands = UntypedAst.parse_script_str(input).expect("parse failed");
        let mut context = Context::new();
        let typed = commands.type_check(&mut context).expect("typecheck failed");
        reject_recursive_definitions(&typed)
    }

    /// `define-fun-rec` is not unfolded, so `f` would be an uninterpreted function: the script
    /// below is unsat (`(f 3)` is 0), but was answered `sat`.
    #[test]
    fn rejects_recursive_definitions() {
        let rec = "(set-logic ALL)\n\
                   (define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (f (- x 1))))\n\
                   (assert (= (f 3) 1))\n(check-sat)\n";
        let err = check_recursive(rec).expect_err("define-fun-rec should be rejected");
        assert!(err.contains("`f`"), "{err}");
        let mutual = "(set-logic ALL)\n\
                      (define-funs-rec ((ev ((n Int)) Bool) (od ((n Int)) Bool))\n\
                      ((ite (<= n 0) true (od (- n 1))) (ite (<= n 0) false (ev (- n 1)))))\n\
                      (check-sat)\n";
        let err = check_recursive(mutual).expect_err("define-funs-rec should be rejected");
        assert!(err.contains("`ev`"), "{err}");
        let inlined = "(set-logic ALL)\n(define-fun g ((x Int)) Int (+ x 1))\n\
                       (define-const c Int 3)\n(assert (= (g c) 4))\n(check-sat)\n";
        assert!(check_recursive(inlined).is_ok());
    }

    /// Parse and typecheck `input`, then run the reserved-name check on its commands.
    fn check_reserved_names(input: &str) -> Result<(), String> {
        let commands = UntypedAst.parse_script_str(input).expect("parse failed");
        let mut context = Context::new();
        let typed = commands.type_check(&mut context).expect("typecheck failed");
        reject_reserved_names(&typed)
    }

    /// Without the Ints theory the arithmetic names are free in yaspar, and must be rejected.
    #[test]
    fn rejects_redeclared_int_names() {
        // `QF_UFLRA` defines `<` and `+` (for `Real`), but not `div`, `mod`, `abs` or `Int`.
        for (decl, logics) in [
            ("(declare-fun < (U U) Bool)", &["QF_UF", "QF_BV"][..]),
            ("(declare-fun |<| (U U) Bool)", &["QF_UF", "QF_BV"]),
            ("(declare-fun + (U U) U)", &["QF_UF", "QF_BV"]),
            ("(declare-fun abs (U) U)", &["QF_UF", "QF_BV", "QF_UFLRA"]),
            ("(declare-const div U)", &["QF_UF", "QF_BV", "QF_UFLRA"]),
            (
                "(define-fun mod ((x U)) U x)",
                &["QF_UF", "QF_BV", "QF_UFLRA"],
            ),
            ("(declare-sort Int 0)", &["QF_UF", "QF_BV", "QF_UFLRA"]),
            ("(define-sort Int () U)", &["QF_UF", "QF_BV", "QF_UFLRA"]),
        ] {
            for logic in logics {
                let input =
                    format!("(set-logic {logic})\n(declare-sort U 0)\n{decl}\n(check-sat)\n");
                let err = check_reserved_names(&input)
                    .expect_err(&format!("`{decl}` should be rejected in {logic}"));
                assert!(err.contains("integer arithmetic"), "{err}");
            }
        }
    }

    #[test]
    fn accepts_other_names() {
        let input = "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-fun lt (U U) Bool)\n\
                     (declare-const a U)\n(assert (lt a a))\n(check-sat)\n";
        assert!(check_reserved_names(input).is_ok());
        let ints = "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))\n\
                    (declare-fun f (Int) Int)\n(assert (< (f 0) 1))\n(check-sat)\n";
        assert!(check_reserved_names(ints).is_ok());
    }

    #[test]
    fn accepts_linear_products() {
        // Each of these has at most one non-constant factor once constants are folded.
        for term in [
            "x",
            "(* 2 x)",
            "(* x 2)",
            "(* 2 3 x)",
            "(* x (* 2 3))",
            "(* (- 3 5) x)",
            "(* (+ x 1) 2)",
            "(* (* x 2) 3)",
            "(* 0 x)",
        ] {
            let result = check_linear(&with_int_vars(term));
            assert!(result.is_ok(), "unexpected rejection of {term}: {result:?}");
        }
    }

    #[test]
    fn rejects_nonlinear_products() {
        for term in [
            "(* x y)",
            "(* x x)",
            "(* 2 x y)",
            "(* x y z)",
            "(* (+ x 1) y)",
            "(* (* x 2) y)",
            // div/mod never fold, so they act as variables here.
            "(* (div 6 2) x)",
        ] {
            let result = check_linear(&with_int_vars(term));
            let msg = result.expect_err(&format!("{term} should be rejected"));
            assert!(msg.contains("non-linear multiplication"), "{msg}");
        }
    }

    /// A non-linear product nested inside an otherwise linear one is still caught, since the walk
    /// visits every subterm.
    #[test]
    fn rejects_nonlinear_product_nested_under_linear_one() {
        let result = check_linear(&with_int_vars("(* 2 (* x y))"));
        assert!(
            result.is_err(),
            "nested non-linear product should be rejected"
        );
    }

    /// A ground non-linear product is caught even when it sits inside a binder's scope, as long as
    /// it does not itself mention the bound variable.
    #[test]
    fn rejects_ground_nonlinear_product_inside_binder_scope() {
        let under_let = check_linear(
            r#"
(declare-const x Int)
(assert (let ((y (* x x))) (= y 4)))
(check-sat)
"#,
        );
        assert!(
            under_let.is_err(),
            "ground non-linear product under let should be rejected"
        );

        let under_forall = check_linear(
            r#"
(declare-const x Int)
(declare-const y Int)
(assert (forall ((z Int)) (> (* x y) z)))
(check-sat)
"#,
        );
        assert!(
            under_forall.is_err(),
            "ground non-linear product under forall should be rejected"
        );
    }

    /// A product over quantified variables is deferred, not rejected: instantiation substitutes for
    /// the bound variables first, and the result is usually linear. This is the Verus prelude's
    /// `prelude_mul` axiom, present in every Verus-generated file — rejecting it would reject the
    /// whole corpus.
    #[test]
    fn accepts_nonlinear_product_over_bound_variables() {
        let prelude_mul = r#"
(declare-fun Mul (Int Int) Int)
(assert (forall ((x Int) (y Int)) (! (= (Mul x y) (* x y)) :pattern ((Mul x y)))))
(check-sat)
"#;
        let result = check_linear(prelude_mul);
        assert!(result.is_ok(), "unexpected rejection: {result:?}");
        // Let-elimination does not touch a quantifier body, so the axiom is still accepted at the
        // point `main` actually checks it.
        let expanded = check_linear_expanded(prelude_mul);
        assert!(expanded.is_ok(), "unexpected rejection: {expanded:?}");
    }

    /// Only one factor needs to be bound for the product to be deferred.
    #[test]
    fn accepts_product_mixing_bound_and_free_variables() {
        let result = check_linear(
            r#"
(declare-const x Int)
(assert (forall ((y Int)) (= (* x y) 0)))
(check-sat)
"#,
        );
        assert!(result.is_ok(), "unexpected rejection: {result:?}");
    }

    /// Inlining a `let` can turn a product that mentions a bound variable — and so is exempt as
    /// written — into a ground non-linear one. Checking after let-elimination catches it.
    #[test]
    fn rejects_nonlinear_product_created_by_let_inlining() {
        let input = r#"
(declare-const x Int)
(assert (let ((y x)) (= (* x y) 0)))
(check-sat)
"#;
        assert!(
            check_linear(input).is_ok(),
            "`(* x y)` mentions a bound variable, so it is exempt before inlining"
        );
        let msg =
            check_linear_expanded(input).expect_err("should be rejected after let-elimination");
        assert!(msg.contains("non-linear multiplication"), "{msg}");
    }

    /// Likewise for a `define-fun` body: the product is not in any assertion until global
    /// substitution inlines it.
    #[test]
    fn rejects_nonlinear_product_created_by_define_fun_inlining() {
        let input = r#"
(declare-const x Int)
(define-fun square ((a Int)) Int (* a a))
(assert (= (square x) 4))
(check-sat)
"#;
        assert!(
            check_linear(input).is_ok(),
            "the product lives in the definition, not the assertion, before inlining"
        );
        let msg =
            check_linear_expanded(input).expect_err("should be rejected after global substitution");
        assert!(msg.contains("non-linear multiplication"), "{msg}");
    }

    #[test]
    fn accepts_arithmetic_without_multiplication() {
        let result = check_linear(
            r#"
(declare-fun f (Int) Int)
(declare-const x Int)
(assert (= (f x) (+ x 1)))
(assert (> (div x 2) (mod x 3)))
(check-sat)
"#,
        );
        assert!(result.is_ok(), "unexpected rejection: {result:?}");
    }

    #[test]
    fn accepts_uf_and_arithmetic() {
        let result = check(
            r#"
(declare-fun f (Int) Int)
(declare-const x Int)
(assert (= (f x) (+ x 1)))
(check-sat)
"#,
        );
        assert!(result.is_ok(), "unexpected rejection: {result:?}");
    }

    #[test]
    fn rejects_bitvector_operator() {
        let result = check(
            r#"
(declare-const x (_ BitVec 8))
(assert (= (bvor x #b00000000) x))
(check-sat)
"#,
        );
        let msg = result.expect_err("bitvector input should be rejected");
        assert!(msg.contains("fixed-size bitvectors"), "{msg}");
        assert!(msg.contains("BitVec"), "{msg}");
    }

    /// `bvult` returns Bool, so the rejection has to come from its arguments.
    #[test]
    fn rejects_bitvector_predicate() {
        let result = check(
            r#"
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(assert (bvult x y))
(check-sat)
"#,
        );
        assert!(result.is_err(), "bitvector predicate should be rejected");
    }

    /// Bitvectors reachable only through a let binding are still caught.
    #[test]
    fn rejects_bitvector_under_let() {
        let result = check(
            r#"
(declare-const x (_ BitVec 4))
(assert (let ((y (bvnot x))) (= y x)))
(check-sat)
"#,
        );
        assert!(result.is_err(), "bitvector under let should be rejected");
    }

    /// A declared bitvector constant that no assertion mentions is harmless.
    #[test]
    fn accepts_unused_bitvector_declaration() {
        let result = check(
            r#"
(declare-const unused (_ BitVec 8))
(declare-const b Bool)
(assert (or b (not b)))
(check-sat)
"#,
        );
        assert!(result.is_ok(), "unexpected rejection: {result:?}");
    }

    /// Parse and typecheck `input`, then run the non-incremental check on its commands.
    fn check_incremental(input: &str) -> Result<(), String> {
        let commands = UntypedAst.parse_script_str(input).expect("parse failed");
        let mut context = Context::new();
        let typed = commands.type_check(&mut context).expect("typecheck failed");
        reject_incremental_commands(&typed)
    }

    /// Each of these scripts gave a wrong answer when every `assert` was solved at once. (A `pop`
    /// always follows a `push`, which yaspar checks, so the `push` is what is reported.)
    #[test]
    fn rejects_incremental_scripts() {
        let decl = "(set-logic QF_UF)\n(declare-const p Bool)\n";
        for (body, shown) in [
            (
                "(push 1)\n(assert (not p))\n(assert p)\n(pop 1)\n(check-sat)\n",
                "(push)",
            ),
            (
                "(assert (not p))\n(assert p)\n(reset-assertions)\n(check-sat)\n",
                "(reset-assertions)",
            ),
            ("(assert p)\n(reset)\n(check-sat)\n", "(reset)"),
            (
                "(assert p)\n(check-sat-assuming ((not p)))\n",
                "(check-sat-assuming)",
            ),
            (
                "(check-sat)\n(assert (not p))\n(assert p)\n",
                "after `(check-sat)`",
            ),
            (
                "(assert p)\n(check-sat)\n(assert (not p))\n(check-sat)\n",
                "after `(check-sat)`",
            ),
            ("(exit)\n(assert (not p))\n(assert p)\n", "after `(exit)`"),
        ] {
            let input = format!("{decl}{body}");
            let err = check_incremental(&input).expect_err(&format!("{body:?} should be rejected"));
            assert!(err.contains(shown), "{err:?} should mention {shown:?}");
        }
    }

    /// Declarations, definitions, queries and options around the one `check-sat` are fine, and
    /// so is a script without `check-sat`.
    #[test]
    fn accepts_one_query() {
        for body in [
            "(assert p)\n(check-sat)\n",
            "(assert p)\n(check-sat)\n(get-model)\n(check-sat)\n(exit)\n",
            "(set-option :produce-models true)\n(assert p)\n(check-sat)\n\
             (declare-const q Bool)\n(define-fun r () Bool q)\n(echo \"done\")\n",
            "(assert p)\n",
        ] {
            let input = format!("(set-logic QF_UF)\n(declare-const p Bool)\n{body}");
            assert_eq!(check_incremental(&input), Ok(()), "{body:?}");
        }
    }
}
