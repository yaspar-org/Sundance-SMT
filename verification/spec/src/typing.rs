// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Well-sortedness of spec terms (P0.3), and the lemma that a well-sorted term
//! evaluates to a value of its sort under a well-formed interpretation.
//!
//! `sort_of` mirrors `eval`: in particular, a symbol in `sig.dt.funs` is
//! treated as a datatype symbol even if it is also in `sig.funs`, just as
//! `eval_app` does. That way the lemma does not need `wf_sig`.
//!
//! Arity: `sort_of` does not check the arity of interpreted arithmetic
//! operators, because `eval_arith` returns an `Int` (or a `Bool` for
//! comparisons) whatever the number of arguments. Lemmas that depend on arity
//! (for example, that `abs` reads its only argument) must require it separately.
//! For reference, yaspar-ir's `Ints` signature (`ctx/init.rs`) is: `-` takes 1 or
//! more arguments; `+`, `*` and `div` take 2 or more; `mod` takes exactly 2; `abs`
//! takes 1; and the comparisons take 2 or more. Keeping arity out of
//! `well_sorted` makes the trusted "the view of a typechecked term is
//! well-sorted" axiom (P1.3) weaker, and therefore safer.

use crate::semantics::*;
use crate::syntax::*;
use vstd::prelude::*;

verus! {

/// Sorts of the quantifier-bound variables in scope.
pub type SortEnv = Map<Sym, Sort>;

pub open spec fn wf_sorts(sig: Sig, vars: Seq<(Sym, Sort)>) -> bool {
    forall|i: int| #![trigger vars[i]] 0 <= i < vars.len() ==> wf_sort(sig, vars[i].1)
}

/// The sort-level counterpart of `bind`: bind `vars[i] : sort_i` left to right,
/// so that a later duplicate wins.
pub open spec fn bind_sorts(senv: SortEnv, vars: Seq<(Sym, Sort)>) -> SortEnv
    decreases vars.len(),
{
    if vars.len() == 0 {
        senv
    } else {
        bind_sorts(senv.insert(vars[0].0, vars[0].1), vars.drop_first())
    }
}

/// `os` is exactly `ss`, where every entry is `Some`.
pub open spec fn sorts_are(os: Seq<Option<Sort>>, ss: Seq<Sort>) -> bool {
    &&& os.len() == ss.len()
    &&& forall|i: int| #![trigger os[i]] 0 <= i < os.len() ==> os[i] == Some(ss[i])
}

/// Every entry of `os` is `Some(s)`.
pub open spec fn all_sort(os: Seq<Option<Sort>>, s: Sort) -> bool {
    forall|i: int| #![trigger os[i]] 0 <= i < os.len() ==> os[i] == Some(s)
}

/// All entries are the same `Some(s)`. This holds vacuously when `os` is empty.
pub open spec fn same_sort(os: Seq<Option<Sort>>) -> bool {
    os.len() == 0 || (os[0] is Some && all_sort(os, os[0]->0))
}

pub open spec fn arith_ret(op: ArithOp) -> Sort {
    match op {
        ArithOp::Le => Sort::Bool,
        ArithOp::Lt => Sort::Bool,
        ArithOp::Ge => Sort::Bool,
        ArithOp::Gt => Sort::Bool,
        _ => Sort::Int,
    }
}

/// The result sort of applying the global symbol `f` to arguments of sorts `os`.
pub open spec fn app_sort(sig: Sig, f: Sym, os: Seq<Option<Sort>>) -> Option<Sort> {
    let dt = sig.dt;
    if dt.funs.contains_key(f) {
        match dt.funs[f] {
            DtFun::Ctor { dt: d, ctor } => if dt.dts.contains_key(d) && ctor < dt.dts[d].len()
                && sorts_are(os, dt.dts[d][ctor as int].fields) {
                Some(Sort::Datatype(d))
            } else {
                None
            },
            DtFun::Sel { dt: d, ctor, field } => if dt.dts.contains_key(d) && ctor
                < dt.dts[d].len() && field < dt.dts[d][ctor as int].fields.len() && sorts_are(
                os,
                seq![Sort::Datatype(d)],
            ) {
                Some(sel_sort(dt, d, ctor, field))
            } else {
                None
            },
            DtFun::Test { dt: d, ctor } => if dt.dts.contains_key(d) && ctor < dt.dts[d].len()
                && sorts_are(os, seq![Sort::Datatype(d)]) {
                Some(Sort::Bool)
            } else {
                None
            },
        }
    } else if sig.funs.contains_key(f) && sorts_are(os, sig.funs[f].args) {
        Some(sig.funs[f].ret)
    } else {
        None
    }
}

/// The sort of `t` under `senv`, or `None` if `t` is ill-sorted.
pub open spec fn sort_of(sig: Sig, senv: SortEnv, t: Term) -> Option<Sort>
    decreases t,
{
    match t {
        Term::BoolLit(_) => Some(Sort::Bool),
        Term::IntLit(_) => Some(Sort::Int),
        Term::Var(x) => if senv.contains_key(x) {
            Some(senv[x])
        } else {
            None
        },
        Term::App(f, args) => app_sort(sig, f, sort_seq(sig, senv, args, args.len() as int)),
        Term::Arith(op, args) => if all_sort(
            sort_seq(sig, senv, args, args.len() as int),
            Sort::Int,
        ) {
            Some(arith_ret(op))
        } else {
            None
        },
        Term::Eq(a, b) => if sort_of(sig, senv, *a) is Some && sort_of(sig, senv, *a) == sort_of(
            sig,
            senv,
            *b,
        ) {
            Some(Sort::Bool)
        } else {
            None
        },
        Term::Distinct(args) => if same_sort(sort_seq(sig, senv, args, args.len() as int)) {
            Some(Sort::Bool)
        } else {
            None
        },
        Term::Not(a) => if sort_of(sig, senv, *a) == Some(Sort::Bool) {
            Some(Sort::Bool)
        } else {
            None
        },
        Term::And(args) => if all_sort(sort_seq(sig, senv, args, args.len() as int), Sort::Bool) {
            Some(Sort::Bool)
        } else {
            None
        },
        Term::Or(args) => if all_sort(sort_seq(sig, senv, args, args.len() as int), Sort::Bool) {
            Some(Sort::Bool)
        } else {
            None
        },
        Term::Xor(args) => if all_sort(sort_seq(sig, senv, args, args.len() as int), Sort::Bool) {
            Some(Sort::Bool)
        } else {
            None
        },
        Term::Implies(hs, c) => if all_sort(sort_seq(sig, senv, hs, hs.len() as int), Sort::Bool)
            && sort_of(sig, senv, *c) == Some(Sort::Bool) {
            Some(Sort::Bool)
        } else {
            None
        },
        Term::Ite(c, a, b) => if sort_of(sig, senv, *c) == Some(Sort::Bool) && sort_of(
            sig,
            senv,
            *a,
        ) is Some && sort_of(sig, senv, *a) == sort_of(sig, senv, *b) {
            sort_of(sig, senv, *a)
        } else {
            None
        },
        Term::Forall(vars, body) => if wf_sorts(sig, vars) && sort_of(
            sig,
            bind_sorts(senv, vars),
            *body,
        ) == Some(Sort::Bool) {
            Some(Sort::Bool)
        } else {
            None
        },
        Term::Exists(vars, body) => if wf_sorts(sig, vars) && sort_of(
            sig,
            bind_sorts(senv, vars),
            *body,
        ) == Some(Sort::Bool) {
            Some(Sort::Bool)
        } else {
            None
        },
    }
}

/// Sorts of the first `n` terms of `ts` (mirrors `eval_seq`).
pub open spec fn sort_seq(sig: Sig, senv: SortEnv, ts: Seq<Term>, n: int) -> Seq<Option<Sort>>
    decreases ts, n,
{
    if n <= 0 || n > ts.len() {
        Seq::empty()
    } else {
        sort_seq(sig, senv, ts, n - 1).push(sort_of(sig, senv, ts[n - 1]))
    }
}

/// `t` is well-sorted with sort `s` under `senv`.
pub open spec fn well_sorted(sig: Sig, senv: SortEnv, t: Term, s: Sort) -> bool {
    sort_of(sig, senv, t) == Some(s)
}

/// A closed, well-sorted formula.
pub open spec fn wf_formula(sig: Sig, t: Term) -> bool {
    well_sorted(sig, Map::empty(), t, Sort::Bool)
}

/// The value environment `env` respects the sort environment `senv`.
pub open spec fn env_sorted(dt: DtSig, I: Interp, env: Map<Sym, Value>, senv: SortEnv) -> bool {
    forall|x: Sym| #[trigger]
        senv.contains_key(x) ==> env.contains_key(x) && has_sort(dt, I, env[x], senv[x])
}

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

/// Indexing into `eval_seq`.
pub proof fn lemma_eval_seq_index(dt: DtSig, I: Interp, env: Map<Sym, Value>, ts: Seq<Term>, n: int)
    requires
        0 <= n <= ts.len(),
    ensures
        eval_seq(dt, I, env, ts, n).len() == n,
        forall|i: int| #![trigger eval_seq(dt, I, env, ts, n)[i]]
            0 <= i < n ==> eval_seq(dt, I, env, ts, n)[i] == eval(dt, I, env, ts[i]),
    decreases n,
{
    if n > 0 {
        lemma_eval_seq_index(dt, I, env, ts, n - 1);
    }
}

/// Indexing into `sort_seq`.
pub proof fn lemma_sort_seq_index(sig: Sig, senv: SortEnv, ts: Seq<Term>, n: int)
    requires
        0 <= n <= ts.len(),
    ensures
        sort_seq(sig, senv, ts, n).len() == n,
        forall|i: int| #![trigger sort_seq(sig, senv, ts, n)[i]]
            0 <= i < n ==> sort_seq(sig, senv, ts, n)[i] == sort_of(sig, senv, ts[i]),
    decreases n,
{
    if n > 0 {
        lemma_sort_seq_index(sig, senv, ts, n - 1);
    }
}

/// Binding values of the declared sorts preserves `env_sorted`. This is what the
/// quantifier cases of later lemmas (NNF, instantiation) need.
pub proof fn lemma_bind_env_sorted(
    dt: DtSig,
    I: Interp,
    env: Map<Sym, Value>,
    senv: SortEnv,
    vars: Seq<(Sym, Sort)>,
    vals: Seq<Value>,
)
    requires
        env_sorted(dt, I, env, senv),
        all_have_sort(dt, I, vals, sorts_of(vars)),
    ensures
        env_sorted(dt, I, bind(env, vars, vals), bind_sorts(senv, vars)),
    decreases vars.len(),
{
    if vars.len() > 0 {
        assert(sorts_of(vars).len() == vars.len());
        assert(vals.len() > 0);
        let env2 = env.insert(vars[0].0, vals[0]);
        let senv2 = senv.insert(vars[0].0, vars[0].1);
        assert(sorts_of(vars)[0] == vars[0].1);
        assert(has_sort(dt, I, vals[0], vars[0].1));
        assert(env_sorted(dt, I, env2, senv2)) by {
            assert forall|x: Sym| #[trigger] senv2.contains_key(x) implies env2.contains_key(x)
                && has_sort(dt, I, env2[x], senv2[x]) by {
                if x != vars[0].0 {
                    assert(senv.contains_key(x));
                }
            }
        }
        let vars2 = vars.drop_first();
        let vals2 = vals.drop_first();
        assert(all_have_sort(dt, I, vals2, sorts_of(vars2))) by {
            assert forall|i: int| #![trigger vals2[i]] 0 <= i < vals2.len() implies has_sort(
                dt,
                I,
                vals2[i],
                sorts_of(vars2)[i],
            ) by {
                assert(vals2[i] == vals[i + 1]);
                assert(sorts_of(vars)[i + 1] == vars[i + 1].1);
                assert(sorts_of(vars2)[i] == vars2[i].1);
            }
        }
        lemma_bind_env_sorted(dt, I, env2, senv2, vars2, vals2);
    }
}

/// Main lemma (P0.3): a well-sorted term evaluates to a value of its sort.
pub proof fn lemma_eval_has_sort(
    sig: Sig,
    I: Interp,
    env: Map<Sym, Value>,
    senv: SortEnv,
    t: Term,
    s: Sort,
)
    requires
        wf_interp(sig, I),
        env_sorted(sig.dt, I, env, senv),
        well_sorted(sig, senv, t, s),
    ensures
        has_sort(sig.dt, I, eval(sig.dt, I, env, t), s),
    decreases t,
{
    let dt = sig.dt;
    match t {
        Term::BoolLit(_) => {},
        Term::IntLit(_) => {},
        Term::Var(x) => {},
        Term::App(f, args) => {
            let n = args.len() as int;
            let os = sort_seq(sig, senv, args, n);
            let vs = eval_seq(dt, I, env, args, n);
            lemma_sort_seq_index(sig, senv, args, n);
            lemma_eval_seq_index(dt, I, env, args, n);
            // Every argument has the sort `os` says.
            assert forall|i: int| 0 <= i < n && #[trigger] os[i] is Some implies has_sort(
                dt,
                I,
                vs[i],
                os[i]->0,
            ) by {
                lemma_eval_has_sort(sig, I, env, senv, args[i], os[i]->0);
            }
            lemma_app_has_sort(sig, I, f, os, vs);
        },
        Term::Arith(op, args) => {},
        Term::Eq(_, _) => {},
        Term::Distinct(_) => {},
        Term::Not(_) => {},
        Term::And(_) => {},
        Term::Or(_) => {},
        Term::Xor(_) => {},
        Term::Implies(_, _) => {},
        Term::Ite(c, a, b) => {
            lemma_eval_has_sort(sig, I, env, senv, *a, s);
            lemma_eval_has_sort(sig, I, env, senv, *b, s);
        },
        Term::Forall(_, _) => {},
        Term::Exists(_, _) => {},
    }
}

/// The application case of `lemma_eval_has_sort`, given that the argument values
/// `vs` have the argument sorts `os`.
pub proof fn lemma_app_has_sort(
    sig: Sig,
    I: Interp,
    f: Sym,
    os: Seq<Option<Sort>>,
    vs: Seq<Value>,
)
    requires
        wf_interp(sig, I),
        app_sort(sig, f, os) is Some,
        vs.len() == os.len(),
        forall|i: int| 0 <= i < os.len() && #[trigger] os[i] is Some ==> has_sort(
            sig.dt,
            I,
            vs[i],
            os[i]->0,
        ),
    ensures
        has_sort(sig.dt, I, eval_app(sig.dt, I, f, vs), app_sort(sig, f, os)->0),
{
    let dt = sig.dt;
    reveal(wf_interp);
    if dt.funs.contains_key(f) {
        match dt.funs[f] {
            DtFun::Ctor { dt: d, ctor } => {
                let fields = dt.dts[d][ctor as int].fields;
                assert forall|j: int| #![trigger vs[j]] 0 <= j < vs.len() implies has_sort(
                    dt,
                    I,
                    vs[j],
                    fields[j],
                ) by {
                    assert(os[j] == Some(fields[j]));
                }
            },
            DtFun::Sel { dt: d, ctor, field } => {
                assert(os[0] == Some(Sort::Datatype(d)));
                assert(has_sort(dt, I, vs[0], Sort::Datatype(d)));
                assert(vs =~= seq![vs[0]]);
                match vs[0] {
                    Value::Ctor(d2, c2, fs) => {
                        if d2 == d && c2 == ctor && field < fs.len() {
                            assert(has_sort(dt, I, fs[field as int], sel_sort(dt, d, ctor, field)));
                        } else {
                            assert(has_sort(dt, I, (I.fun)(f, seq![vs[0]]), sel_sort(dt, d, ctor, field)));
                        }
                    },
                    _ => {},
                }
            },
            DtFun::Test { dt: d, ctor } => {},
        }
    } else {
        assert(all_have_sort(dt, I, vs, sig.funs[f].args)) by {
            assert forall|i: int| #![trigger vs[i]] 0 <= i < vs.len() implies has_sort(
                dt,
                I,
                vs[i],
                sig.funs[f].args[i],
            ) by {
                assert(os[i] == Some(sig.funs[f].args[i]));
            }
        }
        assert(has_sort(dt, I, (I.fun)(f, vs), sig.funs[f].ret));
    }
}

/// Closed formulas: a well-sorted closed formula evaluates to a Boolean. This is
/// the fact needed when an atom is merged with `true` or `false`.
pub proof fn lemma_formula_is_bool(sig: Sig, I: Interp, t: Term)
    requires
        wf_interp(sig, I),
        wf_formula(sig, t),
    ensures
        eval(sig.dt, I, Map::empty(), t) is Bool,
        eval(sig.dt, I, Map::empty(), t) == Value::Bool(holds(sig.dt, I, t)),
{
    lemma_eval_has_sort(sig, I, Map::empty(), Map::empty(), t, Sort::Bool);
}

/// Adding symbols to `sig.funs` (Skolemization) preserves well-sortedness.
pub proof fn lemma_sort_of_extends(sig1: Sig, sig2: Sig, senv: SortEnv, t: Term)
    requires
        sig_extends(sig1, sig2),
        sort_of(sig1, senv, t) is Some,
    ensures
        sort_of(sig2, senv, t) == sort_of(sig1, senv, t),
    decreases t,
{
    match t {
        Term::App(f, args) => {
            let os = sort_seq(sig1, senv, args, args.len() as int);
            lemma_sort_seq_index(sig1, senv, args, args.len() as int);
            assert forall|i: int| 0 <= i < args.len() implies #[trigger] sort_of(
                sig1,
                senv,
                args[i],
            ) is Some by {
                assert(os[i] == sort_of(sig1, senv, args[i]));
                if sig1.dt.funs.contains_key(f) {
                    match sig1.dt.funs[f] {
                        DtFun::Ctor { .. } => {},
                        _ => {},
                    }
                }
            }
            lemma_sort_seq_extends(sig1, sig2, senv, args, args.len() as int);
            if !sig1.dt.funs.contains_key(f) {
                assert(sig1.funs.contains_key(f));
                assert(sig2.funs[f] == sig1.funs[f]);
            }
        },
        Term::Arith(_, args) | Term::Distinct(args) | Term::And(args)
        | Term::Or(args) | Term::Xor(args) => {
            let os = sort_seq(sig1, senv, args, args.len() as int);
            lemma_sort_seq_index(sig1, senv, args, args.len() as int);
            assert forall|i: int| 0 <= i < args.len() implies #[trigger] sort_of(sig1, senv, args[i])
                is Some by {
                assert(os[i] == sort_of(sig1, senv, args[i]));
            }
            lemma_sort_seq_extends(sig1, sig2, senv, args, args.len() as int);
        },
        Term::Implies(hs, c) => {
            let os = sort_seq(sig1, senv, hs, hs.len() as int);
            lemma_sort_seq_index(sig1, senv, hs, hs.len() as int);
            assert forall|i: int| 0 <= i < hs.len() implies #[trigger] sort_of(sig1, senv, hs[i])
                is Some by {
                assert(os[i] == sort_of(sig1, senv, hs[i]));
            }
            lemma_sort_seq_extends(sig1, sig2, senv, hs, hs.len() as int);
            lemma_sort_of_extends(sig1, sig2, senv, *c);
        },
        Term::Eq(a, b) => {
            lemma_sort_of_extends(sig1, sig2, senv, *a);
            lemma_sort_of_extends(sig1, sig2, senv, *b);
        },
        Term::Not(a) => {
            lemma_sort_of_extends(sig1, sig2, senv, *a);
        },
        Term::Ite(c, a, b) => {
            lemma_sort_of_extends(sig1, sig2, senv, *c);
            lemma_sort_of_extends(sig1, sig2, senv, *a);
            lemma_sort_of_extends(sig1, sig2, senv, *b);
        },
        Term::Forall(vars, body) | Term::Exists(vars, body) => {
            lemma_sort_of_extends(sig1, sig2, bind_sorts(senv, vars), *body);
        },
        _ => {},
    }
}

/// `sort_seq` version of `lemma_sort_of_extends`. Only the entries that are
/// `Some` under `sig1` are guaranteed to be unchanged; that is all the callers
/// need, because every `sort_of` case that succeeds requires its argument sorts
/// to be `Some`.
pub proof fn lemma_sort_seq_extends(sig1: Sig, sig2: Sig, senv: SortEnv, ts: Seq<Term>, n: int)
    requires
        sig_extends(sig1, sig2),
        0 <= n <= ts.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] sort_of(sig1, senv, ts[i]) is Some,
    ensures
        sort_seq(sig2, senv, ts, n) == sort_seq(sig1, senv, ts, n),
    decreases ts, n,
{
    if n > 0 {
        lemma_sort_seq_extends(sig1, sig2, senv, ts, n - 1);
        lemma_sort_of_extends(sig1, sig2, senv, ts[n - 1]);
    }
}

// ---------------------------------------------------------------------------
// Inhabitation (P0.4)
// ---------------------------------------------------------------------------

/// Some value of sort `s` (one exists when `s` is declared: see
/// `lemma_sort_inhabited`).
pub open spec fn inhabitant(sig: Sig, I: Interp, s: Sort) -> Value {
    choose|v: Value| has_sort(sig.dt, I, v, s)
}

proof fn lemma_base_inhabited(sig: Sig, I: Interp, s: Sort)
    requires
        wf_interp(sig, I),
        wf_sort(sig, s),
        !(s is Datatype),
    ensures
        exists|v: Value| has_sort(sig.dt, I, v, s),
{
    match s {
        Sort::Bool => {
            assert(has_sort(sig.dt, I, Value::Bool(false), s));
        },
        Sort::Int => {
            assert(has_sort(sig.dt, I, Value::Int(0), s));
        },
        Sort::Uninterp(u) => {
            reveal(wf_interp);
            assert(sig.usorts.contains(u));
            let n = choose|n: int| #[trigger] (I.udom)(u).contains(n);
            assert(has_sort(sig.dt, I, Value::Elem(u, n), s));
        },
        Sort::Datatype(_) => {},
    }
}

proof fn lemma_dt_inhabited(sig: Sig, I: Interp, rank: spec_fn(Sym) -> nat, d: Sym)
    requires
        wf_sig(sig),
        wf_interp(sig, I),
        dt_well_founded(sig.dt, rank),
        sig.dt.dts.contains_key(d),
    ensures
        exists|v: Value| has_sort(sig.dt, I, v, Sort::Datatype(d)),
    decreases rank(d),
{
    let dt = sig.dt;
    let c = choose|c: int| 0 <= c < dt.dts[d].len() && #[trigger] ctor_ranked(dt, rank, d, c);
    let fields = dt.dts[d][c].fields;
    let fs = Seq::new(fields.len(), |j: int| choose|v: Value| has_sort(dt, I, v, fields[j]));
    assert forall|j: int| 0 <= j < fs.len() implies has_sort(dt, I, #[trigger] fs[j], fields[j]) by {
        assert(wf_sort(sig, dt.dts[d][c].fields[j]));
        match fields[j] {
            Sort::Datatype(d2) => {
                assert(rank(d2) < rank(d));
                lemma_dt_inhabited(sig, I, rank, d2);
            },
            _ => {
                lemma_base_inhabited(sig, I, fields[j]);
            },
        }
    }
    assert(has_sort(dt, I, Value::Ctor(d, c as nat, fs), Sort::Datatype(d)));
}

/// Every declared sort is inhabited under a well-formed interpretation. This
/// needs well-founded datatypes (`wf_sig`) and non-empty uninterpreted domains
/// (`wf_interp`).
pub proof fn lemma_sort_inhabited(sig: Sig, I: Interp, s: Sort)
    requires
        wf_sig(sig),
        wf_interp(sig, I),
        wf_sort(sig, s),
    ensures
        has_sort(sig.dt, I, inhabitant(sig, I, s), s),
{
    if let Sort::Datatype(d) = s {
        let rank = choose|rank: spec_fn(Sym) -> nat| #[trigger] dt_well_founded(sig.dt, rank);
        lemma_dt_inhabited(sig, I, rank, d);
    } else {
        lemma_base_inhabited(sig, I, s);
    }
}

// ---------------------------------------------------------------------------
// Symbol irrelevance (P0.2a)
// ---------------------------------------------------------------------------

/// `has_sort` depends on the interpretation only through the domains.
pub proof fn lemma_has_sort_udom(dt: DtSig, I1: Interp, I2: Interp, v: Value, s: Sort)
    requires
        I1.udom == I2.udom,
    ensures
        has_sort(dt, I1, v, s) == has_sort(dt, I2, v, s),
    decreases v,
{
    if let Sort::Datatype(d) = s {
        if let Value::Ctor(d2, c, fs) = v {
            if d2 == d && dt.dts.contains_key(d) && c < dt.dts[d].len() && fs.len()
                == dt.dts[d][c as int].fields.len() {
                assert forall|j: int| 0 <= j < fs.len() implies has_sort(
                    dt,
                    I1,
                    #[trigger] fs[j],
                    dt.dts[d][c as int].fields[j],
                ) == has_sort(dt, I2, fs[j], dt.dts[d][c as int].fields[j]) by {
                    lemma_has_sort_udom(dt, I1, I2, fs[j], dt.dts[d][c as int].fields[j]);
                }
            }
        }
    }
}

pub proof fn lemma_all_have_sort_udom(
    dt: DtSig,
    I1: Interp,
    I2: Interp,
    vs: Seq<Value>,
    ss: Seq<Sort>,
)
    requires
        I1.udom == I2.udom,
    ensures
        all_have_sort(dt, I1, vs, ss) == all_have_sort(dt, I2, vs, ss),
{
    assert forall|i: int| 0 <= i < vs.len() implies has_sort(dt, I1, #[trigger] vs[i], ss[i])
        == has_sort(dt, I2, vs[i], ss[i]) by {
        lemma_has_sort_udom(dt, I1, I2, vs[i], ss[i]);
    }
}

proof fn lemma_divmod_agree(I1: Interp, I2: Interp, is_mod: bool, vs: Seq<Value>, n: int)
    requires
        I1.div0 == I2.div0,
        I1.mod0 == I2.mod0,
    ensures
        divmod_n(I1, is_mod, vs, n) == divmod_n(I2, is_mod, vs, n),
    decreases n,
{
    if n > 1 {
        lemma_divmod_agree(I1, I2, is_mod, vs, n - 1);
    }
}

/// Interpretations that agree on `sig` give every term that is well-sorted
/// under `sig` the same value. So the value of such a term does not depend on
/// symbols outside `sig`, in particular on fresh Skolem constants.
pub proof fn lemma_eval_agree(
    sig: Sig,
    I1: Interp,
    I2: Interp,
    env: Map<Sym, Value>,
    senv: SortEnv,
    t: Term,
)
    requires
        agrees_on(sig, I1, I2),
        sort_of(sig, senv, t) is Some,
    ensures
        eval(sig.dt, I1, env, t) == eval(sig.dt, I2, env, t),
    decreases t,
{
    let dt = sig.dt;
    match t {
        Term::App(f, args) => {
            lemma_args_some(sig, senv, t);
            lemma_eval_seq_agree(sig, I1, I2, env, senv, args, args.len() as int);
            let vs = eval_seq(dt, I1, env, args, args.len() as int);
            if !dt.funs.contains_key(f) {
                assert(sig.funs.contains_key(f));
                assert((I2.fun)(f, vs) == (I1.fun)(f, vs));
            } else if dt.funs[f] is Sel {
                assert((I2.fun)(f, vs) == (I1.fun)(f, vs));
            }
        },
        Term::Arith(op, args) => {
            lemma_args_some(sig, senv, t);
            lemma_eval_seq_agree(sig, I1, I2, env, senv, args, args.len() as int);
            let vs = eval_seq(dt, I1, env, args, args.len() as int);
            lemma_divmod_agree(I1, I2, false, vs, vs.len() as int);
            lemma_divmod_agree(I1, I2, true, vs, vs.len() as int);
        },
        Term::Distinct(args) | Term::And(args) | Term::Or(args) | Term::Xor(args) => {
            lemma_args_some(sig, senv, t);
            lemma_eval_seq_agree(sig, I1, I2, env, senv, args, args.len() as int);
        },
        Term::Implies(hs, c) => {
            lemma_args_some(sig, senv, t);
            lemma_eval_seq_agree(sig, I1, I2, env, senv, hs, hs.len() as int);
            lemma_eval_agree(sig, I1, I2, env, senv, *c);
        },
        Term::Eq(a, b) => {
            lemma_eval_agree(sig, I1, I2, env, senv, *a);
            lemma_eval_agree(sig, I1, I2, env, senv, *b);
        },
        Term::Not(a) => {
            lemma_eval_agree(sig, I1, I2, env, senv, *a);
        },
        Term::Ite(c, a, b) => {
            lemma_eval_agree(sig, I1, I2, env, senv, *c);
            lemma_eval_agree(sig, I1, I2, env, senv, *a);
            lemma_eval_agree(sig, I1, I2, env, senv, *b);
        },
        Term::Forall(vars, body) => {
            assert forall|vals: Seq<Value>|
                #![trigger bind(env, vars, vals)]
                (all_have_sort(dt, I1, vals, sorts_of(vars)) ==> as_bool(
                    eval(dt, I1, bind(env, vars, vals), *body),
                )) == (all_have_sort(dt, I2, vals, sorts_of(vars)) ==> as_bool(
                    eval(dt, I2, bind(env, vars, vals), *body),
                )) by {
                lemma_all_have_sort_udom(dt, I1, I2, vals, sorts_of(vars));
                lemma_eval_agree(sig, I1, I2, bind(env, vars, vals), bind_sorts(senv, vars), *body);
            }
        },
        Term::Exists(vars, body) => {
            assert forall|vals: Seq<Value>|
                #![trigger bind(env, vars, vals)]
                (all_have_sort(dt, I1, vals, sorts_of(vars)) && as_bool(
                    eval(dt, I1, bind(env, vars, vals), *body),
                )) == (all_have_sort(dt, I2, vals, sorts_of(vars)) && as_bool(
                    eval(dt, I2, bind(env, vars, vals), *body),
                )) by {
                lemma_all_have_sort_udom(dt, I1, I2, vals, sorts_of(vars));
                lemma_eval_agree(sig, I1, I2, bind(env, vars, vals), bind_sorts(senv, vars), *body);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_eval_seq_agree(
    sig: Sig,
    I1: Interp,
    I2: Interp,
    env: Map<Sym, Value>,
    senv: SortEnv,
    ts: Seq<Term>,
    n: int,
)
    requires
        agrees_on(sig, I1, I2),
        0 <= n <= ts.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] sort_of(sig, senv, ts[i]) is Some,
    ensures
        eval_seq(sig.dt, I1, env, ts, n) == eval_seq(sig.dt, I2, env, ts, n),
    decreases ts, n,
{
    if n > 0 {
        lemma_eval_seq_agree(sig, I1, I2, env, senv, ts, n - 1);
        lemma_eval_agree(sig, I1, I2, env, senv, ts[n - 1]);
    }
}

/// The argument list of a compound term (empty for the other terms).
pub open spec fn term_args(t: Term) -> Seq<Term> {
    match t {
        Term::App(_, args) => args,
        Term::Arith(_, args) => args,
        Term::Distinct(args) => args,
        Term::And(args) => args,
        Term::Or(args) => args,
        Term::Xor(args) => args,
        Term::Implies(hs, _) => hs,
        _ => Seq::empty(),
    }
}

/// If a compound term is well-sorted, so is each entry of its argument list.
pub proof fn lemma_args_some(sig: Sig, senv: SortEnv, t: Term)
    requires
        sort_of(sig, senv, t) is Some,
    ensures
        forall|i: int|
            0 <= i < term_args(t).len() ==> #[trigger] sort_of(sig, senv, term_args(t)[i]) is Some,
{
    let args = term_args(t);
    if args.len() > 0 {
        let os = sort_seq(sig, senv, args, args.len() as int);
        lemma_sort_seq_index(sig, senv, args, args.len() as int);
        assert forall|i: int| 0 <= i < args.len() implies #[trigger] sort_of(sig, senv, args[i])
            is Some by {
            assert(os[i] == sort_of(sig, senv, args[i]));
            if let Term::App(f, _) = t {
                if sig.dt.funs.contains_key(f) {
                    match sig.dt.funs[f] {
                        DtFun::Ctor { .. } => {},
                        _ => {},
                    }
                }
            }
        }
    }
}

} // verus!
