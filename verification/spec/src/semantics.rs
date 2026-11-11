// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Standard (SMT-LIB) semantics of the fragment in `syntax.rs`.
//!
//! Design choices that matter for soundness of `unsat`:
//! * `Int` is the mathematical integers.
//! * Uninterpreted sorts have an arbitrary non-empty domain chosen by the
//!   interpretation. Countable domains suffice for first-order logic
//!   (Löwenheim–Skolem), so domains are sets of `int`.
//! * Datatype values are finite constructor trees (`Value::Ctor`). This gives
//!   distinctness, injectivity and acyclicity for free; the occurs check is
//!   sound exactly because of this.
//! * A selector applied to the wrong constructor, and `div`/`mod` by zero, are
//!   unspecified in SMT-LIB. The interpretation chooses their values.

use crate::syntax::*;
use vstd::prelude::*;

verus! {

pub enum Value {
    Bool(bool),
    Int(int),
    /// Element `n` of uninterpreted sort `s`.
    Elem(Sym, int),
    /// Constructor number `ctor` of datatype `dt`, applied to field values.
    Ctor(Sym, nat, Seq<Value>),
}

pub ghost struct Interp {
    /// Domain of each uninterpreted sort.
    pub udom: spec_fn(Sym) -> Set<int>,
    /// Uninterpreted functions/constants, and selectors on the wrong constructor.
    pub fun: spec_fn(Sym, Seq<Value>) -> Value,
    /// `(div x 0)` and `(mod x 0)`.
    pub div0: spec_fn(int) -> int,
    pub mod0: spec_fn(int) -> int,
}

pub open spec fn as_bool(v: Value) -> bool {
    match v {
        Value::Bool(b) => b,
        _ => false,
    }
}

pub open spec fn as_int(v: Value) -> int {
    match v {
        Value::Int(i) => i,
        _ => 0,
    }
}

// ---------------------------------------------------------------------------
// Sorts
// ---------------------------------------------------------------------------

pub open spec fn has_sort(dt: DtSig, I: Interp, v: Value, s: Sort) -> bool
    decreases v,
{
    match s {
        Sort::Bool => v is Bool,
        Sort::Int => v is Int,
        Sort::Uninterp(u) => match v {
            Value::Elem(u2, n) => u2 == u && (I.udom)(u).contains(n),
            _ => false,
        },
        Sort::Datatype(d) => match v {
            Value::Ctor(d2, c, fs) => {
                &&& d2 == d
                &&& dt.dts.contains_key(d)
                &&& c < dt.dts[d].len()
                &&& fs.len() == dt.dts[d][c as int].fields.len()
                &&& forall|j: int|
                    #![trigger fs[j]]
                    0 <= j < fs.len() ==> has_sort(dt, I, fs[j], dt.dts[d][c as int].fields[j])
            },
            _ => false,
        },
    }
}

pub open spec fn all_have_sort(dt: DtSig, I: Interp, vs: Seq<Value>, ss: Seq<Sort>) -> bool {
    &&& vs.len() == ss.len()
    &&& forall|i: int| #![trigger vs[i]] 0 <= i < vs.len() ==> has_sort(dt, I, vs[i], ss[i])
}

// ---------------------------------------------------------------------------
// Interpreted operators
// ---------------------------------------------------------------------------

/// Euclidean division, as in SMT-LIB `Ints`: `a = b*q + r` with `0 <= r < |b|`.
/// Defined via `/` on a positive divisor only, so it does not depend on how
/// Verus treats a negative divisor.
pub open spec fn euclid_div(a: int, b: int) -> int {
    if b > 0 { a / b } else { -(a / (-b)) }
}

pub open spec fn euclid_mod(a: int, b: int) -> int {
    a - b * euclid_div(a, b)
}

pub open spec fn smt_div(I: Interp, a: int, b: int) -> int {
    if b == 0 { (I.div0)(a) } else { euclid_div(a, b) }
}

pub open spec fn smt_mod(I: Interp, a: int, b: int) -> int {
    if b == 0 { (I.mod0)(a) } else { euclid_mod(a, b) }
}

pub open spec fn sum_n(vs: Seq<Value>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { sum_n(vs, n - 1) + as_int(vs[n - 1]) }
}

pub open spec fn prod_n(vs: Seq<Value>, n: int) -> int
    decreases n,
{
    if n <= 0 { 1 } else { prod_n(vs, n - 1) * as_int(vs[n - 1]) }
}

/// Left fold `((v0 - v1) - v2) ...` over the first `n` values.
pub open spec fn sub_n(vs: Seq<Value>, n: int) -> int
    decreases n,
{
    if n <= 1 { as_int(vs[0]) } else { sub_n(vs, n - 1) - as_int(vs[n - 1]) }
}

/// Left fold of `div` (`is_mod == false`) or `mod` over the first `n` values.
pub open spec fn divmod_n(I: Interp, is_mod: bool, vs: Seq<Value>, n: int) -> int
    decreases n,
{
    if n <= 1 {
        as_int(vs[0])
    } else {
        let a = divmod_n(I, is_mod, vs, n - 1);
        let b = as_int(vs[n - 1]);
        if is_mod { smt_mod(I, a, b) } else { smt_div(I, a, b) }
    }
}

pub open spec fn cmp(op: ArithOp, a: int, b: int) -> bool {
    match op {
        ArithOp::Le => a <= b,
        ArithOp::Lt => a < b,
        ArithOp::Ge => a >= b,
        ArithOp::Gt => a > b,
        _ => false,
    }
}

pub open spec fn eval_arith(I: Interp, op: ArithOp, vs: Seq<Value>) -> Value {
    match op {
        ArithOp::Add => Value::Int(sum_n(vs, vs.len() as int)),
        ArithOp::Mul => Value::Int(prod_n(vs, vs.len() as int)),
        ArithOp::Sub => if vs.len() == 1 {
            Value::Int(-as_int(vs[0]))
        } else {
            Value::Int(sub_n(vs, vs.len() as int))
        },
        ArithOp::Div => Value::Int(divmod_n(I, false, vs, vs.len() as int)),
        ArithOp::Mod => Value::Int(divmod_n(I, true, vs, vs.len() as int)),
        ArithOp::Abs => Value::Int(
            if as_int(vs[0]) >= 0 { as_int(vs[0]) } else { -as_int(vs[0]) },
        ),
        // Chainable comparisons: (<= a b c) is (and (<= a b) (<= b c)).
        _ => Value::Bool(
            forall|i: int|
                #![trigger vs[i]]
                0 <= i < vs.len() - 1 ==> cmp(op, as_int(vs[i]), as_int(vs[i + 1])),
        ),
    }
}

pub open spec fn xor_n(vs: Seq<Value>, n: int) -> bool
    decreases n,
{
    if n <= 0 { false } else { xor_n(vs, n - 1) != as_bool(vs[n - 1]) }
}

pub open spec fn all_true(vs: Seq<Value>) -> bool {
    forall|i: int| #![trigger vs[i]] 0 <= i < vs.len() ==> as_bool(vs[i])
}

pub open spec fn any_true(vs: Seq<Value>) -> bool {
    exists|i: int| #![trigger vs[i]] 0 <= i < vs.len() && as_bool(vs[i])
}

pub open spec fn pairwise_distinct(vs: Seq<Value>) -> bool {
    forall|i: int, j: int| #![trigger vs[i], vs[j]] 0 <= i < j < vs.len() ==> vs[i] != vs[j]
}

pub open spec fn eval_app(dt: DtSig, I: Interp, f: Sym, vs: Seq<Value>) -> Value {
    if dt.funs.contains_key(f) {
        match dt.funs[f] {
            DtFun::Ctor { dt: d, ctor } => Value::Ctor(d, ctor, vs),
            DtFun::Sel { dt: d, ctor, field } => match vs[0] {
                Value::Ctor(d2, c2, fs) => if vs.len() == 1 && d2 == d && c2 == ctor && field
                    < fs.len() {
                    fs[field as int]
                } else {
                    (I.fun)(f, vs)
                },
                _ => (I.fun)(f, vs),
            },
            DtFun::Test { dt: d, ctor } => Value::Bool(
                vs.len() == 1 && match vs[0] {
                    Value::Ctor(d2, c2, _) => d2 == d && c2 == ctor,
                    _ => false,
                },
            ),
        }
    } else {
        (I.fun)(f, vs)
    }
}

// ---------------------------------------------------------------------------
// Evaluation
// ---------------------------------------------------------------------------

/// Bind `vars[i] := vals[i]` left to right (a later duplicate wins).
pub open spec fn bind(env: Map<Sym, Value>, vars: Seq<(Sym, Sort)>, vals: Seq<Value>) -> Map<
    Sym,
    Value,
>
    decreases vars.len(),
{
    if vars.len() == 0 || vals.len() == 0 {
        env
    } else {
        bind(env.insert(vars[0].0, vals[0]), vars.drop_first(), vals.drop_first())
    }
}

pub open spec fn sorts_of(vars: Seq<(Sym, Sort)>) -> Seq<Sort> {
    vars.map_values(|p: (Sym, Sort)| p.1)
}

pub open spec fn eval(dt: DtSig, I: Interp, env: Map<Sym, Value>, t: Term) -> Value
    decreases t,
{
    match t {
        Term::BoolLit(b) => Value::Bool(b),
        Term::IntLit(i) => Value::Int(i),
        Term::Var(x) => if env.contains_key(x) { env[x] } else { Value::Bool(false) },
        Term::App(f, args) => eval_app(dt, I, f, eval_seq(dt, I, env, args, args.len() as int)),
        Term::Arith(op, args) => eval_arith(I, op, eval_seq(dt, I, env, args, args.len() as int)),
        Term::Eq(a, b) => Value::Bool(eval(dt, I, env, *a) == eval(dt, I, env, *b)),
        Term::Distinct(args) => {
            let vs = eval_seq(dt, I, env, args, args.len() as int);
            Value::Bool(pairwise_distinct(vs))
        },
        Term::Not(a) => Value::Bool(!as_bool(eval(dt, I, env, *a))),
        Term::And(args) => {
            let vs = eval_seq(dt, I, env, args, args.len() as int);
            Value::Bool(all_true(vs))
        },
        Term::Or(args) => {
            let vs = eval_seq(dt, I, env, args, args.len() as int);
            Value::Bool(any_true(vs))
        },
        Term::Xor(args) => {
            let vs = eval_seq(dt, I, env, args, args.len() as int);
            Value::Bool(xor_n(vs, vs.len() as int))
        },
        Term::Implies(hs, c) => {
            let vs = eval_seq(dt, I, env, hs, hs.len() as int);
            Value::Bool(
                !all_true(vs) || as_bool(eval(dt, I, env, *c)),
            )
        },
        Term::Ite(c, a, b) => if as_bool(eval(dt, I, env, *c)) {
            eval(dt, I, env, *a)
        } else {
            eval(dt, I, env, *b)
        },
        Term::Forall(vars, body) => Value::Bool(
            forall|vals: Seq<Value>|
                #![trigger bind(env, vars, vals)]
                all_have_sort(dt, I, vals, sorts_of(vars)) ==> as_bool(
                    eval(dt, I, bind(env, vars, vals), *body),
                ),
        ),
        Term::Exists(vars, body) => Value::Bool(
            exists|vals: Seq<Value>|
                #![trigger bind(env, vars, vals)]
                all_have_sort(dt, I, vals, sorts_of(vars)) && as_bool(
                    eval(dt, I, bind(env, vars, vals), *body),
                ),
        ),
    }
}

/// Values of the first `n` terms of `ts`.
pub open spec fn eval_seq(dt: DtSig, I: Interp, env: Map<Sym, Value>, ts: Seq<Term>, n: int) -> Seq<
    Value,
>
    decreases ts, n,
{
    if n <= 0 || n > ts.len() {
        Seq::empty()
    } else {
        eval_seq(dt, I, env, ts, n - 1).push(eval(dt, I, env, ts[n - 1]))
    }
}

/// Truth value of a closed formula.
pub open spec fn holds(dt: DtSig, I: Interp, t: Term) -> bool {
    as_bool(eval(dt, I, Map::empty(), t))
}

// ---------------------------------------------------------------------------
// Signatures, interpretations, models
// ---------------------------------------------------------------------------

/// A sort that the signature declares.
pub open spec fn wf_sort(sig: Sig, s: Sort) -> bool {
    match s {
        Sort::Bool => true,
        Sort::Int => true,
        Sort::Uninterp(u) => sig.usorts.contains(u),
        Sort::Datatype(d) => sig.dt.dts.contains_key(d),
    }
}

/// Every datatype-sorted field of constructor `c` of `d` has a smaller rank
/// than `d`.
pub open spec fn ctor_ranked(dt: DtSig, rank: spec_fn(Sym) -> nat, d: Sym, c: int) -> bool {
    forall|j: int| #![trigger dt.dts[d][c].fields[j]]
        0 <= j < dt.dts[d][c].fields.len() && dt.dts[d][c].fields[j] is Datatype ==> rank(
            dt.dts[d][c].fields[j]->Datatype_0,
        ) < rank(d)
}

/// SMT-LIB well-foundedness of datatypes: every datatype has a "base"
/// constructor whose datatype fields are of strictly lower rank. This is
/// equivalent to yaspar-ir's fixpoint check (`ctx/dt.rs::check_dt_emptiness`):
/// the rank of `d` is the iteration in which `d` is found to be non-empty.
pub open spec fn dt_well_founded(dt: DtSig, rank: spec_fn(Sym) -> nat) -> bool {
    forall|d: Sym| #![trigger dt.dts.contains_key(d)]
        dt.dts.contains_key(d) ==> exists|c: int|
            0 <= c < dt.dts[d].len() && #[trigger] ctor_ranked(dt, rank, d, c)
}

/// Structural well-formedness of a signature (established by yaspar-ir's
/// typechecker, which is trusted).
pub open spec fn wf_sig(sig: Sig) -> bool {
    // Uninterpreted and datatype symbols are disjoint.
    &&& forall|f: Sym| #![trigger sig.funs.contains_key(f), sig.dt.funs.contains_key(f)]
        !(sig.funs.contains_key(f) && sig.dt.funs.contains_key(f))
    // The datatype symbol table agrees with the declarations.
    &&& forall|d: Sym, c: int| #![trigger sig.dt.dts[d][c]]
        sig.dt.dts.contains_key(d) && 0 <= c < sig.dt.dts[d].len() ==> {
            let decl = sig.dt.dts[d][c];
            &&& sig.dt.funs.contains_key(decl.name)
            &&& sig.dt.funs[decl.name] == (DtFun::Ctor { dt: d, ctor: c as nat })
            &&& sig.dt.funs.contains_key(decl.tester)
            &&& sig.dt.funs[decl.tester] == (DtFun::Test { dt: d, ctor: c as nat })
            &&& decl.selectors.len() == decl.fields.len()
            &&& forall|j: int| #![trigger decl.selectors[j]]
                0 <= j < decl.selectors.len() ==> {
                    &&& sig.dt.funs.contains_key(decl.selectors[j])
                    &&& sig.dt.funs[decl.selectors[j]] == (DtFun::Sel {
                        dt: d,
                        ctor: c as nat,
                        field: j as nat,
                    })
                }
        }
    // Field sorts are declared sorts.
    &&& forall|d: Sym, c: int, j: int| #![trigger sig.dt.dts[d][c].fields[j]]
        sig.dt.dts.contains_key(d) && 0 <= c < sig.dt.dts[d].len() && 0 <= j
            < sig.dt.dts[d][c].fields.len() ==> wf_sort(sig, sig.dt.dts[d][c].fields[j])
    // Datatypes are well-founded, hence inhabited (P0.4).
    &&& exists|rank: spec_fn(Sym) -> nat| #[trigger] dt_well_founded(sig.dt, rank)
}

/// The field sort a selector returns.
pub open spec fn sel_sort(dt: DtSig, d: Sym, ctor: nat, field: nat) -> Sort {
    dt.dts[d][ctor as int].fields[field as int]
}

/// An interpretation is well-formed for `sig` if domains are non-empty and every
/// symbol the interpretation is free to choose returns a value of the right sort.
#[verifier::opaque]
pub open spec fn wf_interp(sig: Sig, I: Interp) -> bool {
    &&& forall|u: Sym| #![trigger sig.usorts.contains(u)]
        sig.usorts.contains(u) ==> exists|n: int| #[trigger] (I.udom)(u).contains(n)
    &&& forall|f: Sym, args: Seq<Value>| #![trigger sig.funs[f], (I.fun)(f, args)]
        sig.funs.contains_key(f) && all_have_sort(sig.dt, I, args, sig.funs[f].args) ==> has_sort(
            sig.dt,
            I,
            (I.fun)(f, args),
            sig.funs[f].ret,
        )
    &&& forall|f: Sym, v: Value| #![trigger sig.dt.funs[f], (I.fun)(f, seq![v])]
        sig.dt.funs.contains_key(f) && sig.dt.funs[f] is Sel && has_sort(
            sig.dt,
            I,
            v,
            Sort::Datatype(sig.dt.funs[f]->Sel_dt),
        ) ==> has_sort(
            sig.dt,
            I,
            (I.fun)(f, seq![v]),
            sel_sort(sig.dt, sig.dt.funs[f]->Sel_dt, sig.dt.funs[f]->Sel_ctor, sig.dt.funs[f]->field),
        )
}

#[verifier::opaque]
pub open spec fn models(sig: Sig, I: Interp, F: Seq<Term>) -> bool {
    forall|i: int| #![trigger F[i]] 0 <= i < F.len() ==> holds(sig.dt, I, F[i])
}

pub open spec fn satisfiable(sig: Sig, F: Seq<Term>) -> bool {
    exists|I: Interp| wf_interp(sig, I) && models(sig, I, F)
}

/// `I2` interprets everything in `sig` exactly as `I1` does. It may differ only
/// on symbols outside `sig.funs` (fresh Skolem symbols).
pub open spec fn agrees_on(sig: Sig, I1: Interp, I2: Interp) -> bool {
    &&& I2.udom == I1.udom
    &&& I2.div0 == I1.div0
    &&& I2.mod0 == I1.mod0
    &&& forall|f: Sym, args: Seq<Value>| #![trigger (I2.fun)(f, args)]
        (sig.funs.contains_key(f) || sig.dt.funs.contains_key(f)) ==> (I2.fun)(f, args) == (
        I1.fun)(f, args)
}

} // verus!
