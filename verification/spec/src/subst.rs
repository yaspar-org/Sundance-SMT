// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Spec-level substitution with renaming of bound variables.
//!
//! This is what yaspar-ir's `Term::subst` computes (trusted assumption T-Y10 in
//! `VERIFICATION_PLAN.md`): free variables in the domain of `sigma` are
//! replaced, and **every** bound variable is renamed to a fresh one by `rho`
//! (yaspar's `SubstituterInner::setup_quantifier_scope` allocates a new
//! `LocalId` per binder).
//!
//! The substitution lemma `lemma_subst_eval` relates `subst` to `eval`: when
//! `rename_ok` holds and no variable occurs both free and bound (`no_capture`),
//! evaluating `t[sigma]` is evaluating `t` with each substituted variable bound
//! to the value of its (closed) term. `instance::lemma_instance` specializes it
//! to quantifier instances. Along the way, `lemma_eval_env_agree` shows that a
//! term's value depends only on its free variables.

use crate::semantics::*;
use crate::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn rename(rho: Map<Sym, Sym>, x: Sym) -> Sym {
    if rho.contains_key(x) {
        rho[x]
    } else {
        x
    }
}

pub open spec fn rename_binders(rho: Map<Sym, Sym>, vars: Seq<(Sym, Sort)>) -> Seq<(Sym, Sort)> {
    vars.map_values(|p: (Sym, Sort)| (rename(rho, p.0), p.1))
}

/// Replace the free variables in `dom(sigma)` and rename variables in `dom(rho)`.
/// `rho` takes precedence: under `rename_ok` its domain is exactly the bound
/// variables, so a bound occurrence is renamed and never substituted.
pub open spec fn subst(t: Term, sigma: Map<Sym, Term>, rho: Map<Sym, Sym>) -> Term
    decreases t,
{
    match t {
        Term::BoolLit(_) => t,
        Term::IntLit(_) => t,
        Term::Var(x) => if rho.contains_key(x) {
            Term::Var(rho[x])
        } else if sigma.contains_key(x) {
            sigma[x]
        } else {
            t
        },
        Term::App(f, args) => Term::App(f, subst_seq(args, sigma, rho, args.len() as int)),
        Term::Arith(op, args) => Term::Arith(op, subst_seq(args, sigma, rho, args.len() as int)),
        Term::Eq(a, b) => Term::Eq(
            Box::new(subst(*a, sigma, rho)),
            Box::new(subst(*b, sigma, rho)),
        ),
        Term::Distinct(args) => Term::Distinct(subst_seq(args, sigma, rho, args.len() as int)),
        Term::Not(a) => Term::Not(Box::new(subst(*a, sigma, rho))),
        Term::And(args) => Term::And(subst_seq(args, sigma, rho, args.len() as int)),
        Term::Or(args) => Term::Or(subst_seq(args, sigma, rho, args.len() as int)),
        Term::Xor(args) => Term::Xor(subst_seq(args, sigma, rho, args.len() as int)),
        Term::Implies(hs, c) => Term::Implies(
            subst_seq(hs, sigma, rho, hs.len() as int),
            Box::new(subst(*c, sigma, rho)),
        ),
        Term::Ite(c, a, b) => Term::Ite(
            Box::new(subst(*c, sigma, rho)),
            Box::new(subst(*a, sigma, rho)),
            Box::new(subst(*b, sigma, rho)),
        ),
        Term::Forall(vars, body) => Term::Forall(
            rename_binders(rho, vars),
            Box::new(subst(*body, sigma, rho)),
        ),
        Term::Exists(vars, body) => Term::Exists(
            rename_binders(rho, vars),
            Box::new(subst(*body, sigma, rho)),
        ),
    }
}

/// `subst` of the first `n` terms of `ts` (mirrors `eval_seq`).
pub open spec fn subst_seq(ts: Seq<Term>, sigma: Map<Sym, Term>, rho: Map<Sym, Sym>, n: int) -> Seq<
    Term,
>
    decreases ts, n,
{
    if n <= 0 || n > ts.len() {
        Seq::empty()
    } else {
        subst_seq(ts, sigma, rho, n - 1).push(subst(ts[n - 1], sigma, rho))
    }
}

/// The symbols bound by the binders of `vars`.
pub open spec fn binder_syms(vars: Seq<(Sym, Sort)>) -> Set<Sym> {
    vars.map_values(|p: (Sym, Sort)| p.0).to_set()
}

/// Variables bound somewhere in `t`.
pub open spec fn bound_vars(t: Term) -> Set<Sym>
    decreases t,
{
    match t {
        Term::App(_, args) => bound_vars_seq(args, args.len() as int),
        Term::Arith(_, args) => bound_vars_seq(args, args.len() as int),
        Term::Distinct(args) => bound_vars_seq(args, args.len() as int),
        Term::And(args) => bound_vars_seq(args, args.len() as int),
        Term::Or(args) => bound_vars_seq(args, args.len() as int),
        Term::Xor(args) => bound_vars_seq(args, args.len() as int),
        Term::Implies(hs, c) => bound_vars_seq(hs, hs.len() as int) + bound_vars(*c),
        Term::Eq(a, b) => bound_vars(*a) + bound_vars(*b),
        Term::Not(a) => bound_vars(*a),
        Term::Ite(c, a, b) => bound_vars(*c) + bound_vars(*a) + bound_vars(*b),
        Term::Forall(vars, body) => binder_syms(vars) + bound_vars(*body),
        Term::Exists(vars, body) => binder_syms(vars) + bound_vars(*body),
        _ => Set::empty(),
    }
}

pub open spec fn bound_vars_seq(ts: Seq<Term>, n: int) -> Set<Sym>
    decreases ts, n,
{
    if n <= 0 || n > ts.len() {
        Set::empty()
    } else {
        bound_vars_seq(ts, n - 1) + bound_vars(ts[n - 1])
    }
}

/// Variables occurring free in `t`.
pub open spec fn free_vars(t: Term) -> Set<Sym>
    decreases t,
{
    match t {
        Term::Var(x) => set![x],
        Term::App(_, args) => free_vars_seq(args, args.len() as int),
        Term::Arith(_, args) => free_vars_seq(args, args.len() as int),
        Term::Distinct(args) => free_vars_seq(args, args.len() as int),
        Term::And(args) => free_vars_seq(args, args.len() as int),
        Term::Or(args) => free_vars_seq(args, args.len() as int),
        Term::Xor(args) => free_vars_seq(args, args.len() as int),
        Term::Implies(hs, c) => free_vars_seq(hs, hs.len() as int) + free_vars(*c),
        Term::Eq(a, b) => free_vars(*a) + free_vars(*b),
        Term::Not(a) => free_vars(*a),
        Term::Ite(c, a, b) => free_vars(*c) + free_vars(*a) + free_vars(*b),
        Term::Forall(vars, body) => free_vars(*body) - binder_syms(vars),
        Term::Exists(vars, body) => free_vars(*body) - binder_syms(vars),
        _ => Set::empty(),
    }
}

pub open spec fn free_vars_seq(ts: Seq<Term>, n: int) -> Set<Sym>
    decreases ts, n,
{
    if n <= 0 || n > ts.len() {
        Set::empty()
    } else {
        free_vars_seq(ts, n - 1) + free_vars(ts[n - 1])
    }
}

pub open spec fn closed(t: Term) -> bool {
    free_vars(t) =~= Set::empty()
}

/// The conditions under which yaspar's renaming is a proper alpha-renaming:
/// `rho` renames exactly the bound variables of `t`, injectively, to variables
/// that occur nowhere in `t` or in the substituted terms, and the substituted
/// terms are closed.
pub open spec fn rename_ok(t: Term, sigma: Map<Sym, Term>, rho: Map<Sym, Sym>) -> bool {
    &&& rho.dom() =~= bound_vars(t)
    &&& forall|x: Sym, y: Sym|
        #![trigger rho[x], rho[y]]
        rho.contains_key(x) && rho.contains_key(y) && rho[x] == rho[y] ==> x == y
    &&& forall|x: Sym| #![trigger rho[x]]
        rho.contains_key(x) ==> !bound_vars(t).contains(rho[x]) && !free_vars(t).contains(rho[x])
    &&& forall|x: Sym| #![trigger sigma[x]] sigma.contains_key(x) ==> closed(sigma[x])
}

// ---------------------------------------------------------------------------
// The substitution lemma
// ---------------------------------------------------------------------------

/// The value of variable `x` in `env` (what `eval` returns for `Var(x)`).
pub open spec fn lookup(env: Map<Sym, Value>, x: Sym) -> Value {
    if env.contains_key(x) {
        env[x]
    } else {
        Value::Bool(false)
    }
}

/// Some binder of `vars` binds `y`.
pub open spec fn has_binder(vars: Seq<(Sym, Sort)>, y: Sym) -> bool {
    exists|i: int| 0 <= i < vars.len() && #[trigger] vars[i].0 == y
}

/// No variable of `t` occurs both free and bound. With yaspar's unique
/// `LocalId`s per binder (T-Y8) this holds for the body of every quantifier.
/// It is needed because `subst` renames every occurrence of a variable in
/// `dom(rho)`, free or bound.
pub open spec fn no_capture(t: Term) -> bool {
    free_vars(t).disjoint(bound_vars(t))
}

/// The environment `env` updated with the values of the substituted terms.
/// The terms are closed, so they are evaluated in the empty environment.
pub open spec fn subst_env(
    dt: DtSig,
    I: Interp,
    env: Map<Sym, Value>,
    sigma: Map<Sym, Term>,
) -> Map<Sym, Value> {
    env.union_prefer_right(
        Map::new(sigma.dom(), |x: Sym| eval(dt, I, Map::empty(), sigma[x])),
    )
}

pub proof fn lemma_binder_syms(vars: Seq<(Sym, Sort)>, y: Sym)
    ensures
        binder_syms(vars).contains(y) == has_binder(vars, y),
{
    let ms = vars.map_values(|p: (Sym, Sort)| p.0);
    if has_binder(vars, y) {
        let i = choose|i: int| 0 <= i < vars.len() && #[trigger] vars[i].0 == y;
        assert(ms[i] == y);
        assert(ms.contains(y));
    }
    if binder_syms(vars).contains(y) {
        assert(ms.contains(y));
        let j = choose|j: int| 0 <= j < ms.len() && ms[j] == y;
        assert(vars[j].0 == y);
    }
}

/// Two bindings of the same values whose binders agree on whether they bind
/// `y1` (in `vars1`) and `y2` (in `vars2`): either both bind them, to the same
/// value, or both leave the environments' values.
pub proof fn lemma_bind_rel(
    env1: Map<Sym, Value>,
    env2: Map<Sym, Value>,
    vars1: Seq<(Sym, Sort)>,
    vars2: Seq<(Sym, Sort)>,
    vals: Seq<Value>,
    y1: Sym,
    y2: Sym,
)
    requires
        vars1.len() == vars2.len(),
        vals.len() == vars1.len(),
        forall|i: int|
            #![trigger vars1[i], vars2[i]]
            0 <= i < vars1.len() ==> (vars1[i].0 == y1) == (vars2[i].0 == y2),
    ensures
        has_binder(vars2, y2) ==> lookup(bind(env1, vars1, vals), y1) == lookup(
            bind(env2, vars2, vals),
            y2,
        ),
        !has_binder(vars2, y2) ==> lookup(bind(env1, vars1, vals), y1) == lookup(env1, y1)
            && lookup(bind(env2, vars2, vals), y2) == lookup(env2, y2),
    decreases vars1.len(),
{
    if vars1.len() > 0 {
        let e1 = env1.insert(vars1[0].0, vals[0]);
        let e2 = env2.insert(vars2[0].0, vals[0]);
        let r1 = vars1.drop_first();
        let r2 = vars2.drop_first();
        assert forall|i: int|
            #![trigger r1[i], r2[i]]
            0 <= i < r1.len() implies (r1[i].0 == y1) == (r2[i].0 == y2) by {
            assert(r1[i] == vars1[i + 1]);
            assert(r2[i] == vars2[i + 1]);
        }
        lemma_bind_rel(e1, e2, r1, r2, vals.drop_first(), y1, y2);
        assert((vars1[0].0 == y1) == (vars2[0].0 == y2));
        if has_binder(r2, y2) {
            let i = choose|i: int| 0 <= i < r2.len() && #[trigger] r2[i].0 == y2;
            assert(vars2[i + 1] == r2[i]);
        }
        if has_binder(vars2, y2) && !has_binder(r2, y2) {
            let i = choose|i: int| 0 <= i < vars2.len() && #[trigger] vars2[i].0 == y2;
            if i > 0 {
                assert(r2[i - 1] == vars2[i]);
            }
        }
        if !has_binder(vars2, y2) {
            assert(vars2[0].0 != y2);
            if has_binder(r2, y2) {
                let i = choose|i: int| 0 <= i < r2.len() && #[trigger] r2[i].0 == y2;
                assert(vars2[i + 1] == r2[i]);
            }
        }
    }
}

/// Binding `vals[i] = g(vars[i].0)` (at least for the binders in `dom`) gives each bound
/// variable in `dom` the value `g` prescribes.
pub proof fn lemma_bind_fn(
    env: Map<Sym, Value>,
    vars: Seq<(Sym, Sort)>,
    vals: Seq<Value>,
    g: spec_fn(Sym) -> Value,
    dom: Set<Sym>,
    y: Sym,
)
    requires
        vals.len() == vars.len(),
        forall|i: int|
            #![trigger vals[i]]
            0 <= i < vals.len() && dom.contains(vars[i].0) ==> vals[i] == g(vars[i].0),
        dom.contains(y),
    ensures
        lookup(bind(env, vars, vals), y) == if has_binder(vars, y) {
            g(y)
        } else {
            lookup(env, y)
        },
    decreases vars.len(),
{
    if vars.len() > 0 {
        let e = env.insert(vars[0].0, vals[0]);
        let r = vars.drop_first();
        let rv = vals.drop_first();
        assert forall|i: int|
            #![trigger rv[i]]
            0 <= i < rv.len() && dom.contains(r[i].0) implies rv[i] == g(r[i].0) by {
            assert(rv[i] == vals[i + 1]);
            assert(r[i] == vars[i + 1]);
        }
        lemma_bind_fn(e, r, rv, g, dom, y);
        if vars[0].0 == y {
            assert(vals[0] == g(vars[0].0));
        }
        if has_binder(r, y) {
            let i = choose|i: int| 0 <= i < r.len() && #[trigger] r[i].0 == y;
            assert(vars[i + 1] == r[i]);
        }
        if has_binder(vars, y) && !has_binder(r, y) {
            let i = choose|i: int| 0 <= i < vars.len() && #[trigger] vars[i].0 == y;
            if i > 0 {
                assert(r[i - 1] == vars[i]);
            }
        }
    }
}

/// The free and bound variables of each entry are among those of the sequence.
pub proof fn lemma_vars_seq_index(ts: Seq<Term>, n: int)
    requires
        0 <= n <= ts.len(),
    ensures
        forall|i: int|
            #![trigger ts[i]]
            0 <= i < n ==> free_vars(ts[i]).subset_of(free_vars_seq(ts, n)) && bound_vars(
                ts[i],
            ).subset_of(bound_vars_seq(ts, n)),
    decreases n,
{
    if n > 0 {
        lemma_vars_seq_index(ts, n - 1);
    }
}

/// Indexing into `subst_seq`.
pub proof fn lemma_subst_seq_index(ts: Seq<Term>, sigma: Map<Sym, Term>, rho: Map<Sym, Sym>, n: int)
    requires
        0 <= n <= ts.len(),
    ensures
        subst_seq(ts, sigma, rho, n).len() == n,
        forall|i: int| #![trigger subst_seq(ts, sigma, rho, n)[i]]
            0 <= i < n ==> subst_seq(ts, sigma, rho, n)[i] == subst(ts[i], sigma, rho),
    decreases n,
{
    if n > 0 {
        lemma_subst_seq_index(ts, sigma, rho, n - 1);
    }
}

/// `env1` and `env2` agree on the variables in `fv`.
pub open spec fn env_agree(env1: Map<Sym, Value>, env2: Map<Sym, Value>, fv: Set<Sym>) -> bool {
    forall|x: Sym| #[trigger] fv.contains(x) ==> lookup(env1, x) == lookup(env2, x)
}

proof fn lemma_env_agree_mono(
    env1: Map<Sym, Value>,
    env2: Map<Sym, Value>,
    fv: Set<Sym>,
    fv2: Set<Sym>,
)
    requires
        fv2.subset_of(fv),
        env_agree(env1, env2, fv),
    ensures
        env_agree(env1, env2, fv2),
{
    assert forall|x: Sym| #[trigger] fv2.contains(x) implies fv.contains(x) by {}
}

/// The value of a term depends only on the values of its free variables.
pub proof fn lemma_eval_env_agree(
    dt: DtSig,
    I: Interp,
    env1: Map<Sym, Value>,
    env2: Map<Sym, Value>,
    t: Term,
)
    requires
        env_agree(env1, env2, free_vars(t)),
    ensures
        eval(dt, I, env1, t) == eval(dt, I, env2, t),
    decreases t,
{
    match t {
        Term::Var(x) => {
            assert(free_vars(t).contains(x));
        },
        Term::App(_, args) | Term::Arith(_, args) | Term::Distinct(args) | Term::And(args)
        | Term::Or(args) | Term::Xor(args) => {
            lemma_eval_seq_env_agree(dt, I, env1, env2, args, args.len() as int);
        },
        Term::Implies(hs, c) => {
            lemma_env_agree_mono(env1, env2, free_vars(t), free_vars_seq(hs, hs.len() as int));
            lemma_env_agree_mono(env1, env2, free_vars(t), free_vars(*c));
            lemma_eval_seq_env_agree(dt, I, env1, env2, hs, hs.len() as int);
            lemma_eval_env_agree(dt, I, env1, env2, *c);
        },
        Term::Eq(a, b) => {
            lemma_env_agree_mono(env1, env2, free_vars(t), free_vars(*a));
            lemma_env_agree_mono(env1, env2, free_vars(t), free_vars(*b));
            lemma_eval_env_agree(dt, I, env1, env2, *a);
            lemma_eval_env_agree(dt, I, env1, env2, *b);
        },
        Term::Not(a) => {
            lemma_eval_env_agree(dt, I, env1, env2, *a);
        },
        Term::Ite(c, a, b) => {
            lemma_env_agree_mono(env1, env2, free_vars(t), free_vars(*c));
            lemma_env_agree_mono(env1, env2, free_vars(t), free_vars(*a));
            lemma_env_agree_mono(env1, env2, free_vars(t), free_vars(*b));
            lemma_eval_env_agree(dt, I, env1, env2, *c);
            lemma_eval_env_agree(dt, I, env1, env2, *a);
            lemma_eval_env_agree(dt, I, env1, env2, *b);
        },
        Term::Forall(vars, body) | Term::Exists(vars, body) => {
            assert forall|vals: Seq<Value>|
                #![trigger bind(env1, vars, vals)]
                #![trigger bind(env2, vars, vals)]
                all_have_sort(dt, I, vals, sorts_of(vars)) ==> eval(
                    dt,
                    I,
                    bind(env1, vars, vals),
                    *body,
                ) == eval(dt, I, bind(env2, vars, vals), *body) by {
                if all_have_sort(dt, I, vals, sorts_of(vars)) {
                    assert(sorts_of(vars).len() == vars.len());
                    assert forall|x: Sym| #[trigger]
                        free_vars(*body).contains(x) implies lookup(bind(env1, vars, vals), x)
                        == lookup(bind(env2, vars, vals), x) by {
                        lemma_bind_rel(env1, env2, vars, vars, vals, x, x);
                        lemma_binder_syms(vars, x);
                        if !has_binder(vars, x) {
                            assert(free_vars(t).contains(x));
                        }
                    }
                    lemma_eval_env_agree(
                        dt,
                        I,
                        bind(env1, vars, vals),
                        bind(env2, vars, vals),
                        *body,
                    );
                }
            }
        },
        _ => {},
    }
}

pub proof fn lemma_eval_seq_env_agree(
    dt: DtSig,
    I: Interp,
    env1: Map<Sym, Value>,
    env2: Map<Sym, Value>,
    ts: Seq<Term>,
    n: int,
)
    requires
        0 <= n <= ts.len(),
        env_agree(env1, env2, free_vars_seq(ts, ts.len() as int)),
    ensures
        eval_seq(dt, I, env1, ts, n) == eval_seq(dt, I, env2, ts, n),
    decreases ts, n,
{
    if n > 0 {
        lemma_eval_seq_env_agree(dt, I, env1, env2, ts, n - 1);
        lemma_vars_seq_index(ts, ts.len() as int);
        assert(free_vars(ts[n - 1]).subset_of(free_vars_seq(ts, ts.len() as int)));
        lemma_eval_env_agree(dt, I, env1, env2, ts[n - 1]);
    }
}

/// A closed term has the same value in every environment.
pub proof fn lemma_eval_closed(dt: DtSig, I: Interp, env: Map<Sym, Value>, t: Term)
    requires
        closed(t),
    ensures
        eval(dt, I, env, t) == eval(dt, I, Map::empty(), t),
{
    lemma_eval_env_agree(dt, I, env, Map::empty(), t);
}

/// The global conditions of the substitution lemma: `rho` is injective, never
/// renames to a variable in `avoid` (the free variables of the whole term), and
/// the substituted terms are closed.
pub open spec fn renaming_ok(sigma: Map<Sym, Term>, rho: Map<Sym, Sym>, avoid: Set<Sym>) -> bool {
    &&& forall|x: Sym, y: Sym|
        #![trigger rho[x], rho[y]]
        rho.contains_key(x) && rho.contains_key(y) && rho[x] == rho[y] ==> x == y
    &&& forall|x: Sym| #![trigger rho[x]] rho.contains_key(x) ==> !avoid.contains(rho[x])
    &&& forall|x: Sym| #![trigger sigma[x]] sigma.contains_key(x) ==> closed(sigma[x])
}

/// The local conditions for a subterm with free variables `fv` and bound
/// variables `bv`: every bound variable is renamed, and every free variable is
/// either renamed (it is bound further out) or in `avoid`.
pub open spec fn scope_ok(fv: Set<Sym>, bv: Set<Sym>, rho: Map<Sym, Sym>, avoid: Set<Sym>) -> bool {
    &&& bv.subset_of(rho.dom())
    &&& forall|x: Sym| #[trigger] fv.contains(x) ==> rho.contains_key(x) || avoid.contains(x)
}

/// How the environment `env1` of the substituted term relates to the
/// environment `env2` of the original term, on the free variables `fv` of the
/// original: a renamed variable has the same value under its new name, a
/// substituted one has the value of its term, and any other is unchanged.
pub open spec fn subst_rel(
    dt: DtSig,
    I: Interp,
    env1: Map<Sym, Value>,
    env2: Map<Sym, Value>,
    fv: Set<Sym>,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
) -> bool {
    forall|x: Sym| #[trigger]
        fv.contains(x) ==> if rho.contains_key(x) {
            lookup(env1, rho[x]) == lookup(env2, x)
        } else if sigma.contains_key(x) {
            eval(dt, I, Map::empty(), sigma[x]) == lookup(env2, x)
        } else {
            lookup(env1, x) == lookup(env2, x)
        }
}

pub proof fn lemma_scope_mono(
    dt: DtSig,
    I: Interp,
    env1: Map<Sym, Value>,
    env2: Map<Sym, Value>,
    fv: Set<Sym>,
    bv: Set<Sym>,
    fv2: Set<Sym>,
    bv2: Set<Sym>,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
    avoid: Set<Sym>,
)
    requires
        fv2.subset_of(fv),
        bv2.subset_of(bv),
        scope_ok(fv, bv, rho, avoid),
        subst_rel(dt, I, env1, env2, fv, sigma, rho),
    ensures
        scope_ok(fv2, bv2, rho, avoid),
        subst_rel(dt, I, env1, env2, fv2, sigma, rho),
{
    assert forall|x: Sym| #[trigger] fv2.contains(x) implies fv.contains(x) by {}
}

/// `sorts_of` ignores the renaming.
pub proof fn lemma_sorts_of_rename(rho: Map<Sym, Sym>, vars: Seq<(Sym, Sort)>)
    ensures
        sorts_of(rename_binders(rho, vars)) == sorts_of(vars),
        rename_binders(rho, vars).len() == vars.len(),
        forall|i: int|
            #![trigger rename_binders(rho, vars)[i]]
            0 <= i < vars.len() ==> rename_binders(rho, vars)[i] == (
                rename(rho, vars[i].0),
                vars[i].1,
            ),
{
    assert(sorts_of(rename_binders(rho, vars)) =~= sorts_of(vars));
}

/// The general form of the substitution lemma, by induction on the term.
pub proof fn lemma_subst_eval_gen(
    dt: DtSig,
    I: Interp,
    env1: Map<Sym, Value>,
    env2: Map<Sym, Value>,
    t: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
    avoid: Set<Sym>,
)
    requires
        renaming_ok(sigma, rho, avoid),
        scope_ok(free_vars(t), bound_vars(t), rho, avoid),
        subst_rel(dt, I, env1, env2, free_vars(t), sigma, rho),
    ensures
        eval(dt, I, env1, subst(t, sigma, rho)) == eval(dt, I, env2, t),
    decreases t,
{
    match t {
        Term::Var(x) => {
            assert(free_vars(t).contains(x));
            if !rho.contains_key(x) && sigma.contains_key(x) {
                lemma_eval_closed(dt, I, env1, sigma[x]);
            }
        },
        Term::App(_, args) | Term::Arith(_, args) | Term::Distinct(args) | Term::And(args)
        | Term::Or(args) | Term::Xor(args) => {
            lemma_subst_seq_index(args, sigma, rho, args.len() as int);
            lemma_subst_eval_seq_gen(dt, I, env1, env2, args, sigma, rho, avoid, args.len() as int);
        },
        Term::Implies(hs, c) => {
            let fv = free_vars(t);
            let bv = bound_vars(t);
            lemma_scope_mono(
                dt,
                I,
                env1,
                env2,
                fv,
                bv,
                free_vars_seq(hs, hs.len() as int),
                bound_vars_seq(hs, hs.len() as int),
                sigma,
                rho,
                avoid,
            );
            lemma_scope_mono(
                dt,
                I,
                env1,
                env2,
                fv,
                bv,
                free_vars(*c),
                bound_vars(*c),
                sigma,
                rho,
                avoid,
            );
            lemma_subst_seq_index(hs, sigma, rho, hs.len() as int);
            lemma_subst_eval_seq_gen(dt, I, env1, env2, hs, sigma, rho, avoid, hs.len() as int);
            lemma_subst_eval_gen(dt, I, env1, env2, *c, sigma, rho, avoid);
        },
        Term::Eq(a, b) => {
            let fv = free_vars(t);
            let bv = bound_vars(t);
            lemma_scope_mono(
                dt,
                I,
                env1,
                env2,
                fv,
                bv,
                free_vars(*a),
                bound_vars(*a),
                sigma,
                rho,
                avoid,
            );
            lemma_scope_mono(
                dt,
                I,
                env1,
                env2,
                fv,
                bv,
                free_vars(*b),
                bound_vars(*b),
                sigma,
                rho,
                avoid,
            );
            lemma_subst_eval_gen(dt, I, env1, env2, *a, sigma, rho, avoid);
            lemma_subst_eval_gen(dt, I, env1, env2, *b, sigma, rho, avoid);
        },
        Term::Not(a) => {
            lemma_subst_eval_gen(dt, I, env1, env2, *a, sigma, rho, avoid);
        },
        Term::Ite(c, a, b) => {
            let fv = free_vars(t);
            let bv = bound_vars(t);
            lemma_scope_mono(
                dt,
                I,
                env1,
                env2,
                fv,
                bv,
                free_vars(*c),
                bound_vars(*c),
                sigma,
                rho,
                avoid,
            );
            lemma_scope_mono(
                dt,
                I,
                env1,
                env2,
                fv,
                bv,
                free_vars(*a),
                bound_vars(*a),
                sigma,
                rho,
                avoid,
            );
            lemma_scope_mono(
                dt,
                I,
                env1,
                env2,
                fv,
                bv,
                free_vars(*b),
                bound_vars(*b),
                sigma,
                rho,
                avoid,
            );
            lemma_subst_eval_gen(dt, I, env1, env2, *c, sigma, rho, avoid);
            lemma_subst_eval_gen(dt, I, env1, env2, *a, sigma, rho, avoid);
            lemma_subst_eval_gen(dt, I, env1, env2, *b, sigma, rho, avoid);
        },
        Term::Forall(vars, body) | Term::Exists(vars, body) => {
            let rv = rename_binders(rho, vars);
            lemma_sorts_of_rename(rho, vars);
            lemma_subst_eval_binder(dt, I, env1, env2, t, vars, *body, sigma, rho, avoid);
            assert forall|vals: Seq<Value>|
                #![trigger bind(env1, rv, vals)]
                #![trigger bind(env2, vars, vals)]
                all_have_sort(dt, I, vals, sorts_of(vars)) ==> eval(
                    dt,
                    I,
                    bind(env1, rv, vals),
                    subst(*body, sigma, rho),
                ) == eval(dt, I, bind(env2, vars, vals), *body) by {
                if all_have_sort(dt, I, vals, sorts_of(vars)) {
                    lemma_subst_eval_binder_step(
                        dt,
                        I,
                        env1,
                        env2,
                        t,
                        vars,
                        *body,
                        sigma,
                        rho,
                        avoid,
                        vals,
                    );
                    lemma_subst_eval_gen(
                        dt,
                        I,
                        bind(env1, rv, vals),
                        bind(env2, vars, vals),
                        *body,
                        sigma,
                        rho,
                        avoid,
                    );
                }
            }
        },
        _ => {},
    }
}

/// The scope condition passes from a quantifier to its body.
pub proof fn lemma_subst_eval_binder(
    dt: DtSig,
    I: Interp,
    env1: Map<Sym, Value>,
    env2: Map<Sym, Value>,
    t: Term,
    vars: Seq<(Sym, Sort)>,
    body: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
    avoid: Set<Sym>,
)
    requires
        t == Term::Forall(vars, Box::new(body)) || t == Term::Exists(vars, Box::new(body)),
        scope_ok(free_vars(t), bound_vars(t), rho, avoid),
    ensures
        scope_ok(free_vars(body), bound_vars(body), rho, avoid),
{
    assert forall|x: Sym| #[trigger] free_vars(body).contains(x) implies rho.contains_key(x)
        || avoid.contains(x) by {
        if !binder_syms(vars).contains(x) {
            assert(free_vars(t).contains(x));
        } else {
            assert(bound_vars(t).contains(x));
        }
    }
    assert forall|x: Sym| #[trigger] bound_vars(body).contains(x) implies rho.contains_key(x) by {
        assert(bound_vars(t).contains(x));
    }
}

/// The environment relation passes from a quantifier to its body, for every
/// choice of values for the bound variables.
proof fn lemma_subst_eval_binder_step(
    dt: DtSig,
    I: Interp,
    env1: Map<Sym, Value>,
    env2: Map<Sym, Value>,
    t: Term,
    vars: Seq<(Sym, Sort)>,
    body: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
    avoid: Set<Sym>,
    vals: Seq<Value>,
)
    requires
        t == Term::Forall(vars, Box::new(body)) || t == Term::Exists(vars, Box::new(body)),
        renaming_ok(sigma, rho, avoid),
        scope_ok(free_vars(t), bound_vars(t), rho, avoid),
        subst_rel(dt, I, env1, env2, free_vars(t), sigma, rho),
        all_have_sort(dt, I, vals, sorts_of(vars)),
    ensures
        subst_rel(
            dt,
            I,
            bind(env1, rename_binders(rho, vars), vals),
            bind(env2, vars, vals),
            free_vars(body),
            sigma,
            rho,
        ),
{
    let rv = rename_binders(rho, vars);
    lemma_sorts_of_rename(rho, vars);
    assert(sorts_of(vars).len() == vars.len());
    // Every binder of `vars` is renamed.
    assert forall|i: int| 0 <= i < vars.len() implies #[trigger] rho.contains_key(vars[i].0) by {
        lemma_binder_syms(vars, vars[i].0);
        assert(bound_vars(t).contains(vars[i].0));
    }
    assert forall|x: Sym| #[trigger] free_vars(body).contains(x) implies (if rho.contains_key(x) {
        lookup(bind(env1, rv, vals), rho[x]) == lookup(bind(env2, vars, vals), x)
    } else if sigma.contains_key(x) {
        eval(dt, I, Map::empty(), sigma[x]) == lookup(bind(env2, vars, vals), x)
    } else {
        lookup(bind(env1, rv, vals), x) == lookup(bind(env2, vars, vals), x)
    }) by {
        lemma_binder_syms(vars, x);
        if !has_binder(vars, x) {
            assert(free_vars(t).contains(x));
        }
        if rho.contains_key(x) {
            assert forall|i: int|
                #![trigger rv[i], vars[i]]
                0 <= i < rv.len() implies (rv[i].0 == rho[x]) == (vars[i].0 == x) by {
                assert(rho.contains_key(vars[i].0));
                assert(rv[i].0 == rho[vars[i].0]);
            }
            lemma_bind_rel(env1, env2, rv, vars, vals, rho[x], x);
        } else {
            // `x` is not bound here, since every binder is renamed.
            if has_binder(vars, x) {
                let i = choose|i: int| 0 <= i < vars.len() && #[trigger] vars[i].0 == x;
                assert(rho.contains_key(vars[i].0));
            }
            if sigma.contains_key(x) {
                lemma_bind_rel(env2, env2, vars, vars, vals, x, x);
            } else {
                assert(avoid.contains(x));
                assert forall|i: int|
                    #![trigger rv[i], vars[i]]
                    0 <= i < rv.len() implies (rv[i].0 == x) == (vars[i].0 == x) by {
                    assert(rho.contains_key(vars[i].0));
                    assert(rv[i].0 == rho[vars[i].0]);
                    assert(!avoid.contains(rho[vars[i].0]));
                }
                lemma_bind_rel(env1, env2, rv, vars, vals, x, x);
            }
        }
    }
}

pub proof fn lemma_subst_eval_seq_gen(
    dt: DtSig,
    I: Interp,
    env1: Map<Sym, Value>,
    env2: Map<Sym, Value>,
    ts: Seq<Term>,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
    avoid: Set<Sym>,
    n: int,
)
    requires
        0 <= n <= ts.len(),
        renaming_ok(sigma, rho, avoid),
        scope_ok(
            free_vars_seq(ts, ts.len() as int),
            bound_vars_seq(ts, ts.len() as int),
            rho,
            avoid,
        ),
        subst_rel(dt, I, env1, env2, free_vars_seq(ts, ts.len() as int), sigma, rho),
    ensures
        eval_seq(dt, I, env1, subst_seq(ts, sigma, rho, ts.len() as int), n) == eval_seq(
            dt,
            I,
            env2,
            ts,
            n,
        ),
    decreases ts, n,
{
    if n > 0 {
        let len = ts.len() as int;
        lemma_subst_eval_seq_gen(dt, I, env1, env2, ts, sigma, rho, avoid, n - 1);
        lemma_subst_seq_index(ts, sigma, rho, len);
        lemma_vars_seq_index(ts, len);
        assert(free_vars(ts[n - 1]).subset_of(free_vars_seq(ts, len)));
        lemma_scope_mono(
            dt,
            I,
            env1,
            env2,
            free_vars_seq(ts, len),
            bound_vars_seq(ts, len),
            free_vars(ts[n - 1]),
            bound_vars(ts[n - 1]),
            sigma,
            rho,
            avoid,
        );
        lemma_subst_eval_gen(dt, I, env1, env2, ts[n - 1], sigma, rho, avoid);
        assert(subst_seq(ts, sigma, rho, len)[n - 1] == subst(ts[n - 1], sigma, rho));
    }
}

/// **The substitution lemma.** Substituting closed terms (and renaming the bound
/// variables as `rename_ok` allows) is the same as evaluating the original term
/// with the substituted variables bound to the terms' values.
pub proof fn lemma_subst_eval(
    dt: DtSig,
    I: Interp,
    env: Map<Sym, Value>,
    t: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
)
    requires
        rename_ok(t, sigma, rho),
        no_capture(t),
    ensures
        eval(dt, I, env, subst(t, sigma, rho)) == eval(dt, I, subst_env(dt, I, env, sigma), t),
{
    let avoid = free_vars(t);
    let env2 = subst_env(dt, I, env, sigma);
    assert(renaming_ok(sigma, rho, avoid));
    assert forall|x: Sym| #[trigger] free_vars(t).contains(x) implies !rho.contains_key(x) by {
        assert(!bound_vars(t).contains(x));
    }
    assert(subst_rel(dt, I, env, env2, free_vars(t), sigma, rho));
    lemma_subst_eval_gen(dt, I, env, env2, t, sigma, rho, avoid);
}

} // verus!
