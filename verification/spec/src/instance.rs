// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Quantifier instances.
//!
//! * `lemma_subst_sort`: substitution preserves sorts (the typing counterpart of
//!   `subst::lemma_subst_eval`). With it, an instance of a well-sorted quantifier is a
//!   well-sorted formula (`lemma_instance_sort`).
//! * `lemma_instance`: `(forall x̄ body)` implies every instance `body[sigma]`, and every
//!   instance implies `(exists x̄ body)`.
//! * `lemma_instance_clause`: the clause Sundance emits for an instance, `¬Q ∨ ψ` (for
//!   `Q = ∀x̄.body`, `ψ ≡ body[sigma]`) or `Q ∨ ψ` (for `Q = ∃x̄.body`, `ψ ≡ ¬body[sigma]`),
//!   is valid.
//!
//! The substitution `sigma` need not cover every binder: Sundance drops the bound variables
//! that do not occur in the body (`inst_ok`). Those take an arbitrary value of their sort
//! (`typing::inhabitant`), which is why `wf_sig` is needed.

use crate::clauses::*;
use crate::denote::*;
use crate::semantics::*;
use crate::subst::*;
use crate::syntax::*;
use crate::typing::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Substitution preserves sorts
// ---------------------------------------------------------------------------

/// The sort of variable `x` in `senv` (what `sort_of` returns for `Var(x)`).
pub open spec fn sort_lookup(senv: SortEnv, x: Sym) -> Option<Sort> {
    if senv.contains_key(x) {
        Some(senv[x])
    } else {
        None
    }
}

/// `senv1` and `senv2` agree on the variables in `fv`.
pub open spec fn senv_agree(senv1: SortEnv, senv2: SortEnv, fv: Set<Sym>) -> bool {
    forall|x: Sym| #[trigger] fv.contains(x) ==> sort_lookup(senv1, x) == sort_lookup(senv2, x)
}

proof fn lemma_senv_agree_mono(senv1: SortEnv, senv2: SortEnv, fv: Set<Sym>, fv2: Set<Sym>)
    requires
        fv2.subset_of(fv),
        senv_agree(senv1, senv2, fv),
    ensures
        senv_agree(senv1, senv2, fv2),
{
    assert forall|x: Sym| #[trigger] fv2.contains(x) implies fv.contains(x) by {}
}

/// The sort-level counterpart of `subst::lemma_bind_rel`.
pub proof fn lemma_bind_sorts_rel(
    senv1: SortEnv,
    senv2: SortEnv,
    vars1: Seq<(Sym, Sort)>,
    vars2: Seq<(Sym, Sort)>,
    y1: Sym,
    y2: Sym,
)
    requires
        vars1.len() == vars2.len(),
        forall|i: int|
            #![trigger vars1[i], vars2[i]]
            0 <= i < vars1.len() ==> (vars1[i].0 == y1) == (vars2[i].0 == y2) && vars1[i].1
                == vars2[i].1,
    ensures
        has_binder(vars2, y2) ==> sort_lookup(bind_sorts(senv1, vars1), y1) == sort_lookup(
            bind_sorts(senv2, vars2),
            y2,
        ),
        !has_binder(vars2, y2) ==> sort_lookup(bind_sorts(senv1, vars1), y1) == sort_lookup(
            senv1,
            y1,
        ) && sort_lookup(bind_sorts(senv2, vars2), y2) == sort_lookup(senv2, y2),
    decreases vars1.len(),
{
    if vars1.len() > 0 {
        let e1 = senv1.insert(vars1[0].0, vars1[0].1);
        let e2 = senv2.insert(vars2[0].0, vars2[0].1);
        let r1 = vars1.drop_first();
        let r2 = vars2.drop_first();
        assert forall|i: int|
            #![trigger r1[i], r2[i]]
            0 <= i < r1.len() implies (r1[i].0 == y1) == (r2[i].0 == y2) && r1[i].1 == r2[i].1 by {
            assert(r1[i] == vars1[i + 1]);
            assert(r2[i] == vars2[i + 1]);
        }
        lemma_bind_sorts_rel(e1, e2, r1, r2, y1, y2);
        assert((vars1[0].0 == y1) == (vars2[0].0 == y2) && vars1[0].1 == vars2[0].1);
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

/// The sort-level counterpart of `subst::lemma_bind_fn`.
pub proof fn lemma_bind_sorts_fn(
    senv: SortEnv,
    vars: Seq<(Sym, Sort)>,
    h: spec_fn(Sym) -> Sort,
    dom: Set<Sym>,
    y: Sym,
)
    requires
        forall|i: int|
            #![trigger vars[i]]
            0 <= i < vars.len() && dom.contains(vars[i].0) ==> vars[i].1 == h(vars[i].0),
        dom.contains(y),
    ensures
        sort_lookup(bind_sorts(senv, vars), y) == if has_binder(vars, y) {
            Some(h(y))
        } else {
            sort_lookup(senv, y)
        },
    decreases vars.len(),
{
    if vars.len() > 0 {
        let e = senv.insert(vars[0].0, vars[0].1);
        let r = vars.drop_first();
        assert forall|i: int|
            #![trigger r[i]]
            0 <= i < r.len() && dom.contains(r[i].0) implies r[i].1 == h(r[i].0) by {
            assert(r[i] == vars[i + 1]);
        }
        lemma_bind_sorts_fn(e, r, h, dom, y);
        if vars[0].0 == y {
            assert(vars[0].1 == h(vars[0].0));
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

/// The sort of a term depends only on the sorts of its free variables.
pub proof fn lemma_sort_env_agree(sig: Sig, senv1: SortEnv, senv2: SortEnv, t: Term)
    requires
        senv_agree(senv1, senv2, free_vars(t)),
    ensures
        sort_of(sig, senv1, t) == sort_of(sig, senv2, t),
    decreases t,
{
    match t {
        Term::Var(x) => {
            assert(free_vars(t).contains(x));
        },
        Term::App(_, args) | Term::Arith(_, args) | Term::Distinct(args) | Term::And(args)
        | Term::Or(args) | Term::Xor(args) => {
            lemma_sort_seq_env_agree(sig, senv1, senv2, args, args.len() as int);
        },
        Term::Implies(hs, c) => {
            lemma_senv_agree_mono(senv1, senv2, free_vars(t), free_vars_seq(hs, hs.len() as int));
            lemma_senv_agree_mono(senv1, senv2, free_vars(t), free_vars(*c));
            lemma_sort_seq_env_agree(sig, senv1, senv2, hs, hs.len() as int);
            lemma_sort_env_agree(sig, senv1, senv2, *c);
        },
        Term::Eq(a, b) => {
            lemma_senv_agree_mono(senv1, senv2, free_vars(t), free_vars(*a));
            lemma_senv_agree_mono(senv1, senv2, free_vars(t), free_vars(*b));
            lemma_sort_env_agree(sig, senv1, senv2, *a);
            lemma_sort_env_agree(sig, senv1, senv2, *b);
        },
        Term::Not(a) => {
            lemma_sort_env_agree(sig, senv1, senv2, *a);
        },
        Term::Ite(c, a, b) => {
            lemma_senv_agree_mono(senv1, senv2, free_vars(t), free_vars(*c));
            lemma_senv_agree_mono(senv1, senv2, free_vars(t), free_vars(*a));
            lemma_senv_agree_mono(senv1, senv2, free_vars(t), free_vars(*b));
            lemma_sort_env_agree(sig, senv1, senv2, *c);
            lemma_sort_env_agree(sig, senv1, senv2, *a);
            lemma_sort_env_agree(sig, senv1, senv2, *b);
        },
        Term::Forall(vars, body) | Term::Exists(vars, body) => {
            let b1 = bind_sorts(senv1, vars);
            let b2 = bind_sorts(senv2, vars);
            assert forall|x: Sym| #[trigger] free_vars(*body).contains(x) implies sort_lookup(b1, x)
                == sort_lookup(b2, x) by {
                lemma_bind_sorts_rel(senv1, senv2, vars, vars, x, x);
                lemma_binder_syms(vars, x);
                if !has_binder(vars, x) {
                    assert(free_vars(t).contains(x));
                }
            }
            lemma_sort_env_agree(sig, b1, b2, *body);
        },
        _ => {},
    }
}

pub proof fn lemma_sort_seq_env_agree(
    sig: Sig,
    senv1: SortEnv,
    senv2: SortEnv,
    ts: Seq<Term>,
    n: int,
)
    requires
        0 <= n <= ts.len(),
        senv_agree(senv1, senv2, free_vars_seq(ts, ts.len() as int)),
    ensures
        sort_seq(sig, senv1, ts, n) == sort_seq(sig, senv2, ts, n),
    decreases ts, n,
{
    if n > 0 {
        lemma_sort_seq_env_agree(sig, senv1, senv2, ts, n - 1);
        lemma_vars_seq_index(ts, ts.len() as int);
        assert(free_vars(ts[n - 1]).subset_of(free_vars_seq(ts, ts.len() as int)));
        lemma_senv_agree_mono(
            senv1,
            senv2,
            free_vars_seq(ts, ts.len() as int),
            free_vars(ts[n - 1]),
        );
        lemma_sort_env_agree(sig, senv1, senv2, ts[n - 1]);
    }
}

/// A closed term has the same sort in every sort environment.
pub proof fn lemma_sort_closed(sig: Sig, senv: SortEnv, t: Term)
    requires
        closed(t),
    ensures
        sort_of(sig, senv, t) == sort_of(sig, Map::empty(), t),
{
    lemma_sort_env_agree(sig, senv, Map::empty(), t);
}

/// The sort-level counterpart of `subst::subst_rel`.
pub open spec fn sort_subst_rel(
    sig: Sig,
    senv1: SortEnv,
    senv2: SortEnv,
    fv: Set<Sym>,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
) -> bool {
    forall|x: Sym| #[trigger]
        fv.contains(x) ==> if rho.contains_key(x) {
            sort_lookup(senv1, rho[x]) == sort_lookup(senv2, x)
        } else if sigma.contains_key(x) {
            sort_of(sig, Map::empty(), sigma[x]) == sort_lookup(senv2, x)
        } else {
            sort_lookup(senv1, x) == sort_lookup(senv2, x)
        }
}

proof fn lemma_sort_rel_mono(
    sig: Sig,
    senv1: SortEnv,
    senv2: SortEnv,
    fv: Set<Sym>,
    fv2: Set<Sym>,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
)
    requires
        fv2.subset_of(fv),
        sort_subst_rel(sig, senv1, senv2, fv, sigma, rho),
    ensures
        sort_subst_rel(sig, senv1, senv2, fv2, sigma, rho),
{
    assert forall|x: Sym| #[trigger] fv2.contains(x) implies fv.contains(x) by {}
}

/// The conditions of the general lemma pass to a subterm with fewer free and bound
/// variables.
proof fn lemma_sort_child(
    sig: Sig,
    senv1: SortEnv,
    senv2: SortEnv,
    t: Term,
    c: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
    avoid: Set<Sym>,
)
    requires
        free_vars(c).subset_of(free_vars(t)),
        bound_vars(c).subset_of(bound_vars(t)),
        scope_ok(free_vars(t), bound_vars(t), rho, avoid),
        sort_subst_rel(sig, senv1, senv2, free_vars(t), sigma, rho),
    ensures
        scope_ok(free_vars(c), bound_vars(c), rho, avoid),
        sort_subst_rel(sig, senv1, senv2, free_vars(c), sigma, rho),
{
    assert forall|x: Sym| #[trigger] free_vars(c).contains(x) implies free_vars(t).contains(x) by {}
    assert forall|x: Sym| #[trigger] bound_vars(c).contains(x) implies bound_vars(t).contains(
        x,
    ) by {}
}

/// Substitution preserves sorts, in the general form (two sort environments related by
/// `sort_subst_rel`), by induction on the term.
pub proof fn lemma_subst_sort_gen(
    sig: Sig,
    senv1: SortEnv,
    senv2: SortEnv,
    t: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
    avoid: Set<Sym>,
)
    requires
        renaming_ok(sigma, rho, avoid),
        scope_ok(free_vars(t), bound_vars(t), rho, avoid),
        sort_subst_rel(sig, senv1, senv2, free_vars(t), sigma, rho),
    ensures
        sort_of(sig, senv1, subst(t, sigma, rho)) == sort_of(sig, senv2, t),
    decreases t,
{
    match t {
        Term::Var(x) => {
            assert(free_vars(t).contains(x));
            if !rho.contains_key(x) && sigma.contains_key(x) {
                lemma_sort_closed(sig, senv1, sigma[x]);
            }
        },
        Term::App(_, args) | Term::Arith(_, args) | Term::Distinct(args) | Term::And(args)
        | Term::Or(args) | Term::Xor(args) => {
            lemma_subst_seq_index(args, sigma, rho, args.len() as int);
            lemma_subst_sort_seq_gen(sig, senv1, senv2, args, sigma, rho, avoid, args.len() as int);
        },
        Term::Implies(hs, c) => {
            lemma_scope_mono(
                sig.dt,
                arbitrary(),
                Map::empty(),
                Map::empty(),
                free_vars(t),
                bound_vars(t),
                free_vars_seq(hs, hs.len() as int),
                bound_vars_seq(hs, hs.len() as int),
                Map::empty(),
                rho,
                avoid,
            );
            lemma_sort_rel_mono(
                sig,
                senv1,
                senv2,
                free_vars(t),
                free_vars_seq(hs, hs.len() as int),
                sigma,
                rho,
            );
            lemma_sort_child(sig, senv1, senv2, t, *c, sigma, rho, avoid);
            lemma_subst_seq_index(hs, sigma, rho, hs.len() as int);
            lemma_subst_sort_seq_gen(sig, senv1, senv2, hs, sigma, rho, avoid, hs.len() as int);
            lemma_subst_sort_gen(sig, senv1, senv2, *c, sigma, rho, avoid);
        },
        Term::Eq(a, b) => {
            lemma_sort_child(sig, senv1, senv2, t, *a, sigma, rho, avoid);
            lemma_sort_child(sig, senv1, senv2, t, *b, sigma, rho, avoid);
            lemma_subst_sort_gen(sig, senv1, senv2, *a, sigma, rho, avoid);
            lemma_subst_sort_gen(sig, senv1, senv2, *b, sigma, rho, avoid);
        },
        Term::Not(a) => {
            lemma_subst_sort_gen(sig, senv1, senv2, *a, sigma, rho, avoid);
        },
        Term::Ite(c, a, b) => {
            lemma_sort_child(sig, senv1, senv2, t, *c, sigma, rho, avoid);
            lemma_sort_child(sig, senv1, senv2, t, *a, sigma, rho, avoid);
            lemma_sort_child(sig, senv1, senv2, t, *b, sigma, rho, avoid);
            lemma_subst_sort_gen(sig, senv1, senv2, *c, sigma, rho, avoid);
            lemma_subst_sort_gen(sig, senv1, senv2, *a, sigma, rho, avoid);
            lemma_subst_sort_gen(sig, senv1, senv2, *b, sigma, rho, avoid);
        },
        Term::Forall(vars, body) | Term::Exists(vars, body) => {
            let rv = rename_binders(rho, vars);
            lemma_sorts_of_rename(rho, vars);
            lemma_subst_eval_binder(
                sig.dt,
                arbitrary(),
                Map::empty(),
                Map::empty(),
                t,
                vars,
                *body,
                Map::empty(),
                rho,
                avoid,
            );
            assert(wf_sorts(sig, rv) == wf_sorts(sig, vars)) by {
                if wf_sorts(sig, vars) {
                    assert forall|i: int| #![trigger rv[i]] 0 <= i < rv.len() implies wf_sort(
                        sig,
                        rv[i].1,
                    ) by {
                        assert(wf_sort(sig, vars[i].1));
                    }
                }
                if wf_sorts(sig, rv) {
                    assert forall|i: int| #![trigger vars[i]] 0 <= i < vars.len() implies wf_sort(
                        sig,
                        vars[i].1,
                    ) by {
                        assert(wf_sort(sig, rv[i].1));
                    }
                }
            }
            lemma_subst_sort_binder_step(sig, senv1, senv2, t, vars, *body, sigma, rho, avoid);
            lemma_subst_sort_gen(
                sig,
                bind_sorts(senv1, rv),
                bind_sorts(senv2, vars),
                *body,
                sigma,
                rho,
                avoid,
            );
        },
        _ => {},
    }
}

/// The sort relation passes from a quantifier to its body.
proof fn lemma_subst_sort_binder_step(
    sig: Sig,
    senv1: SortEnv,
    senv2: SortEnv,
    t: Term,
    vars: Seq<(Sym, Sort)>,
    body: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
    avoid: Set<Sym>,
)
    requires
        t == Term::Forall(vars, Box::new(body)) || t == Term::Exists(vars, Box::new(body)),
        renaming_ok(sigma, rho, avoid),
        scope_ok(free_vars(t), bound_vars(t), rho, avoid),
        sort_subst_rel(sig, senv1, senv2, free_vars(t), sigma, rho),
    ensures
        sort_subst_rel(
            sig,
            bind_sorts(senv1, rename_binders(rho, vars)),
            bind_sorts(senv2, vars),
            free_vars(body),
            sigma,
            rho,
        ),
{
    let rv = rename_binders(rho, vars);
    let b1 = bind_sorts(senv1, rv);
    let b2 = bind_sorts(senv2, vars);
    lemma_sorts_of_rename(rho, vars);
    assert forall|i: int| 0 <= i < vars.len() implies #[trigger] rho.contains_key(vars[i].0) by {
        lemma_binder_syms(vars, vars[i].0);
        assert(bound_vars(t).contains(vars[i].0));
    }
    assert forall|x: Sym| #[trigger] free_vars(body).contains(x) implies (if rho.contains_key(x) {
        sort_lookup(b1, rho[x]) == sort_lookup(b2, x)
    } else if sigma.contains_key(x) {
        sort_of(sig, Map::empty(), sigma[x]) == sort_lookup(b2, x)
    } else {
        sort_lookup(b1, x) == sort_lookup(b2, x)
    }) by {
        lemma_binder_syms(vars, x);
        if !has_binder(vars, x) {
            assert(free_vars(t).contains(x));
        }
        if rho.contains_key(x) {
            assert forall|i: int|
                #![trigger rv[i], vars[i]]
                0 <= i < rv.len() implies (rv[i].0 == rho[x]) == (vars[i].0 == x) && rv[i].1
                == vars[i].1 by {
                assert(rho.contains_key(vars[i].0));
                assert(rv[i].0 == rho[vars[i].0]);
            }
            lemma_bind_sorts_rel(senv1, senv2, rv, vars, rho[x], x);
        } else {
            if has_binder(vars, x) {
                let i = choose|i: int| 0 <= i < vars.len() && #[trigger] vars[i].0 == x;
                assert(rho.contains_key(vars[i].0));
            }
            if sigma.contains_key(x) {
                lemma_bind_sorts_rel(senv2, senv2, vars, vars, x, x);
            } else {
                assert(avoid.contains(x));
                assert forall|i: int|
                    #![trigger rv[i], vars[i]]
                    0 <= i < rv.len() implies (rv[i].0 == x) == (vars[i].0 == x) && rv[i].1
                    == vars[i].1 by {
                    assert(rho.contains_key(vars[i].0));
                    assert(rv[i].0 == rho[vars[i].0]);
                    assert(!avoid.contains(rho[vars[i].0]));
                }
                lemma_bind_sorts_rel(senv1, senv2, rv, vars, x, x);
            }
        }
    }
}

pub proof fn lemma_subst_sort_seq_gen(
    sig: Sig,
    senv1: SortEnv,
    senv2: SortEnv,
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
        sort_subst_rel(sig, senv1, senv2, free_vars_seq(ts, ts.len() as int), sigma, rho),
    ensures
        sort_seq(sig, senv1, subst_seq(ts, sigma, rho, ts.len() as int), n) == sort_seq(
            sig,
            senv2,
            ts,
            n,
        ),
    decreases ts, n,
{
    if n > 0 {
        let len = ts.len() as int;
        lemma_subst_sort_seq_gen(sig, senv1, senv2, ts, sigma, rho, avoid, n - 1);
        lemma_subst_seq_index(ts, sigma, rho, len);
        lemma_vars_seq_index(ts, len);
        assert(free_vars(ts[n - 1]).subset_of(free_vars_seq(ts, len)));
        lemma_scope_mono(
            sig.dt,
            arbitrary(),
            Map::empty(),
            Map::empty(),
            free_vars_seq(ts, len),
            bound_vars_seq(ts, len),
            free_vars(ts[n - 1]),
            bound_vars(ts[n - 1]),
            Map::empty(),
            rho,
            avoid,
        );
        lemma_sort_rel_mono(sig, senv1, senv2, free_vars_seq(ts, len), free_vars(ts[n - 1]), sigma, rho);
        lemma_subst_sort_gen(sig, senv1, senv2, ts[n - 1], sigma, rho, avoid);
        assert(subst_seq(ts, sigma, rho, len)[n - 1] == subst(ts[n - 1], sigma, rho));
    }
}

// ---------------------------------------------------------------------------
// Instances
// ---------------------------------------------------------------------------

/// `sigma` instantiates (some of) the binders `vars` of a quantifier with body `body`: it maps
/// only binders, every free variable of the body is mapped, and each substituted term is a
/// closed term of its binder's sort.
pub open spec fn inst_ok(sig: Sig, vars: Seq<(Sym, Sort)>, body: Term, sigma: Map<Sym, Term>) -> bool {
    &&& sigma.dom().subset_of(binder_syms(vars))
    &&& free_vars(body).subset_of(sigma.dom())
    &&& forall|i: int|
        #![trigger vars[i]]
        0 <= i < vars.len() && sigma.contains_key(vars[i].0) ==> well_sorted(
            sig,
            Map::empty(),
            sigma[vars[i].0],
            vars[i].1,
        )
}

/// The value given to binder `p`: that of its substituted term, or any value of its sort.
pub open spec fn inst_val(sig: Sig, I: Interp, sigma: Map<Sym, Term>, p: (Sym, Sort)) -> Value {
    if sigma.contains_key(p.0) {
        eval(sig.dt, I, Map::empty(), sigma[p.0])
    } else {
        inhabitant(sig, I, p.1)
    }
}

pub open spec fn inst_vals(sig: Sig, I: Interp, vars: Seq<(Sym, Sort)>, sigma: Map<Sym, Term>) -> Seq<
    Value,
> {
    vars.map_values(|p: (Sym, Sort)| inst_val(sig, I, sigma, p))
}

/// The quantifier `Q x̄. body` (`exists` if `is_exists`).
pub open spec fn quant(is_exists: bool, vars: Seq<(Sym, Sort)>, body: Term) -> Term {
    if is_exists {
        Term::Exists(vars, Box::new(body))
    } else {
        Term::Forall(vars, Box::new(body))
    }
}

/// An instance of a well-sorted quantifier is a well-sorted formula.
pub proof fn lemma_instance_sort(
    sig: Sig,
    vars: Seq<(Sym, Sort)>,
    body: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
)
    requires
        inst_ok(sig, vars, body, sigma),
        rename_ok(body, sigma, rho),
        no_capture(body),
    ensures
        sort_of(sig, Map::empty(), subst(body, sigma, rho)) == sort_of(
            sig,
            bind_sorts(Map::empty(), vars),
            body,
        ),
{
    let avoid = free_vars(body);
    let senv2 = bind_sorts(Map::<Sym, Sort>::empty(), vars);
    let h = |x: Sym| sort_of(sig, Map::empty(), sigma[x])->0;
    assert(renaming_ok(sigma, rho, avoid));
    assert forall|x: Sym| #[trigger] free_vars(body).contains(x) implies !rho.contains_key(x) by {
        assert(!bound_vars(body).contains(x));
    }
    assert forall|i: int|
        #![trigger vars[i]]
        0 <= i < vars.len() && sigma.dom().contains(vars[i].0) implies vars[i].1 == h(
        vars[i].0,
    ) by {}
    assert forall|x: Sym| #[trigger] free_vars(body).contains(x) implies sort_of(
        sig,
        Map::empty(),
        sigma[x],
    ) == sort_lookup(senv2, x) by {
        assert(sigma.dom().contains(x));
        lemma_bind_sorts_fn(Map::empty(), vars, h, sigma.dom(), x);
        lemma_binder_syms(vars, x);
        let i = choose|i: int| 0 <= i < vars.len() && #[trigger] vars[i].0 == x;
        assert(well_sorted(sig, Map::empty(), sigma[vars[i].0], vars[i].1));
    }
    assert(sort_subst_rel(sig, Map::empty(), senv2, free_vars(body), sigma, rho));
    lemma_subst_sort_gen(sig, Map::empty(), senv2, body, sigma, rho, avoid);
}

/// **Instantiation.** The instance `body[sigma]` of `Q x̄. body` has the value of `body` with
/// `x̄` bound to `inst_vals`, which have the binders' sorts. So `(forall x̄ body)` implies every
/// instance, and every instance implies `(exists x̄ body)`.
pub proof fn lemma_instance(
    sig: Sig,
    I: Interp,
    vars: Seq<(Sym, Sort)>,
    body: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
)
    requires
        wf_sig(sig),
        wf_interp(sig, I),
        wf_sorts(sig, vars),
        inst_ok(sig, vars, body, sigma),
        rename_ok(body, sigma, rho),
        no_capture(body),
    ensures
        all_have_sort(sig.dt, I, inst_vals(sig, I, vars, sigma), sorts_of(vars)),
        holds(sig.dt, I, subst(body, sigma, rho)) == as_bool(
            eval(sig.dt, I, bind(Map::empty(), vars, inst_vals(sig, I, vars, sigma)), body),
        ),
        holds(sig.dt, I, Term::Forall(vars, Box::new(body))) ==> holds(
            sig.dt,
            I,
            subst(body, sigma, rho),
        ),
        holds(sig.dt, I, subst(body, sigma, rho)) ==> holds(
            sig.dt,
            I,
            Term::Exists(vars, Box::new(body)),
        ),
{
    let dt = sig.dt;
    let empty = Map::<Sym, Value>::empty();
    let vals = inst_vals(sig, I, vars, sigma);
    let g = |x: Sym| eval(dt, I, empty, sigma[x]);
    let env_s = subst_env(dt, I, empty, sigma);
    let env_b = bind(empty, vars, vals);
    assert(sorts_of(vars).len() == vars.len());
    assert forall|i: int| #![trigger vals[i]] 0 <= i < vals.len() implies has_sort(
        dt,
        I,
        vals[i],
        sorts_of(vars)[i],
    ) by {
        let (xi, si) = vars[i];
        assert(vals[i] == inst_val(sig, I, sigma, vars[i]));
        if sigma.contains_key(xi) {
            lemma_eval_has_sort(sig, I, empty, Map::empty(), sigma[xi], si);
        } else {
            assert(wf_sort(sig, si));
            lemma_sort_inhabited(sig, I, si);
        }
    }
    lemma_subst_eval(dt, I, empty, body, sigma, rho);
    assert forall|x: Sym| #[trigger] free_vars(body).contains(x) implies lookup(env_s, x) == lookup(
        env_b,
        x,
    ) by {
        assert(sigma.dom().contains(x));
        assert forall|i: int|
            #![trigger vals[i]]
            0 <= i < vals.len() && sigma.dom().contains(vars[i].0) implies vals[i] == g(
            vars[i].0,
        ) by {
            assert(vals[i] == inst_val(sig, I, sigma, vars[i]));
        }
        lemma_bind_fn(empty, vars, vals, g, sigma.dom(), x);
        lemma_binder_syms(vars, x);
    }
    lemma_eval_env_agree(dt, I, env_s, env_b, body);
    assert(env_b == bind(empty, vars, vals));
}

/// **The instance clause is valid.** `lq` stands for the quantifier `Q x̄. body`, and `lv`
/// for a formula `psi` that has the truth value of the instance (for `forall`) or of its
/// negation (for `exists`). Then `¬lq ∨ lv` (for `forall`) or `lq ∨ lv` (for `exists`) is
/// valid. The quantifier is well-sorted in the viewing signature `vsig`, which `sig` extends.
pub proof fn lemma_instance_clause(
    vsig: Sig,
    sig: Sig,
    lits: LitMap,
    is_exists: bool,
    vars: Seq<(Sym, Sort)>,
    body: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
    lq: Lit,
    lv: Lit,
    psi: Term,
)
    requires
        sig_extends(vsig, sig),
        wf_sig(sig),
        wf_formula(vsig, quant(is_exists, vars, body)),
        inst_ok(vsig, vars, body, sigma),
        rename_ok(body, sigma, rho),
        no_capture(body),
        lit_denotes(sig, lits, lq, quant(is_exists, vars, body)),
        lit_denotes(sig, lits, lv, psi),
        forall|I: Interp|
            #![trigger holds(vsig.dt, I, psi)]
            wf_interp(vsig, I) ==> holds(vsig.dt, I, psi) == (holds(
                vsig.dt,
                I,
                subst(body, sigma, rho),
            ) != is_exists),
    ensures
        valid_clause(sig, lits, seq![if is_exists { lq } else { -lq }, lv]),
{
    let c = seq![if is_exists { lq } else { -lq }, lv];
    // Lift the typing facts from `vsig` to `sig`.
    assert(wf_sorts(vsig, vars));
    assert(wf_sorts(sig, vars)) by {
        assert forall|i: int| #![trigger vars[i]] 0 <= i < vars.len() implies wf_sort(
            sig,
            vars[i].1,
        ) by {
            assert(wf_sort(vsig, vars[i].1));
        }
    }
    assert(inst_ok(sig, vars, body, sigma)) by {
        assert forall|i: int|
            #![trigger vars[i]]
            0 <= i < vars.len() && sigma.contains_key(vars[i].0) implies well_sorted(
            sig,
            Map::empty(),
            sigma[vars[i].0],
            vars[i].1,
        ) by {
            assert(well_sorted(vsig, Map::empty(), sigma[vars[i].0], vars[i].1));
            lemma_sort_of_extends(vsig, sig, Map::empty(), sigma[vars[i].0]);
        }
    }
    assert(clause_mapped(lits, c)) by {
        assert(c[0] == (if is_exists { lq } else { -lq }));
        assert(c[1] == lv);
    }
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, lits),
        c,
    ) by {
        let a = induced(sig.dt, I, lits);
        lemma_wf_interp_mono(vsig, sig, I);
        lemma_instance(sig, I, vars, body, sigma, rho);
        assert(lit_true(a, lq) == holds(sig.dt, I, quant(is_exists, vars, body)));
        assert(lit_true(a, lv) == holds(sig.dt, I, psi));
        assert(holds(vsig.dt, I, psi) == (holds(vsig.dt, I, subst(body, sigma, rho)) != is_exists));
        if lit_true(a, lv) {
            assert(lit_true(a, c[1]));
        } else {
            assert(lit_true(a, c[0]));
        }
    }
}

} // verus!
