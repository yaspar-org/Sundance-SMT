// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Sanity checks on the semantics: they are not vacuous, and the interpreted
//! operators mean what SMT-LIB says.

use crate::clauses::*;
use crate::denote::*;
use crate::instance::*;
use crate::semantics::*;
use crate::skolem::*;
use crate::subst::*;
use crate::syntax::*;
use crate::typing::*;
use vstd::prelude::*;

verus! {

/// `div`/`mod` by a non-zero constant are Euclidean.
pub proof fn lemma_euclid(a: int, b: int)
    requires
        b != 0,
    ensures
        a == b * euclid_div(a, b) + euclid_mod(a, b),
        0 <= euclid_mod(a, b) < (if b > 0 { b } else { -b }),
{
    if b > 0 {
        assert(0 <= a - b * (a / b) < b) by (nonlinear_arith) requires b > 0;
    } else {
        let nb = -b;
        assert(0 <= a - nb * (a / nb) < nb) by (nonlinear_arith) requires nb > 0;
        assert(b * (-(a / nb)) == nb * (a / nb)) by (nonlinear_arith) requires nb == -b;
    }
}

/// Distinct abstract symbols for the examples below. `Sym::Local` is used only
/// because distinctness is then immediate for the solver; any distinct symbols
/// would do.
pub open spec fn nsym(n: nat) -> Sym {
    Sym::Local(n)
}

pub open spec fn empty_sig() -> Sig {
    Sig {
        dt: DtSig { dts: Map::empty(), funs: Map::empty() },
        usorts: Set::empty(),
        funs: Map::empty().insert(nsym(0), FunDecl { args: seq![], ret: Sort::Bool }),
    }
}

pub open spec fn p() -> Term {
    Term::App(nsym(0), seq![])
}

/// `(and p (not p))` is unsatisfiable.
pub proof fn sanity_unsat()
    ensures
        !satisfiable(empty_sig(), seq![Term::And(seq![p(), Term::Not(Box::new(p()))])]),
{
    let sig = empty_sig();
    let f = Term::And(seq![p(), Term::Not(Box::new(p()))]);
    if satisfiable(sig, seq![f]) {
        let I = choose|I: Interp| wf_interp(sig, I) && models(sig, I, seq![f]);
        reveal(models);
        assert(seq![f][0] == f);
        let env = Map::<Sym, Value>::empty();
        let args = seq![p(), Term::Not(Box::new(p()))];
        reveal_with_fuel(eval_seq, 3);
        reveal_with_fuel(eval, 2);
        assert(args.len() == 2);
        assert(f == Term::And(args));
        assert(holds(sig.dt, I, f));
        let vs = eval_seq(sig.dt, I, env, args, 2);
        assert(as_bool(eval(sig.dt, I, env, f)));
        assert(forall|i: int| #![trigger vs[i]] 0 <= i < vs.len() ==> as_bool(vs[i]));
        assert(vs.len() == 2);
        let e = eval(sig.dt, I, env, p());
        assert(vs == seq![e, Value::Bool(!as_bool(e))]);
        assert(as_bool(vs[0]) && as_bool(vs[1]));
    }
}

/// `p` is satisfiable (so `satisfiable` is not trivially false).
pub proof fn sanity_sat()
    ensures
        satisfiable(empty_sig(), seq![p()]),
{
    let sig = empty_sig();
    let I = Interp {
        udom: |u: Sym| Set::<int>::empty(),
        fun: |f: Sym, args: Seq<Value>| Value::Bool(true),
        div0: |a: int| 0int,
        mod0: |a: int| 0int,
    };
    reveal(wf_interp);
    reveal(models);
    assert(seq![p()][0] == p());
    reveal_with_fuel(eval_seq, 1);
    assert(holds(sig.dt, I, p()));
    assert(models(sig, I, seq![p()]));
    assert(wf_interp(sig, I));
}

/// `(and p (not p))` is a well-sorted closed formula, so `well_sorted` is not
/// vacuously false.
pub proof fn sanity_well_sorted()
    ensures
        wf_formula(empty_sig(), Term::And(seq![p(), Term::Not(Box::new(p()))])),
{
    let sig = empty_sig();
    let senv = Map::<Sym, Sort>::empty();
    let args = seq![p(), Term::Not(Box::new(p()))];
    reveal_with_fuel(sort_seq, 3);
    assert(sorts_are(sort_seq(sig, senv, seq![], 0), seq![]));
    assert(sort_of(sig, senv, p()) == Some(Sort::Bool));
    assert(sort_of(sig, senv, Term::Not(Box::new(p()))) == Some(Sort::Bool));
    let os = sort_seq(sig, senv, args, 2);
    assert(os =~= seq![Some(Sort::Bool), Some(Sort::Bool)]);
}

/// `(declare-datatype List ((nil) (cons (head Int) (tail List))))`, with the symbols
/// List = `nsym(0)`, nil = 1, is-nil = 2, cons = 3, is-cons = 4, head = 5, tail = 6.
pub open spec fn list_sig() -> Sig {
    let nil = CtorDecl { name: nsym(1), tester: nsym(2), selectors: seq![], fields: seq![] };
    let cons = CtorDecl {
        name: nsym(3),
        tester: nsym(4),
        selectors: seq![nsym(5), nsym(6)],
        fields: seq![Sort::Int, Sort::Datatype(nsym(0))],
    };
    Sig {
        dt: DtSig {
            dts: Map::empty().insert(nsym(0), seq![nil, cons]),
            funs: Map::empty().insert(nsym(1), DtFun::Ctor { dt: nsym(0), ctor: 0 }).insert(
                nsym(2),
                DtFun::Test { dt: nsym(0), ctor: 0 },
            ).insert(nsym(3), DtFun::Ctor { dt: nsym(0), ctor: 1 }).insert(
                nsym(4),
                DtFun::Test { dt: nsym(0), ctor: 1 },
            ).insert(nsym(5), DtFun::Sel { dt: nsym(0), ctor: 1, field: 0 }).insert(
                nsym(6),
                DtFun::Sel { dt: nsym(0), ctor: 1, field: 1 },
            ),
        },
        usorts: Set::empty(),
        funs: Map::empty(),
    }
}

/// A recursive datatype satisfies `wf_sig`, so the well-foundedness condition
/// does not make `wf_sig` vacuous.
pub proof fn sanity_list_wf_sig()
    ensures
        wf_sig(list_sig()),
{
    let sig = list_sig();
    let dt = sig.dt;
    let rank = |d: Sym| 0nat;
    assert(ctor_ranked(dt, rank, nsym(0), 0));
    assert(dt_well_founded(dt, rank));
    assert forall|d: Sym, c: int| #![trigger dt.dts[d][c]]
        dt.dts.contains_key(d) && 0 <= c < dt.dts[d].len() implies {
            let decl = dt.dts[d][c];
            &&& dt.funs.contains_key(decl.name)
            &&& dt.funs[decl.name] == (DtFun::Ctor { dt: d, ctor: c as nat })
            &&& dt.funs.contains_key(decl.tester)
            &&& dt.funs[decl.tester] == (DtFun::Test { dt: d, ctor: c as nat })
            &&& decl.selectors.len() == decl.fields.len()
            &&& forall|j: int| #![trigger decl.selectors[j]]
                0 <= j < decl.selectors.len() ==> {
                    &&& dt.funs.contains_key(decl.selectors[j])
                    &&& dt.funs[decl.selectors[j]] == (DtFun::Sel {
                        dt: d,
                        ctor: c as nat,
                        field: j as nat,
                    })
                }
        } by {
        assert(d == nsym(0));
        if c == 1 {
            let decl = dt.dts[d][c];
            assert forall|j: int| #![trigger decl.selectors[j]] 0 <= j < decl.selectors.len()
                implies dt.funs.contains_key(decl.selectors[j]) && dt.funs[decl.selectors[j]]
                == (DtFun::Sel { dt: d, ctor: c as nat, field: j as nat }) by {
                assert(j == 0 || j == 1);
            }
        }
    }
    assert forall|d: Sym, c: int, j: int| #![trigger dt.dts[d][c].fields[j]]
        dt.dts.contains_key(d) && 0 <= c < dt.dts[d].len() && 0 <= j < dt.dts[d][c].fields.len()
        implies wf_sort(sig, dt.dts[d][c].fields[j]) by {
        assert(d == nsym(0) && c == 1);
        assert(j == 0 || j == 1);
    }
}

/// The preconditions of the instantiation lemma are satisfiable, including a
/// renamed inner binder: instantiating `x := 3` in
/// `(forall ((x Int)) (exists ((y Int)) (= y x)))`, renaming `y` to `z`, gives
/// `(exists ((z Int)) (= z 3))`.
pub proof fn sanity_instance(I: Interp)
    requires
        wf_interp(empty_sig(), I),
{
    let (x, y, z) = (nsym(0), nsym(1), nsym(2));
    let rank = |d: Sym| 0nat;
    assert(dt_well_founded(empty_sig().dt, rank));
    assert(wf_sig(empty_sig()));
    let inner = seq![(y, Sort::Int)];
    let eq = Term::Eq(Box::new(Term::Var(y)), Box::new(Term::Var(x)));
    let body = Term::Exists(inner, Box::new(eq));
    let vars = seq![(x, Sort::Int)];
    let sigma = map![x => Term::IntLit(3)];
    let rho = map![y => z];
    reveal_with_fuel(free_vars, 3);
    reveal_with_fuel(bound_vars, 3);
    reveal_with_fuel(subst, 3);
    assert(inner[0].0 == y);
    assert(vars[0].0 == x);
    assert(binder_syms(inner) =~= set![y]) by {
        assert forall|s: Sym| binder_syms(inner).contains(s) == (s == y) by {
            lemma_binder_syms(inner, s);
        }
    }
    assert(free_vars(eq) =~= set![y, x]);
    assert(bound_vars(eq) =~= Set::<Sym>::empty());
    assert(free_vars(body) =~= set![x]);
    assert(bound_vars(body) =~= set![y]);
    assert(closed(Term::IntLit(3)));
    assert(rename_ok(body, sigma, rho));
    assert(no_capture(body));
    assert(binder_syms(vars) =~= set![x]) by {
        assert forall|s: Sym| binder_syms(vars).contains(s) == (s == x) by {
            lemma_binder_syms(vars, s);
        }
    }
    assert(sigma.dom() =~= set![x]);
    assert(inst_ok(empty_sig(), vars, body, sigma));
    assert(wf_sorts(empty_sig(), vars));
    lemma_instance(empty_sig(), I, vars, body, sigma, rho);
    assert(rename_binders(rho, inner) =~= seq![(z, Sort::Int)]);
    assert(subst(eq, sigma, rho) == Term::Eq(Box::new(Term::Var(z)), Box::new(Term::IntLit(3))));
    assert(subst(body, sigma, rho) == Term::Exists(
        seq![(z, Sort::Int)],
        Box::new(Term::Eq(Box::new(Term::Var(z)), Box::new(Term::IntLit(3)))),
    ));
}

/// The preconditions of the guarded Skolem clause lemma are satisfiable: skolemizing
/// `(exists ((x Int)) (= x 3))` with the one fresh constant `k`, where literal 1 stands for
/// the quantifier and literal 2 for the skolemized body `(= k 3)`. The clause the lemma then
/// yields is `(or -1 2)`.
pub proof fn sanity_skolem() {
    let (x, k) = (nsym(1), nsym(3));
    let fresh = set![nsym(0)];
    let vars = seq![(x, Sort::Int)];
    let body = Term::Eq(Box::new(Term::Var(x)), Box::new(Term::IntLit(3)));
    let ks = seq![k];
    let sig = skolem_sig(empty_sig(), ks, vars);
    let q = quant(true, vars, body);
    let kterm = Term::App(k, seq![]);
    let sigma = map![x => kterm];
    let rho = Map::<Sym, Sym>::empty();
    let psi = Term::Eq(Box::new(kterm), Box::new(Term::IntLit(3)));
    let lits = Map::<nat, Term>::empty().insert(1, q).insert(2, psi);
    reveal_with_fuel(free_vars, 3);
    reveal_with_fuel(bound_vars, 3);
    reveal_with_fuel(subst, 3);
    reveal_with_fuel(sort_seq, 2);
    reveal_with_fuel(sort_of, 3);
    reveal_with_fuel(bind_sorts, 2);

    // The Skolem constant is fresh, so it extends the signature, and the extension is
    // still well formed.
    assert(vars[0] == (x, Sort::Int));
    assert(ks[0] == k);
    assert(sig_syms_in(empty_sig(), fresh));
    assert(fresh_for(fresh, ks));
    lemma_skolem_sig(empty_sig(), fresh, ks, vars);
    let rank = |d: Sym| 0nat;
    assert(dt_well_founded(sig.dt, rank));
    assert(wf_sig(sig));
    lemma_skolem_const_sort(empty_sig(), sig, ks, vars, 0);

    // The quantifier is a closed formula, and `sigma` instantiates its only binder with the
    // Skolem constant.
    let senv = Map::<Sym, Sort>::empty().insert(x, Sort::Int);
    assert(bind_sorts(Map::empty(), vars) == senv) by {
        assert(vars.drop_first().len() == 0);
    }
    assert(sort_of(sig, senv, body) == Some(Sort::Bool));
    assert(wf_formula(sig, q));
    assert(binder_syms(vars) =~= set![x]) by {
        assert forall|s: Sym| binder_syms(vars).contains(s) == (s == x) by {
            lemma_binder_syms(vars, s);
        }
    }
    assert(free_vars(kterm) =~= Set::<Sym>::empty());
    assert(free_vars(body) =~= set![x]);
    assert(bound_vars(body) =~= Set::<Sym>::empty());
    assert(sigma.dom() =~= set![x]);
    assert(inst_ok(sig, vars, body, sigma));
    assert(rename_ok(body, sigma, rho));
    assert(no_capture(body));

    // Both literals stand for the formulas they should, and the skolemized body is the
    // instance of the body under `sigma`.
    assert(lits[1nat] == q && lits[2nat] == psi);
    lemma_denotes_var(sig, lits, 1);
    lemma_denotes_var(sig, lits, 2);
    assert(subst(body, sigma, rho) == psi);
    assert forall|I: Interp| #![trigger holds(sig.dt, I, psi)]
        wf_interp(sig, I) implies holds(sig.dt, I, psi) == (holds(
        sig.dt,
        I,
        subst(body, sigma, rho),
    ) == true) by {}

    lemma_skolem_clause(sig, lits, true, vars, body, sigma, rho, ks, 1, 2, psi);
    assert(skolem_cond_clause(sig, q, ks, lits, seq![-1int, 2int]));
}

} // verus!
