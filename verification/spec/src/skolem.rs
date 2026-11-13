// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Skolemization preserves `db_sound`.
//!
//! Sundance skolemizes a closed quantifier `q` whose literal is assigned so that
//! it has existential force: `(exists x̄. φ)` assigned true, or `(forall x̄. φ)`
//! assigned false (`quantifiers/quantifier.rs`, `quantifiers/skolem.rs`). It
//! declares one fresh constant `k_i` per bound variable (`declare-const`, so
//! Skolem symbols are always constants) and adds clauses guarded by the
//! quantifier literal that encode `φ[k̄/x̄]` (or `¬φ[k̄/x̄]`).
//!
//! The step lemma is stated **semantically**: the new clauses must hold in
//! every well-formed interpretation of the extended signature in which the
//! Skolem constants are witnesses of `q`, which `skolem_chosen` defines. This
//! keeps the lemma independent of the term representation. At the call site
//!, the substitution lemma turns `eval(φ[k̄/x̄])` into
//! `eval(φ, x̄ := k̄)` and so discharges the precondition for the guarded
//! clause. Tseitin definitions of the instance body also satisfy it, because
//! they hold in every interpretation.
//!
//! The proof re-chooses the Skolem constants in the model that `db_sound`
//! provides. That is sound because nothing already in the database, and nothing
//! in the input, mentions a symbol outside the old signature (symbol irrelevance,
//! `lemma_eval_agree`). When `q` does not have existential force, the constants
//! are given arbitrary values of their sorts, which exist by `lemma_sort_inhabited`
//!.

use crate::clauses::*;
use crate::denote::*;
use crate::instance::*;
use crate::semantics::*;
use crate::soundness::*;
use crate::subst::*;
use crate::syntax::*;
use crate::typing::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Well-formedness of the ghost state
// ---------------------------------------------------------------------------

/// Every SAT variable stands for a closed, well-sorted formula of `sig`.
pub open spec fn lits_wf(sig: Sig, lits: LitMap) -> bool {
    forall|v: nat| #[trigger] lits.contains_key(v) ==> wf_formula(sig, lits[v])
}

/// The input assertions are closed, well-sorted formulas of `sig0` (from the
/// trusted yaspar typechecker).
pub open spec fn inputs_wf(sig0: Sig, F: Seq<Term>) -> bool {
    forall|i: int| #![trigger F[i]] 0 <= i < F.len() ==> wf_formula(sig0, F[i])
}

/// The well-formedness part of the ghost invariant. Together with `db_sound`
/// it is what `lemma_add_skolem` needs.
pub open spec fn ghost_wf(sig0: Sig, F: Seq<Term>, sig: Sig, lits: LitMap) -> bool {
    &&& wf_sig(sig)
    &&& inputs_wf(sig0, F)
    &&& lits_wf(sig, lits)
}

// ---------------------------------------------------------------------------
// Skolem signatures and interpretations
// ---------------------------------------------------------------------------

/// `sig2` is `sig` plus the fresh, pairwise distinct constants `ks`, where `ks[i]`
/// has the sort of `vars[i]`.
pub open spec fn skolem_extends(sig: Sig, sig2: Sig, ks: Seq<Sym>, vars: Seq<(Sym, Sort)>) -> bool {
    &&& sig2.dt == sig.dt
    &&& sig2.usorts == sig.usorts
    &&& ks.len() == vars.len()
    &&& ks.no_duplicates()
    &&& forall|i: int| #![trigger ks[i]] 0 <= i < ks.len() ==> {
        &&& !sig.funs.contains_key(ks[i])
        &&& !sig.dt.funs.contains_key(ks[i])
        &&& sig2.funs.contains_key(ks[i])
        &&& sig2.funs[ks[i]] == (FunDecl { args: seq![], ret: vars[i].1 })
    }
    &&& sig.funs.submap_of(sig2.funs)
    &&& forall|f: Sym| #[trigger]
        sig2.funs.contains_key(f) ==> sig.funs.contains_key(f) || ks.contains(f)
}

pub open spec fn quant_vars(q: Term) -> Seq<(Sym, Sort)> {
    match q {
        Term::Forall(vars, _) => vars,
        Term::Exists(vars, _) => vars,
        _ => Seq::empty(),
    }
}

pub open spec fn quant_body(q: Term) -> Term {
    match q {
        Term::Forall(_, body) => *body,
        Term::Exists(_, body) => *body,
        _ => q,
    }
}

/// The values the interpretation gives the Skolem constants.
pub open spec fn skolem_vals(I: Interp, ks: Seq<Sym>) -> Seq<Value> {
    ks.map_values(|k: Sym| (I.fun)(k, seq![]))
}

/// `vals` (of the bound variables' sorts) make the body of `q` evaluate to
/// `q is Exists`. Such values exist exactly when `q` has existential force:
/// `q` is an `exists` that holds, or a `forall` that does not hold.
pub open spec fn witness_ok(dt: DtSig, I: Interp, q: Term, vals: Seq<Value>) -> bool {
    &&& all_have_sort(dt, I, vals, sorts_of(quant_vars(q)))
    &&& as_bool(eval(dt, I, bind(Map::empty(), quant_vars(q), vals), quant_body(q))) == (q is Exists)
}

/// The Skolem constants `ks` are witnesses of `q`, whenever `q` has existential
/// force.
pub open spec fn skolem_chosen(dt: DtSig, I: Interp, q: Term, ks: Seq<Sym>) -> bool {
    holds(dt, I, q) == (q is Exists) ==> as_bool(
        eval(dt, I, bind(Map::empty(), quant_vars(q), skolem_vals(I, ks)), quant_body(q)),
    ) == (q is Exists)
}

/// `I` with `ks[i]` reinterpreted as `vals[i]`.
pub open spec fn skolem_interp(I: Interp, ks: Seq<Sym>, vals: Seq<Value>) -> Interp {
    Interp {
        fun: |f: Sym, args: Seq<Value>|
            if ks.contains(f) {
                vals[choose|i: int| 0 <= i < ks.len() && ks[i] == f]
            } else {
                (I.fun)(f, args)
            },
        ..I
    }
}

pub proof fn lemma_skolem_interp(I: Interp, ks: Seq<Sym>, vals: Seq<Value>)
    requires
        ks.no_duplicates(),
    ensures
        skolem_interp(I, ks, vals).udom == I.udom,
        skolem_interp(I, ks, vals).div0 == I.div0,
        skolem_interp(I, ks, vals).mod0 == I.mod0,
        forall|f: Sym, args: Seq<Value>| #![trigger (skolem_interp(I, ks, vals).fun)(f, args)]
            !ks.contains(f) ==> (skolem_interp(I, ks, vals).fun)(f, args) == (I.fun)(f, args),
        forall|i: int, args: Seq<Value>| #![trigger (skolem_interp(I, ks, vals).fun)(ks[i], args)]
            0 <= i < ks.len() ==> (skolem_interp(I, ks, vals).fun)(ks[i], args) == vals[i],
{
    let I3 = skolem_interp(I, ks, vals);
    assert forall|i: int, args: Seq<Value>| 0 <= i < ks.len() implies #[trigger] (I3.fun)(
        ks[i],
        args,
    ) == vals[i] by {
        assert(ks.contains(ks[i]));
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == ks[i];
        assert(j == i);
    }
}

// ---------------------------------------------------------------------------
// Helper lemmas
// ---------------------------------------------------------------------------

/// `agrees_on` composes, and passes to a smaller signature.
proof fn lemma_agrees_trans(sig0: Sig, sig: Sig, I: Interp, I2: Interp, I3: Interp)
    requires
        sig_extends(sig0, sig),
        agrees_on(sig0, I, I2),
        agrees_on(sig, I2, I3),
    ensures
        agrees_on(sig0, I, I3),
{
    assert forall|f: Sym, args: Seq<Value>|
        (sig0.funs.contains_key(f) || sig0.dt.funs.contains_key(f)) implies #[trigger] (I3.fun)(
        f,
        args,
    ) == (I.fun)(f, args) by {
        assert((I2.fun)(f, args) == (I.fun)(f, args));
    }
}

/// A clause over variables whose terms are well-sorted under `sig` has the same
/// truth value under interpretations that agree on `sig`, read through `lits` or
/// through any extension `lits2` of it.
proof fn lemma_clause_agree(
    sig: Sig,
    I2: Interp,
    I3: Interp,
    lits: LitMap,
    lits2: LitMap,
    c: Clause,
)
    requires
        agrees_on(sig, I2, I3),
        lits_wf(sig, lits),
        lits_extend(lits, lits2),
        clause_mapped(lits, c),
        clause_sat(induced(sig.dt, I2, lits), c),
    ensures
        clause_sat(induced(sig.dt, I3, lits2), c),
{
    let a = induced(sig.dt, I2, lits);
    let a3 = induced(sig.dt, I3, lits2);
    let i = choose|i: int| #![trigger c[i]] 0 <= i < c.len() && lit_true(a, c[i]);
    let v = var_of(c[i]);
    assert(lits.contains_key(v));
    assert(lits2[v] == lits[v]);
    lemma_eval_agree(sig, I2, I3, Map::empty(), Map::empty(), lits[v]);
    assert(a3(v) == a(v));
    assert(lit_true(a3, c[i]));
}

/// The re-chosen interpretation is well-formed for the extended signature.
proof fn lemma_skolem_interp_wf(
    sig: Sig,
    sig2: Sig,
    ks: Seq<Sym>,
    vars: Seq<(Sym, Sort)>,
    I2: Interp,
    vals: Seq<Value>,
)
    requires
        skolem_extends(sig, sig2, ks, vars),
        wf_interp(sig, I2),
        all_have_sort(sig.dt, I2, vals, sorts_of(vars)),
    ensures
        wf_interp(sig2, skolem_interp(I2, ks, vals)),
        agrees_on(sig, I2, skolem_interp(I2, ks, vals)),
{
    let I3 = skolem_interp(I2, ks, vals);
    let dt = sig.dt;
    lemma_skolem_interp(I2, ks, vals);
    reveal(wf_interp);
    assert forall|f: Sym, args: Seq<Value>|
        (sig.funs.contains_key(f) || sig.dt.funs.contains_key(f)) implies #[trigger] (I3.fun)(
        f,
        args,
    ) == (I2.fun)(f, args) by {
        if ks.contains(f) {
            let i = choose|i: int| 0 <= i < ks.len() && ks[i] == f;
            assert(!sig.funs.contains_key(ks[i]));
        }
    }
    assert forall|f: Sym, args: Seq<Value>|
        sig2.funs.contains_key(f) && all_have_sort(sig2.dt, I3, args, sig2.funs[f].args) implies
        has_sort(sig2.dt, I3, #[trigger] (I3.fun)(f, args), sig2.funs[f].ret) by {
        if ks.contains(f) {
            let i = choose|i: int| 0 <= i < ks.len() && ks[i] == f;
            assert(sorts_of(vars)[i] == vars[i].1);
            assert(has_sort(dt, I2, vals[i], vars[i].1));
            lemma_has_sort_udom(dt, I2, I3, vals[i], vars[i].1);
        } else {
            assert(sig.funs.contains_key(f));
            assert(sig2.funs[f] == sig.funs[f]);
            lemma_all_have_sort_udom(dt, I2, I3, args, sig.funs[f].args);
            assert(has_sort(dt, I2, (I2.fun)(f, args), sig.funs[f].ret));
            lemma_has_sort_udom(dt, I2, I3, (I2.fun)(f, args), sig.funs[f].ret);
        }
    }
    assert forall|f: Sym, v: Value|
        sig2.dt.funs.contains_key(f) && sig2.dt.funs[f] is Sel && has_sort(
            sig2.dt,
            I3,
            v,
            Sort::Datatype(sig2.dt.funs[f]->Sel_dt),
        ) implies has_sort(
        sig2.dt,
        I3,
        #[trigger] (I3.fun)(f, seq![v]),
        sel_sort(sig2.dt, sig2.dt.funs[f]->Sel_dt, sig2.dt.funs[f]->Sel_ctor, sig2.dt.funs[f]->field),
    ) by {
        let s = sel_sort(dt, dt.funs[f]->Sel_dt, dt.funs[f]->Sel_ctor, dt.funs[f]->field);
        lemma_has_sort_udom(dt, I2, I3, v, Sort::Datatype(dt.funs[f]->Sel_dt));
        assert((I3.fun)(f, seq![v]) == (I2.fun)(f, seq![v]));
        lemma_has_sort_udom(dt, I2, I3, (I2.fun)(f, seq![v]), s);
    }
    assert forall|u: Sym| #[trigger] sig2.usorts.contains(u) implies exists|n: int|
        #[trigger] (I3.udom)(u).contains(n) by {
        assert(sig.usorts.contains(u));
    }
}

/// Values for the Skolem constants: witnesses of `q` if there are any, and
/// otherwise arbitrary values of the right sorts.
pub open spec fn skolem_choice(sig: Sig, I: Interp, q: Term) -> Seq<Value> {
    if exists|vals: Seq<Value>| witness_ok(sig.dt, I, q, vals) {
        choose|vals: Seq<Value>| witness_ok(sig.dt, I, q, vals)
    } else {
        Seq::new(quant_vars(q).len(), |i: int| inhabitant(sig, I, quant_vars(q)[i].1))
    }
}

proof fn lemma_skolem_choice(sig: Sig, I: Interp, q: Term)
    requires
        wf_sig(sig),
        wf_interp(sig, I),
        q is Exists || q is Forall,
        wf_formula(sig, q),
    ensures
        all_have_sort(sig.dt, I, skolem_choice(sig, I, q), sorts_of(quant_vars(q))),
        holds(sig.dt, I, q) == (q is Exists) ==> witness_ok(sig.dt, I, q, skolem_choice(sig, I, q)),
{
    let dt = sig.dt;
    let vars = quant_vars(q);
    let body = quant_body(q);
    let env = Map::<Sym, Value>::empty();
    if holds(dt, I, q) == (q is Exists) {
        // `q` has existential force, so the semantics of the quantifier gives a witness.
        if q is Exists {
            let vals = choose|vals: Seq<Value>|
                #![trigger bind(env, vars, vals)]
                all_have_sort(dt, I, vals, sorts_of(vars)) && as_bool(
                    eval(dt, I, bind(env, vars, vals), body),
                );
            assert(witness_ok(dt, I, q, vals));
        } else {
            let vals = choose|vals: Seq<Value>|
                #![trigger bind(env, vars, vals)]
                !(all_have_sort(dt, I, vals, sorts_of(vars)) ==> as_bool(
                    eval(dt, I, bind(env, vars, vals), body),
                ));
            assert(witness_ok(dt, I, q, vals));
        }
    }
    if !exists|vals: Seq<Value>| witness_ok(dt, I, q, vals) {
        let vals = skolem_choice(sig, I, q);
        assert(wf_sorts(sig, vars));
        assert forall|i: int| 0 <= i < vals.len() implies has_sort(
            dt,
            I,
            #[trigger] vals[i],
            sorts_of(vars)[i],
        ) by {
            assert(wf_sort(sig, vars[i].1));
            lemma_sort_inhabited(sig, I, vars[i].1);
        }
    }
}

// ---------------------------------------------------------------------------
// The step lemma
// ---------------------------------------------------------------------------

/// **Skolemization step.** Extend the signature with fresh constants `ks`
/// for the bound variables of the closed quantifier `q`, extend the literal map
/// to `lits2` (for example, with the Tseitin variables of the instance body), and
/// add clauses `cs` that hold whenever the constants are witnesses of `q`. This
/// preserves `db_sound` and `ghost_wf`.
pub proof fn lemma_add_skolem(
    sig0: Sig,
    F: Seq<Term>,
    sig: Sig,
    lits: LitMap,
    db: Seq<Clause>,
    q: Term,
    ks: Seq<Sym>,
    sig2: Sig,
    lits2: LitMap,
    cs: Seq<Clause>,
)
    requires
        db_sound(sig0, F, sig, lits, db),
        ghost_wf(sig0, F, sig, lits),
        q is Exists || q is Forall,
        wf_formula(sig, q),
        skolem_extends(sig, sig2, ks, quant_vars(q)),
        lits_extend(lits, lits2),
        lits_wf(sig2, lits2),
        db_mapped(lits2, cs),
        forall|I: Interp| #![trigger induced(sig2.dt, I, lits2)]
            wf_interp(sig2, I) && skolem_chosen(sig2.dt, I, q, ks) ==> cnf_sat(
                induced(sig2.dt, I, lits2),
                cs,
            ),
    ensures
        db_sound(sig0, F, sig2, lits2, db + cs),
        ghost_wf(sig0, F, sig2, lits2),
{
    let dt = sig.dt;
    let vars = quant_vars(q);
    let body = quant_body(q);
    let db2 = db + cs;

    // The signature and the database stay well-formed.
    assert(sig_extends(sig0, sig2)) by {
        assert forall|f: Sym| #[trigger] sig0.funs.contains_key(f) implies sig2.funs.contains_key(f)
            && sig2.funs[f] == sig0.funs[f] by {
            assert(sig.funs.contains_key(f));
        }
    }
    assert(wf_sig(sig2)) by {
        assert forall|f: Sym| #![trigger sig2.funs.contains_key(f), sig2.dt.funs.contains_key(f)]
            !(sig2.funs.contains_key(f) && sig2.dt.funs.contains_key(f)) by {
            if sig2.funs.contains_key(f) && ks.contains(f) {
                let i = choose|i: int| 0 <= i < ks.len() && ks[i] == f;
                assert(!sig.dt.funs.contains_key(ks[i]));
            }
        }
        let rank = choose|rank: spec_fn(Sym) -> nat| #[trigger] dt_well_founded(sig.dt, rank);
        assert(dt_well_founded(sig2.dt, rank));
    }
    assert(db_mapped(lits2, db2)) by {
        assert forall|j: int| 0 <= j < db2.len() implies clause_mapped(lits2, #[trigger] db2[j]) by {
            if j < db.len() {
                assert(db2[j] == db[j]);
                assert(clause_mapped(lits, db[j]));
                assert forall|i: int| 0 <= i < db[j].len() implies (#[trigger] db[j][i]) != 0
                    && lits2.contains_key(var_of(db[j][i])) by {
                    assert(lits.contains_key(var_of(db[j][i])));
                }
            } else {
                assert(db2[j] == cs[j - db.len()]);
            }
        }
    }

    // Every model of the input extends to one that also satisfies `cs`.
    assert forall|I: Interp| wf_interp(sig0, I) && models(sig0, I, F) implies exists|I3: Interp|
        #![trigger induced(sig2.dt, I3, lits2)]
        {
            &&& wf_interp(sig2, I3)
            &&& agrees_on(sig0, I, I3)
            &&& models(sig2, I3, F)
            &&& cnf_sat(induced(sig2.dt, I3, lits2), db2)
        } by {
        let I2 = choose|I2: Interp|
            #![trigger induced(sig.dt, I2, lits)]
            {
                &&& wf_interp(sig, I2)
                &&& agrees_on(sig0, I, I2)
                &&& models(sig, I2, F)
                &&& cnf_sat(induced(sig.dt, I2, lits), db)
            };
        let vals = skolem_choice(sig, I2, q);
        lemma_skolem_choice(sig, I2, q);
        let I3 = skolem_interp(I2, ks, vals);
        lemma_skolem_interp(I2, ks, vals);
        lemma_skolem_interp_wf(sig, sig2, ks, vars, I2, vals);
        lemma_agrees_trans(sig0, sig, I, I2, I3);

        // The input still holds.
        assert(models(sig2, I3, F)) by {
            reveal(models);
            assert forall|i: int| 0 <= i < F.len() implies holds(sig2.dt, I3, #[trigger] F[i]) by {
                assert(holds(dt, I2, F[i]));
                assert(wf_formula(sig0, F[i]));
                lemma_sort_of_extends(sig0, sig, Map::empty(), F[i]);
                lemma_eval_agree(sig, I2, I3, Map::empty(), Map::empty(), F[i]);
            }
        }

        // The old clauses still hold.
        let a3 = induced(sig2.dt, I3, lits2);
        assert forall|j: int| 0 <= j < db.len() implies clause_sat(a3, #[trigger] db[j]) by {
            lemma_clause_agree(sig, I2, I3, lits, lits2, db[j]);
        }

        // The constants are witnesses of `q`, so the new clauses hold.
        assert(skolem_chosen(sig2.dt, I3, q, ks)) by {
            lemma_eval_agree(sig, I2, I3, Map::empty(), Map::empty(), q);
            assert(skolem_vals(I3, ks) =~= vals);
            if holds(dt, I3, q) == (q is Exists) {
                assert(witness_ok(dt, I2, q, vals));
                // The body is well-sorted under the bound variables.
                assert(sort_of(sig, bind_sorts(Map::empty(), vars), body) is Some);
                lemma_eval_agree(
                    sig,
                    I2,
                    I3,
                    bind(Map::empty(), vars, vals),
                    bind_sorts(Map::empty(), vars),
                    body,
                );
            }
        }
        assert(cnf_sat(a3, cs));
        assert forall|j: int| 0 <= j < db2.len() implies clause_sat(a3, #[trigger] db2[j]) by {
            if j < db.len() {
                assert(db2[j] == db[j]);
            } else {
                assert(db2[j] == cs[j - db.len()]);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The clauses a Skolemization adds
// ---------------------------------------------------------------------------

/// A Skolem constant is a closed, well-sorted term of its binder's sort. This is what the
/// instantiation machinery needs of the terms it substitutes for the binders (`inst_ok`).
pub proof fn lemma_skolem_const_sort(
    sig: Sig,
    sig2: Sig,
    ks: Seq<Sym>,
    vars: Seq<(Sym, Sort)>,
    i: int,
)
    requires
        wf_sig(sig2),
        skolem_extends(sig, sig2, ks, vars),
        0 <= i < ks.len(),
    ensures
        well_sorted(sig2, Map::empty(), Term::App(ks[i], seq![]), vars[i].1),
{
    let k = ks[i];
    let os = sort_seq(sig2, Map::<Sym, Sort>::empty(), seq![], 0);
    assert(os =~= Seq::<Option<Sort>>::empty());
    // A Skolem constant is declared in `funs`, and (by `wf_sig`) is therefore not a
    // datatype symbol, so `app_sort` reads its declaration.
    assert(!sig2.dt.funs.contains_key(k));
    assert(sig2.funs[k] == (FunDecl { args: seq![], ret: vars[i].1 }));
    assert(sorts_are(os, sig2.funs[k].args));
    assert(sort_of(sig2, Map::empty(), Term::App(k, seq![])) == app_sort(sig2, k, os));
}

/// The clause a Skolemization adds: the body's literal, guarded by the quantifier's.
pub open spec fn skolem_clause(is_exists: bool, lq: Lit, lv: Lit) -> Clause {
    seq![if is_exists { -lq } else { lq }, lv]
}

/// `c` holds in every well-formed interpretation in which `ks` are witnesses of `q`. This is
/// the per-clause form of what `lemma_add_skolem` requires of a Skolem batch.
pub open spec fn skolem_cond_clause(sig: Sig, q: Term, ks: Seq<Sym>, lits: LitMap, c: Clause) -> bool {
    &&& clause_mapped(lits, c)
    &&& forall|I: Interp| #![trigger induced(sig.dt, I, lits)]
        wf_interp(sig, I) && skolem_chosen(sig.dt, I, q, ks) ==> clause_sat(
            induced(sig.dt, I, lits),
            c,
        )
}

/// **The guarded Skolem clause.** Sundance skolemizes a quantifier `q` whose literal is
/// assigned so that `q` has existential force, and adds the clause `(not lq) or lv` for an
/// `exists` (`lq or lv` for a `forall`), where `lv` stands for a formula with the truth value
/// of the skolemized body (`exists`) or of its negation (`forall`). That clause holds in every
/// interpretation in which the Skolem constants are witnesses of `q`, which is exactly what
/// `lemma_add_skolem` assumes of the clauses it is given.
///
/// `sigma` maps each binder to its Skolem constant, so the instance of the body under `sigma`
/// *is* the skolemized body, and the instantiation lemma turns its truth value into that of
/// the body with the binders bound to the constants' values. Those values are `skolem_vals`,
/// which is what `skolem_chosen` speaks about -- provided no Skolem symbol is also a datatype
/// symbol, since a datatype symbol is interpreted structurally rather than by `I.fun`.
pub proof fn lemma_skolem_clause(
    sig: Sig,
    lits: LitMap,
    is_exists: bool,
    vars: Seq<(Sym, Sort)>,
    body: Term,
    sigma: Map<Sym, Term>,
    rho: Map<Sym, Sym>,
    ks: Seq<Sym>,
    lq: Lit,
    lv: Lit,
    psi: Term,
)
    requires
        wf_sig(sig),
        wf_formula(sig, quant(is_exists, vars, body)),
        inst_ok(sig, vars, body, sigma),
        rename_ok(body, sigma, rho),
        no_capture(body),
        ks.len() == vars.len(),
        forall|i: int| #![trigger ks[i]] 0 <= i < ks.len() ==> !sig.dt.funs.contains_key(ks[i]),
        forall|i: int| #![trigger vars[i]]
            0 <= i < vars.len() ==> sigma.contains_key(vars[i].0) && sigma[vars[i].0] == Term::App(
                ks[i],
                seq![],
            ),
        forall|i: int, j: int| #![trigger vars[i], vars[j]]
            0 <= i < vars.len() && 0 <= j < vars.len() && vars[i].0 == vars[j].0 ==> i == j,
        lit_denotes(sig, lits, lq, quant(is_exists, vars, body)),
        lit_denotes(sig, lits, lv, psi),
        forall|I: Interp| #![trigger holds(sig.dt, I, psi)]
            wf_interp(sig, I) ==> holds(sig.dt, I, psi) == (holds(
                sig.dt,
                I,
                subst(body, sigma, rho),
            ) == is_exists),
    ensures
        skolem_cond_clause(
            sig,
            quant(is_exists, vars, body),
            ks,
            lits,
            skolem_clause(is_exists, lq, lv),
        ),
{
    let dt = sig.dt;
    let q = quant(is_exists, vars, body);
    let c = skolem_clause(is_exists, lq, lv);
    let empty = Map::<Sym, Value>::empty();
    let inst = subst(body, sigma, rho);

    assert(quant_vars(q) == vars);
    assert(quant_body(q) == body);
    assert(q is Exists == is_exists);
    assert(wf_sorts(sig, vars));
    assert(clause_mapped(lits, c)) by {
        assert(c[0] == (if is_exists { -lq } else { lq }));
        assert(c[1] == lv);
        assert(var_of(-lq) == var_of(lq));
    }

    assert forall|I: Interp| #![trigger induced(dt, I, lits)]
        wf_interp(sig, I) && skolem_chosen(dt, I, q, ks) implies clause_sat(
        induced(dt, I, lits),
        c,
    ) by {
        let a = induced(dt, I, lits);
        let vals = inst_vals(sig, I, vars, sigma);
        lemma_instance(sig, I, vars, body, sigma, rho);

        // Each binder is substituted by its Skolem constant, so the values the instance
        // gives the binders are the values the interpretation gives the constants.
        assert(vals =~= skolem_vals(I, ks)) by {
            assert(vals.len() == vars.len());
            assert(skolem_vals(I, ks).len() == ks.len());
            assert forall|i: int| 0 <= i < vals.len() implies vals[i] == skolem_vals(I, ks)[i] by {
                let k = ks[i];
                assert(vals[i] == inst_val(sig, I, sigma, vars[i]));
                assert(sigma[vars[i].0] == Term::App(k, seq![]));
                assert(eval_seq(dt, I, empty, seq![], 0) =~= Seq::<Value>::empty());
                assert(!dt.funs.contains_key(k));
                assert(eval(dt, I, empty, Term::App(k, seq![])) == (I.fun)(k, seq![]));
                assert(skolem_vals(I, ks)[i] == (I.fun)(k, seq![]));
            }
        }

        assert(lit_true(a, lq) == holds(dt, I, q));
        assert(lit_true(a, lv) == holds(dt, I, psi));
        assert(holds(dt, I, psi) == (holds(dt, I, inst) == is_exists));
        if lit_true(a, c[0]) {
            assert(clause_sat(a, c));
        } else {
            // The guard is false, so `q` has existential force and the constants witness it.
            assert(holds(dt, I, q) == (q is Exists));
            assert(as_bool(eval(dt, I, bind(empty, vars, skolem_vals(I, ks)), body)) == is_exists);
            assert(holds(dt, I, inst) == is_exists);
            assert(lit_true(a, c[1]));
            assert(clause_sat(a, c));
        }
    }
}

/// A conditional Skolem clause stays one when the literal map grows: the clause's variables
/// keep their terms.
pub proof fn lemma_skolem_cond_extend(
    sig: Sig,
    q: Term,
    ks: Seq<Sym>,
    lits: LitMap,
    lits2: LitMap,
    c: Clause,
)
    requires
        lits_extend(lits, lits2),
        skolem_cond_clause(sig, q, ks, lits, c),
    ensures
        skolem_cond_clause(sig, q, ks, lits2, c),
{
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies c[i] != 0 && lits2.contains_key(
        var_of(c[i]),
    ) by {
        assert(lits.contains_key(var_of(c[i])));
    }
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits2)]
        wf_interp(sig, I) && skolem_chosen(sig.dt, I, q, ks) implies clause_sat(
        induced(sig.dt, I, lits2),
        c,
    ) by {
        assert(clause_sat(induced(sig.dt, I, lits), c));
        lemma_clause_sat_lits_agree(sig.dt, I, lits, lits2, c);
    }
}

/// A valid clause holds under any Skolem choice.
pub proof fn lemma_valid_skolem_cond(sig: Sig, q: Term, ks: Seq<Sym>, lits: LitMap, c: Clause)
    requires
        valid_clause(sig, lits, c),
    ensures
        skolem_cond_clause(sig, q, ks, lits, c),
{
}

/// Adding a literal to a valid clause keeps it valid. The guarded Skolem clause of a
/// quantifier that is itself a tautology is an instance of this.
pub proof fn lemma_valid_weaken(sig: Sig, lits: LitMap, c: Clause, d: Clause)
    requires
        valid_clause(sig, lits, c),
        clause_mapped(lits, d),
        clause_subset(c, d),
    ensures
        valid_clause(sig, lits, d),
{
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, lits),
        d,
    ) by {
        assert(clause_sat(induced(sig.dt, I, lits), c));
        lemma_clause_subset_sat(induced(sig.dt, I, lits), c, d);
    }
}

// ---------------------------------------------------------------------------
// Freshness of Skolem symbols
// ---------------------------------------------------------------------------
//
// Naming decision. Skolem constants are named by yaspar-ir's
// `Context::fresh_var("skolem-variable")`, which returns a string that is not yet
// in the arena's string table and then interns it. Skolem names go through the
// same injective symbol view (`Str -> Sym`) as every other identifier, so
// no special encoding is needed. Skolems are *not* declared in the `Context`
// symbol table (`skolem.rs` builds the term with `context.global(id, Some(sort))`),
// so the ghost signature `SolverGhost.sig` is the source of truth for them, not
// the `Context`.
//
// Freshness is a ghost invariant: every symbol of the ghost signature is the
// view of an interned string (`sig_syms_in(sig, interned)`). The trusted spec of
// `fresh_var` says the result is not in `interned`, and that the new
// `interned` contains it. A sequence of `fresh_var` calls therefore yields
// symbols that are `fresh_for(interned, ks)`, and `lemma_skolem_sig` turns that
// into the `skolem_extends` precondition of `lemma_add_skolem`.

/// Every uninterpreted and datatype symbol of `sig` is in `S`.
pub open spec fn sig_syms_in(sig: Sig, S: Set<Sym>) -> bool {
    &&& forall|f: Sym| #[trigger] sig.funs.contains_key(f) ==> S.contains(f)
    &&& forall|f: Sym| #[trigger] sig.dt.funs.contains_key(f) ==> S.contains(f)
}

/// `ks` are pairwise distinct and none of them is in `S`.
pub open spec fn fresh_for(S: Set<Sym>, ks: Seq<Sym>) -> bool {
    &&& ks.no_duplicates()
    &&& forall|i: int| #![trigger ks[i]] 0 <= i < ks.len() ==> !S.contains(ks[i])
}

/// `sig` extended with the constants `ks[i] : vars[i].1`.
pub open spec fn skolem_sig(sig: Sig, ks: Seq<Sym>, vars: Seq<(Sym, Sort)>) -> Sig {
    Sig {
        funs: Map::new(
            sig.funs.dom() + ks.to_set(),
            |f: Sym|
                if sig.funs.contains_key(f) {
                    sig.funs[f]
                } else {
                    FunDecl {
                        args: seq![],
                        ret: vars[choose|i: int| 0 <= i < ks.len() && ks[i] == f].1,
                    }
                },
        ),
        ..sig
    }
}

/// Fresh symbols give a Skolem extension, and the freshness invariant is kept
/// for the extended signature once the symbols are interned.
pub proof fn lemma_skolem_sig(sig: Sig, S: Set<Sym>, ks: Seq<Sym>, vars: Seq<(Sym, Sort)>)
    requires
        sig_syms_in(sig, S),
        fresh_for(S, ks),
        ks.len() == vars.len(),
    ensures
        skolem_extends(sig, skolem_sig(sig, ks, vars), ks, vars),
        sig_extends(sig, skolem_sig(sig, ks, vars)),
        sig_syms_in(skolem_sig(sig, ks, vars), S + ks.to_set()),
{
    let sig2 = skolem_sig(sig, ks, vars);
    assert forall|i: int| #![trigger ks[i]] 0 <= i < ks.len() implies {
        &&& !sig.funs.contains_key(ks[i])
        &&& !sig.dt.funs.contains_key(ks[i])
        &&& sig2.funs.contains_key(ks[i])
        &&& sig2.funs[ks[i]] == (FunDecl { args: seq![], ret: vars[i].1 })
    } by {
        assert(!S.contains(ks[i]));
        assert(ks.contains(ks[i]));
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == ks[i];
        assert(j == i);
    }
    assert(sig.funs.submap_of(sig2.funs));
    assert forall|f: Sym| #[trigger] sig2.funs.contains_key(f) implies (S + ks.to_set()).contains(
        f,
    ) by {
        if !sig.funs.contains_key(f) {
            assert(ks.contains(f));
            assert(ks.to_set().contains(f));
        }
    }
}

} // verus!
