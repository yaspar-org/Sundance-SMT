// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The propositional front end: facts about `and`/`or`, and the validity of
//! Tseitin definitions.
//!
//! A Tseitin variable stands for the subformula itself (`lits[v] = (and a b)`), so its
//! definitional clauses `¬v ∨ a`, `¬v ∨ b`, `v ∨ ¬a ∨ ¬b` are *valid*: they hold in every
//! well-formed interpretation, through the literal map. They are stated here over
//! `lit_denotes`, which is how the verified `CNFCache` ties literals to terms.

use crate::clauses::*;
use crate::denote::*;
use crate::semantics::*;
use crate::syntax::*;
use crate::typing::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Conjunction and disjunction
// ---------------------------------------------------------------------------

/// `(and ts)` (`is_and`) or `(or ts)`.
pub open spec fn mk_andor(ts: Seq<Term>, is_and: bool) -> Term {
    if is_and {
        Term::And(ts)
    } else {
        Term::Or(ts)
    }
}

pub proof fn lemma_holds_andor(dt: DtSig, I: Interp, ts: Seq<Term>, is_and: bool)
    ensures
        is_and ==> holds(dt, I, mk_andor(ts, is_and)) == (forall|i: int|
            0 <= i < ts.len() ==> #[trigger] holds(dt, I, ts[i])),
        !is_and ==> holds(dt, I, mk_andor(ts, is_and)) == (exists|i: int|
            0 <= i < ts.len() && #[trigger] holds(dt, I, ts[i])),
{
    lemma_eval_seq_index(dt, I, Map::empty(), ts, ts.len() as int);
    let vs = eval_seq(dt, I, Map::empty(), ts, ts.len() as int);
    if is_and {
        assert(holds(dt, I, mk_andor(ts, is_and)) == all_true(vs));
        if all_true(vs) {
            assert forall|i: int| 0 <= i < ts.len() implies #[trigger] holds(dt, I, ts[i]) by {
                assert(as_bool(vs[i]));
            }
        }
        if forall|i: int| 0 <= i < ts.len() ==> #[trigger] holds(dt, I, ts[i]) {
            assert forall|i: int| 0 <= i < vs.len() implies as_bool(#[trigger] vs[i]) by {
                assert(holds(dt, I, ts[i]));
            }
        }
    } else {
        assert(holds(dt, I, mk_andor(ts, is_and)) == any_true(vs));
        if any_true(vs) {
            let i = choose|i: int| 0 <= i < vs.len() && #[trigger] as_bool(vs[i]);
            assert(holds(dt, I, ts[i]));
        }
        if exists|i: int| 0 <= i < ts.len() && #[trigger] holds(dt, I, ts[i]) {
            let i = choose|i: int| 0 <= i < ts.len() && #[trigger] holds(dt, I, ts[i]);
            assert(as_bool(vs[i]));
        }
    }
}

pub proof fn lemma_wf_andor(sig: Sig, ts: Seq<Term>, is_and: bool)
    ensures
        wf_formula(sig, mk_andor(ts, is_and)) == (forall|i: int|
            0 <= i < ts.len() ==> #[trigger] wf_formula(sig, ts[i])),
{
    lemma_sort_seq_index(sig, Map::empty(), ts, ts.len() as int);
    let os = sort_seq(sig, Map::empty(), ts, ts.len() as int);
    if all_sort(os, Sort::Bool) {
        assert forall|i: int| 0 <= i < ts.len() implies #[trigger] wf_formula(sig, ts[i]) by {
            assert(os[i] == Some(Sort::Bool));
        }
    }
    if forall|i: int| 0 <= i < ts.len() ==> #[trigger] wf_formula(sig, ts[i]) {
        assert forall|i: int| 0 <= i < os.len() implies #[trigger] os[i] == Some(Sort::Bool) by {
            assert(wf_formula(sig, ts[i]));
        }
    }
}

// ---------------------------------------------------------------------------
// Monotonicity
// ---------------------------------------------------------------------------

pub proof fn lemma_lits_extend_trans(l1: LitMap, l2: LitMap, l3: LitMap)
    requires
        lits_extend(l1, l2),
        lits_extend(l2, l3),
    ensures
        lits_extend(l1, l3),
{
    assert forall|v: nat| #[trigger] l1.contains_key(v) implies l3.contains_key(v) && l3[v] == l1[v] by {
        assert(l2.contains_key(v));
    }
}

/// A clause stays valid when the literal map grows.
pub proof fn lemma_valid_extend(sig: Sig, lits: LitMap, lits2: LitMap, c: Clause)
    requires
        valid_clause(sig, lits, c),
        lits_extend(lits, lits2),
    ensures
        valid_clause(sig, lits2, c),
{
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies c[i] != 0 && lits2.contains_key(
        var_of(c[i]),
    ) by {
        assert(lits.contains_key(var_of(c[i])));
    }
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits2)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, lits2),
        c,
    ) by {
        assert(clause_sat(induced(sig.dt, I, lits), c));
        crate::soundness::lemma_clause_sat_lits_agree(sig.dt, I, lits, lits2, c);
    }
}

/// A clause stays entailed when the literal map grows.
pub proof fn lemma_entailed_extend(sig: Sig, F: Seq<Term>, lits: LitMap, lits2: LitMap, c: Clause)
    requires
        entailed_clause(sig, F, lits, c),
        lits_extend(lits, lits2),
    ensures
        entailed_clause(sig, F, lits2, c),
{
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies c[i] != 0 && lits2.contains_key(
        var_of(c[i]),
    ) by {
        assert(lits.contains_key(var_of(c[i])));
    }
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits2)] wf_interp(sig, I) && models(
        sig,
        I,
        F,
    ) implies clause_sat(induced(sig.dt, I, lits2), c) by {
        assert(clause_sat(induced(sig.dt, I, lits), c));
        crate::soundness::lemma_clause_sat_lits_agree(sig.dt, I, lits, lits2, c);
    }
}

/// A valid clause is entailed by any assertions.
pub proof fn lemma_valid_entailed(sig: Sig, F: Seq<Term>, lits: LitMap, c: Clause)
    requires
        valid_clause(sig, lits, c),
    ensures
        entailed_clause(sig, F, lits, c),
{
}

/// A literal stands for every formula equivalent to what it stands for.
pub proof fn lemma_denotes_equiv(sig: Sig, lits: LitMap, l: Lit, phi: Term, psi: Term)
    requires
        lit_denotes(sig, lits, l, phi),
        forall|I: Interp| #![trigger holds(sig.dt, I, psi)]
            wf_interp(sig, I) ==> holds(sig.dt, I, psi) == holds(sig.dt, I, phi),
    ensures
        lit_denotes(sig, lits, l, psi),
{
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits), holds(sig.dt, I, psi)]
        wf_interp(sig, I) implies (lit_true(induced(sig.dt, I, lits), l) == holds(sig.dt, I, psi)) by {
        assert(lit_true(induced(sig.dt, I, lits), l) == holds(sig.dt, I, phi));
    }
}

// ---------------------------------------------------------------------------
// Tseitin definitions
// ---------------------------------------------------------------------------

/// Every `ls[j]` stands for `phis[j]`.
pub open spec fn all_denote(sig: Sig, lits: LitMap, ls: Seq<Lit>, phis: Seq<Term>) -> bool {
    &&& ls.len() == phis.len()
    &&& forall|j: int| 0 <= j < ls.len() ==> lit_denotes(sig, lits, #[trigger] ls[j], phis[j])
}

/// `c` is `[-ls[0], ..., -ls[n-1], last]`.
pub open spec fn neg_all_then(c: Clause, ls: Seq<Lit>, last: Lit) -> bool {
    &&& c.len() == ls.len() + 1
    &&& forall|j: int| 0 <= j < ls.len() ==> #[trigger] c[j] == -ls[j]
    &&& c[ls.len() as int] == last
}

/// `c` is `[ls[0], ..., ls[n-1], last]`.
pub open spec fn all_then(c: Clause, ls: Seq<Lit>, last: Lit) -> bool {
    &&& c.len() == ls.len() + 1
    &&& forall|j: int| 0 <= j < ls.len() ==> #[trigger] c[j] == ls[j]
    &&& c[ls.len() as int] == last
}

proof fn lemma_neg_ne0(l: Lit)
    requires
        l != 0,
    ensures
        -l != 0,
        var_of(-l) == var_of(l),
{
}

/// `nv -> ls[k]` for `nv` standing for `(and phis)`: the clause `[ls[k], -nv]`.
pub proof fn lemma_tseitin_and_fwd(sig: Sig, lits: LitMap, nv: Lit, ls: Seq<Lit>, phis: Seq<Term>, k: int)
    requires
        lit_denotes(sig, lits, nv, Term::And(phis)),
        all_denote(sig, lits, ls, phis),
        0 <= k < ls.len(),
    ensures
        valid_clause(sig, lits, seq![ls[k], -nv]),
{
    let c = seq![ls[k], -nv];
    assert(lit_denotes(sig, lits, ls[k], phis[k]));
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies c[i] != 0 && lits.contains_key(
        var_of(c[i]),
    ) by {
        lemma_neg_ne0(nv);
    }
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, lits),
        c,
    ) by {
        let a = induced(sig.dt, I, lits);
        lemma_holds_andor(sig.dt, I, phis, true);
        assert(lit_true(a, nv) == holds(sig.dt, I, Term::And(phis)));
        assert(lit_true(a, ls[k]) == holds(sig.dt, I, phis[k]));
        assert(lit_true(a, -nv) == !lit_true(a, nv));
        if lit_true(a, ls[k]) {
            assert(lit_true(a, c[0]));
        } else {
            assert(lit_true(a, c[1]));
        }
    }
}

/// `(and ls) -> nv`: the clause `[-ls[0], ..., -ls[n-1], nv]`.
pub proof fn lemma_tseitin_and_bwd(sig: Sig, lits: LitMap, nv: Lit, ls: Seq<Lit>, phis: Seq<Term>, c: Clause)
    requires
        lit_denotes(sig, lits, nv, Term::And(phis)),
        all_denote(sig, lits, ls, phis),
        neg_all_then(c, ls, nv),
    ensures
        valid_clause(sig, lits, c),
{
    let n = ls.len() as int;
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies c[i] != 0 && lits.contains_key(
        var_of(c[i]),
    ) by {
        if i < n {
            assert(lit_denotes(sig, lits, ls[i], phis[i]));
            lemma_neg_ne0(ls[i]);
        }
    }
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, lits),
        c,
    ) by {
        let a = induced(sig.dt, I, lits);
        lemma_holds_andor(sig.dt, I, phis, true);
        assert(lit_true(a, nv) == holds(sig.dt, I, Term::And(phis)));
        if lit_true(a, nv) {
            assert(lit_true(a, c[n]));
        } else {
            let j = choose|j: int| 0 <= j < phis.len() && !#[trigger] holds(sig.dt, I, phis[j]);
            assert(lit_denotes(sig, lits, ls[j], phis[j]));
            assert(lit_true(a, ls[j]) == holds(sig.dt, I, phis[j]));
            assert(c[j] == -ls[j]);
            assert(lit_true(a, c[j]));
        }
    }
}

/// `nv -> (or ls)`: the clause `[ls[0], ..., ls[n-1], -nv]`.
pub proof fn lemma_tseitin_or_fwd(sig: Sig, lits: LitMap, nv: Lit, ls: Seq<Lit>, phis: Seq<Term>, c: Clause)
    requires
        lit_denotes(sig, lits, nv, Term::Or(phis)),
        all_denote(sig, lits, ls, phis),
        all_then(c, ls, -nv),
    ensures
        valid_clause(sig, lits, c),
{
    let n = ls.len() as int;
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies c[i] != 0 && lits.contains_key(
        var_of(c[i]),
    ) by {
        if i < n {
            assert(lit_denotes(sig, lits, ls[i], phis[i]));
        } else {
            lemma_neg_ne0(nv);
        }
    }
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, lits),
        c,
    ) by {
        let a = induced(sig.dt, I, lits);
        lemma_holds_andor(sig.dt, I, phis, false);
        assert(lit_true(a, nv) == holds(sig.dt, I, Term::Or(phis)));
        if !lit_true(a, nv) {
            assert(lit_true(a, c[n]));
        } else {
            let j = choose|j: int| 0 <= j < phis.len() && #[trigger] holds(sig.dt, I, phis[j]);
            assert(lit_denotes(sig, lits, ls[j], phis[j]));
            assert(lit_true(a, ls[j]) == holds(sig.dt, I, phis[j]));
            assert(c[j] == ls[j]);
            assert(lit_true(a, c[j]));
        }
    }
}

/// `ls[k] -> nv` for `nv` standing for `(or phis)`: the clause `[-ls[k], nv]`.
pub proof fn lemma_tseitin_or_bwd(sig: Sig, lits: LitMap, nv: Lit, ls: Seq<Lit>, phis: Seq<Term>, k: int)
    requires
        lit_denotes(sig, lits, nv, Term::Or(phis)),
        all_denote(sig, lits, ls, phis),
        0 <= k < ls.len(),
    ensures
        valid_clause(sig, lits, seq![-ls[k], nv]),
{
    let c = seq![-ls[k], nv];
    assert(lit_denotes(sig, lits, ls[k], phis[k]));
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies c[i] != 0 && lits.contains_key(
        var_of(c[i]),
    ) by {
        lemma_neg_ne0(ls[k]);
    }
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, lits),
        c,
    ) by {
        let a = induced(sig.dt, I, lits);
        lemma_holds_andor(sig.dt, I, phis, false);
        assert(lit_true(a, nv) == holds(sig.dt, I, Term::Or(phis)));
        assert(lit_true(a, ls[k]) == holds(sig.dt, I, phis[k]));
        if lit_true(a, ls[k]) {
            assert(holds(sig.dt, I, phis[k]));
            assert(lit_true(a, c[1]));
        } else {
            assert(lit_true(a, c[0]));
        }
    }
}

/// The literal of `false` is false: the unit clause `[-v]`.
pub proof fn lemma_tseitin_false(sig: Sig, lits: LitMap, v: Lit)
    requires
        lit_denotes(sig, lits, v, Term::BoolLit(false)),
    ensures
        valid_clause(sig, lits, seq![-v]),
{
    let c = seq![-v];
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies c[i] != 0 && lits.contains_key(
        var_of(c[i]),
    ) by {
        lemma_neg_ne0(v);
    }
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, lits),
        c,
    ) by {
        let a = induced(sig.dt, I, lits);
        assert(lit_true(a, v) == holds(sig.dt, I, Term::BoolLit(false)));
        assert(lit_true(a, c[0]));
    }
}

/// The unit clause `[v]` for a literal standing for a valid formula.
pub proof fn lemma_unit_valid(sig: Sig, lits: LitMap, v: Lit, phi: Term)
    requires
        lit_denotes(sig, lits, v, phi),
        forall|I: Interp| #![trigger holds(sig.dt, I, phi)] wf_interp(sig, I) ==> holds(sig.dt, I, phi),
    ensures
        valid_clause(sig, lits, seq![v]),
{
    let c = seq![v];
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, lits),
        c,
    ) by {
        let a = induced(sig.dt, I, lits);
        assert(lit_true(a, v) == holds(sig.dt, I, phi));
        assert(lit_true(a, c[0]));
    }
}

/// The unit clause `[v]` for a literal standing for a formula every model of `F` satisfies.
pub proof fn lemma_unit_entailed(sig: Sig, F: Seq<Term>, lits: LitMap, v: Lit, phi: Term)
    requires
        lit_denotes(sig, lits, v, phi),
        forall|I: Interp| #![trigger holds(sig.dt, I, phi)]
            wf_interp(sig, I) && models(sig, I, F) ==> holds(sig.dt, I, phi),
    ensures
        entailed_clause(sig, F, lits, seq![v]),
{
    let c = seq![v];
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) && models(
        sig,
        I,
        F,
    ) implies clause_sat(induced(sig.dt, I, lits), c) by {
        let a = induced(sig.dt, I, lits);
        assert(lit_true(a, v) == holds(sig.dt, I, phi));
        assert(lit_true(a, c[0]));
    }
}

} // verus!
