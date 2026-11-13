// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! What a SAT literal stands for.
//!
//! The ghost literal map `lits` only grows (`lits_extend`), but Sundance's `CNFCache` is not
//! append-only. Two examples: `preprocess.rs` re-points a literal from the NNF of a term to
//! the term itself, and `make_eq` reuses the literal of `(= b a)` for `(= a b)`. So the
//! cache is tied to `lits` *semantically*: `lit_denotes(sig, lits, l, φ)` says that in every
//! well-formed interpretation, literal `l` (read through `lits`) is true exactly when `φ`
//! holds. Clause producers state validity about terms. `lit_denotes` turns that into
//! `valid_clause` about literals.

use crate::clauses::*;
use crate::semantics::*;
use crate::syntax::*;
use crate::typing::*;
use vstd::prelude::*;

verus! {

/// Literal `l` stands for the closed formula `phi`.
pub open spec fn lit_denotes(sig: Sig, lits: LitMap, l: Lit, phi: Term) -> bool {
    &&& l != 0
    &&& lits.contains_key(var_of(l))
    &&& forall|I: Interp| #![trigger induced(sig.dt, I, lits), holds(sig.dt, I, phi)]
        wf_interp(sig, I) ==> (lit_true(induced(sig.dt, I, lits), l) == holds(sig.dt, I, phi))
}

/// A well-formed interpretation of a bigger signature is one of the smaller signature.
pub proof fn lemma_wf_interp_mono(sig: Sig, sig2: Sig, I: Interp)
    requires
        sig_extends(sig, sig2),
        wf_interp(sig2, I),
    ensures
        wf_interp(sig, I),
{
    reveal(wf_interp);
    assert forall|f: Sym, args: Seq<Value>| #![trigger sig.funs[f], (I.fun)(f, args)]
        sig.funs.contains_key(f) && all_have_sort(sig.dt, I, args, sig.funs[f].args) implies has_sort(
        sig.dt,
        I,
        (I.fun)(f, args),
        sig.funs[f].ret,
    ) by {
        assert(sig.funs.dom().contains(f));
        assert(sig.funs.dom().subset_of(sig2.funs.dom()));
        assert(sig2.funs.contains_key(f) && sig2.funs[f] == sig.funs[f]);
    }
}

/// A variable stands for its own entry.
pub proof fn lemma_denotes_var(sig: Sig, lits: LitMap, v: nat)
    requires
        v > 0,
        lits.contains_key(v),
    ensures
        lit_denotes(sig, lits, v as int, lits[v]),
{
}

/// Negating a literal negates what it stands for.
pub proof fn lemma_denotes_not(sig: Sig, lits: LitMap, l: Lit, phi: Term)
    requires
        lit_denotes(sig, lits, l, phi),
    ensures
        lit_denotes(sig, lits, -l, Term::Not(Box::new(phi))),
{
    assert(var_of(-l) == var_of(l));
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits), holds(sig.dt, I, Term::Not(Box::new(phi)))]
        wf_interp(sig, I) implies (lit_true(induced(sig.dt, I, lits), -l) == holds(
        sig.dt,
        I,
        Term::Not(Box::new(phi)),
    )) by {
        assert(lit_true(induced(sig.dt, I, lits), l) == holds(sig.dt, I, phi));
    }
}

/// Growing the signature (Skolem constants) or the literal map keeps what a literal stands
/// for.
pub proof fn lemma_denotes_extend(
    sig: Sig,
    sig2: Sig,
    lits: LitMap,
    lits2: LitMap,
    l: Lit,
    phi: Term,
)
    requires
        sig_extends(sig, sig2),
        lits_extend(lits, lits2),
        lit_denotes(sig, lits, l, phi),
    ensures
        lit_denotes(sig2, lits2, l, phi),
{
    assert(lits.contains_key(var_of(l)));
    assert forall|I: Interp| #![trigger induced(sig2.dt, I, lits2), holds(sig2.dt, I, phi)]
        wf_interp(sig2, I) implies (lit_true(induced(sig2.dt, I, lits2), l) == holds(
        sig2.dt,
        I,
        phi,
    )) by {
        lemma_wf_interp_mono(sig, sig2, I);
        assert(lit_true(induced(sig.dt, I, lits), l) == holds(sig.dt, I, phi));
        assert(induced(sig.dt, I, lits)(var_of(l)) == induced(sig2.dt, I, lits2)(var_of(l)));
    }
}

/// `(= a b)` and `(= b a)` stand for the same thing (`make_eq` reuses either orientation).
pub proof fn lemma_denotes_eq_symm(sig: Sig, lits: LitMap, l: Lit, a: Term, b: Term)
    requires
        lit_denotes(sig, lits, l, Term::Eq(Box::new(a), Box::new(b))),
    ensures
        lit_denotes(sig, lits, l, Term::Eq(Box::new(b), Box::new(a))),
{
    let ab = Term::Eq(Box::new(a), Box::new(b));
    let ba = Term::Eq(Box::new(b), Box::new(a));
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits), holds(sig.dt, I, ba)]
        wf_interp(sig, I) implies (lit_true(induced(sig.dt, I, lits), l) == holds(
        sig.dt,
        I,
        ba,
    )) by {
        assert(lit_true(induced(sig.dt, I, lits), l) == holds(sig.dt, I, ab));
        assert(holds(sig.dt, I, ab) == holds(sig.dt, I, ba));
    }
}

/// `make_eq(x, true)`: the literal of a Boolean term `y` stands for `(= y true)`.
pub proof fn lemma_denotes_eq_true(sig: Sig, lits: LitMap, l: Lit, y: Term)
    requires
        lit_denotes(sig, lits, l, y),
        wf_formula(sig, y),
    ensures
        lit_denotes(sig, lits, l, Term::Eq(Box::new(y), Box::new(Term::BoolLit(true)))),
{
    let e = Term::Eq(Box::new(y), Box::new(Term::BoolLit(true)));
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits), holds(sig.dt, I, e)]
        wf_interp(sig, I) implies (lit_true(induced(sig.dt, I, lits), l) == holds(
        sig.dt,
        I,
        e,
    )) by {
        lemma_formula_is_bool(sig, I, y);
        assert(lit_true(induced(sig.dt, I, lits), l) == holds(sig.dt, I, y));
        assert(eval(sig.dt, I, Map::empty(), Term::BoolLit(true)) == Value::Bool(true));
        assert(eval(sig.dt, I, Map::empty(), e) == Value::Bool(
            eval(sig.dt, I, Map::empty(), y) == Value::Bool(true),
        ));
    }
}

/// `make_eq(x, false)`: the negated literal of a Boolean term `y` stands for `(= y false)`.
pub proof fn lemma_denotes_eq_false(sig: Sig, lits: LitMap, l: Lit, y: Term)
    requires
        lit_denotes(sig, lits, l, y),
        wf_formula(sig, y),
    ensures
        lit_denotes(sig, lits, -l, Term::Eq(Box::new(y), Box::new(Term::BoolLit(false)))),
{
    let e = Term::Eq(Box::new(y), Box::new(Term::BoolLit(false)));
    assert(var_of(-l) == var_of(l));
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits), holds(sig.dt, I, e)]
        wf_interp(sig, I) implies (lit_true(induced(sig.dt, I, lits), -l) == holds(
        sig.dt,
        I,
        e,
    )) by {
        lemma_formula_is_bool(sig, I, y);
        assert(lit_true(induced(sig.dt, I, lits), l) == holds(sig.dt, I, y));
        assert(eval(sig.dt, I, Map::empty(), Term::BoolLit(false)) == Value::Bool(false));
        assert(eval(sig.dt, I, Map::empty(), e) == Value::Bool(
            eval(sig.dt, I, Map::empty(), y) == Value::Bool(false),
        ));
    }
}

/// `make_eq(true, true)` / `make_eq(false, true)`: the literal of the constant `b` stands
/// for `(= b true)`.
pub proof fn lemma_denotes_const_eq_true(sig: Sig, lits: LitMap, l: Lit, b: bool)
    requires
        lit_denotes(sig, lits, l, Term::BoolLit(b)),
    ensures
        lit_denotes(
            sig,
            lits,
            l,
            Term::Eq(Box::new(Term::BoolLit(b)), Box::new(Term::BoolLit(true))),
        ),
{
    let e = Term::Eq(Box::new(Term::BoolLit(b)), Box::new(Term::BoolLit(true)));
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits), holds(sig.dt, I, e)]
        wf_interp(sig, I) implies (lit_true(induced(sig.dt, I, lits), l) == holds(
        sig.dt,
        I,
        e,
    )) by {
        assert(lit_true(induced(sig.dt, I, lits), l) == holds(sig.dt, I, Term::BoolLit(b)));
        assert(eval(sig.dt, I, Map::empty(), Term::BoolLit(b)) == Value::Bool(b));
        assert(eval(sig.dt, I, Map::empty(), Term::BoolLit(true)) == Value::Bool(true));
        assert(eval(sig.dt, I, Map::empty(), e) == Value::Bool(Value::Bool(b) == Value::Bool(true)));
    }
}

/// A well-sorted equation with a Boolean constant on one side has a Boolean other side.
pub proof fn lemma_eq_bool_side(sig: Sig, y: Term, b: bool)
    requires
        wf_formula(sig, Term::Eq(Box::new(Term::BoolLit(b)), Box::new(y))) || wf_formula(
            sig,
            Term::Eq(Box::new(y), Box::new(Term::BoolLit(b))),
        ),
    ensures
        wf_formula(sig, y),
{
    assert(sort_of(sig, Map::empty(), Term::BoolLit(b)) == Some(Sort::Bool));
}

/// `make_eq` with a Boolean constant `b` on either side: the literal of `y` (for `b` true) or its
/// negation (for `b` false) stands for `(= b y)` and for `(= y b)`.
pub proof fn lemma_denotes_eq_bool(sig: Sig, lits: LitMap, l: Lit, y: Term, b: bool)
    requires
        lit_denotes(sig, lits, l, y),
        wf_formula(sig, Term::Eq(Box::new(Term::BoolLit(b)), Box::new(y))) || wf_formula(
            sig,
            Term::Eq(Box::new(y), Box::new(Term::BoolLit(b))),
        ),
    ensures
        lit_denotes(
            sig,
            lits,
            if b { l } else { -l },
            Term::Eq(Box::new(Term::BoolLit(b)), Box::new(y)),
        ),
        lit_denotes(
            sig,
            lits,
            if b { l } else { -l },
            Term::Eq(Box::new(y), Box::new(Term::BoolLit(b))),
        ),
{
    lemma_eq_bool_side(sig, y, b);
    let l2 = if b { l } else { -l };
    if b {
        lemma_denotes_eq_true(sig, lits, l, y);
    } else {
        lemma_denotes_eq_false(sig, lits, l, y);
    }
    lemma_denotes_eq_symm(sig, lits, l2, y, Term::BoolLit(b));
}

/// `make_eq` of the two Boolean constants: a literal standing for `b1 == b2` stands for
/// `(= b1 b2)`.
pub proof fn lemma_denotes_const_eq(sig: Sig, lits: LitMap, l: Lit, b1: bool, b2: bool)
    requires
        lit_denotes(sig, lits, l, Term::BoolLit(b1 == b2)),
    ensures
        lit_denotes(
            sig,
            lits,
            l,
            Term::Eq(Box::new(Term::BoolLit(b1)), Box::new(Term::BoolLit(b2))),
        ),
{
    let c = Term::BoolLit(b1 == b2);
    let e = Term::Eq(Box::new(Term::BoolLit(b1)), Box::new(Term::BoolLit(b2)));
    assert forall|I: Interp| #![trigger induced(sig.dt, I, lits), holds(sig.dt, I, e)]
        wf_interp(sig, I) implies (lit_true(induced(sig.dt, I, lits), l) == holds(
        sig.dt,
        I,
        e,
    )) by {
        assert(lit_true(induced(sig.dt, I, lits), l) == holds(sig.dt, I, c));
        assert(eval(sig.dt, I, Map::empty(), Term::BoolLit(b1)) == Value::Bool(b1));
        assert(eval(sig.dt, I, Map::empty(), Term::BoolLit(b2)) == Value::Bool(b2));
        assert(eval(sig.dt, I, Map::empty(), c) == Value::Bool(b1 == b2));
    }
}

} // verus!
