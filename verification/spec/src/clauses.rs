// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The propositional layer: SAT literals, clauses, and how they are tied to
//! terms.
//!
//! In Sundance every SAT variable stands for a Boolean term
//! (`CNFCache.var_map_reverse`, and `edrat-literal` in proofs). That includes
//! Tseitin variables, which stand for the subformula itself, `make_eq` atoms,
//! and Nelson–Oppen atoms. So an interpretation `I` induces a Boolean
//! assignment through the literal map, and no "fresh propositional variable"
//! case is needed.

use crate::semantics::*;
use crate::syntax::*;
use vstd::prelude::*;

verus! {

/// DIMACS literal: `v > 0` is variable `v`, `-v` is its negation, `0` is invalid.
pub type Lit = int;

pub type Clause = Seq<Lit>;

/// SAT variable -> the Boolean term it stands for. Entries are never changed
/// once created; the map only grows.
pub type LitMap = Map<nat, Term>;

pub type Assignment = spec_fn(nat) -> bool;

pub open spec fn var_of(l: Lit) -> nat {
    if l >= 0 { l as nat } else { (-l) as nat }
}

pub open spec fn lit_true(a: Assignment, l: Lit) -> bool {
    if l > 0 { a(l as nat) } else if l < 0 { !a((-l) as nat) } else { false }
}

pub open spec fn clause_sat(a: Assignment, c: Clause) -> bool {
    exists|i: int| #![trigger c[i]] 0 <= i < c.len() && lit_true(a, c[i])
}

pub open spec fn cnf_sat(a: Assignment, db: Seq<Clause>) -> bool {
    forall|j: int| #![trigger db[j]] 0 <= j < db.len() ==> clause_sat(a, db[j])
}

/// What CaDiCaL (trusted) guarantees when it answers UNSAT: no Boolean
/// assignment satisfies every clause it was given.
pub open spec fn prop_unsat(db: Seq<Clause>) -> bool {
    forall|a: Assignment| !cnf_sat(a, db)
}

/// The Boolean assignment induced by an interpretation.
pub open spec fn induced(dt: DtSig, I: Interp, lits: LitMap) -> Assignment {
    |v: nat| holds(dt, I, lits[v])
}

/// `lits2` extends `lits`: existing entries are unchanged.
pub open spec fn lits_extend(lits: LitMap, lits2: LitMap) -> bool {
    forall|v: nat| #![trigger lits.contains_key(v)]
        lits.contains_key(v) ==> lits2.contains_key(v) && lits2[v] == lits[v]
}

/// Every variable in `c` has a term.
pub open spec fn clause_mapped(lits: LitMap, c: Clause) -> bool {
    forall|i: int| #![trigger c[i]] 0 <= i < c.len() ==> c[i] != 0 && lits.contains_key(var_of(c[i]))
}

pub open spec fn db_mapped(lits: LitMap, db: Seq<Clause>) -> bool {
    forall|j: int| #![trigger db[j]] 0 <= j < db.len() ==> clause_mapped(lits, db[j])
}

/// The clause, read through the literal map, holds in every well-formed
/// interpretation of `sig`: a theory lemma (EUF, LIA, datatypes, a quantifier
/// instance `¬∀x.φ ∨ φ[t/x]`, a Tseitin definition `v ↔ (a ∧ b)`, ...).
pub open spec fn valid_clause(sig: Sig, lits: LitMap, c: Clause) -> bool {
    &&& clause_mapped(lits, c)
    &&& forall|I: Interp| #![trigger induced(sig.dt, I, lits)]
        wf_interp(sig, I) ==> clause_sat(induced(sig.dt, I, lits), c)
}

/// The clause holds in every well-formed model of the input assertions `F`
/// (for example, the unit clause for an asserted formula).
pub open spec fn entailed_clause(sig: Sig, F: Seq<Term>, lits: LitMap, c: Clause) -> bool {
    &&& clause_mapped(lits, c)
    &&& forall|I: Interp| #![trigger induced(sig.dt, I, lits)]
        wf_interp(sig, I) && models(sig, I, F) ==> clause_sat(induced(sig.dt, I, lits), c)
}

} // verus!
