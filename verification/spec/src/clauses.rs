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

verus! {

/// Every literal of `c` occurs in `d`, so `c` implies `d` (and `d` is at most as strong).
pub open spec fn clause_subset(c: Clause, d: Clause) -> bool {
    forall|i: int| #![trigger c[i]] 0 <= i < c.len() ==> d.contains(c[i])
}

/// Every clause of `db2` is implied by some clause of `db1`: any assignment that
/// satisfies `db1` satisfies `db2`. For example, `db2` holds the clauses of `db1`
/// with their literals reordered (CaDiCaL's external-clause callback delivers a
/// clause in reverse), or `db2` is a sub-multiset of `db1`.
pub open spec fn db_implies(db1: Seq<Clause>, db2: Seq<Clause>) -> bool {
    forall|j: int| #![trigger db2[j]] 0 <= j < db2.len() ==> implied_by(db1, db2[j])
}

/// Some clause of `db` implies `d`.
pub open spec fn implied_by(db: Seq<Clause>, d: Clause) -> bool {
    exists|k: int| #![trigger db[k]] 0 <= k < db.len() && clause_subset(db[k], d)
}

pub proof fn lemma_clause_subset_sat(a: Assignment, c: Clause, d: Clause)
    requires
        clause_subset(c, d),
        clause_sat(a, c),
    ensures
        clause_sat(a, d),
{
    let i = choose|i: int| #![trigger c[i]] 0 <= i < c.len() && lit_true(a, c[i]);
    assert(d.contains(c[i]));
    let k = choose|k: int| 0 <= k < d.len() && d[k] == c[i];
    assert(lit_true(a, d[k]));
}

/// Weakening: if `db1` implies `db2` and `db2` is propositionally unsatisfiable, so is
/// `db1`. This is how CaDiCaL's verdict on the clauses it *received* transfers to the
/// clauses Sundance *queued*, and from those to the ghost database.
pub proof fn lemma_prop_unsat_weaken(db1: Seq<Clause>, db2: Seq<Clause>)
    requires
        db_implies(db1, db2),
        prop_unsat(db2),
    ensures
        prop_unsat(db1),
{
    assert forall|a: Assignment| !cnf_sat(a, db1) by {
        if cnf_sat(a, db1) {
            assert forall|j: int| #![trigger db2[j]] 0 <= j < db2.len() implies clause_sat(
                a,
                db2[j],
            ) by {
                let k = choose|k: int| #![trigger db1[k]]
                    0 <= k < db1.len() && clause_subset(db1[k], db2[j]);
                lemma_clause_subset_sat(a, db1[k], db2[j]);
            }
            assert(cnf_sat(a, db2));
        }
    }
}

pub proof fn lemma_clause_subset_refl(c: Clause)
    ensures
        clause_subset(c, c),
{
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies c.contains(c[i]) by {}
}

/// Every clause of `db2` occurs in `db1` (for example, `db1` is the ghost database and
/// `db2` the clauses queued for CaDiCaL).
pub open spec fn db_includes(db1: Seq<Clause>, db2: Seq<Clause>) -> bool {
    forall|j: int| #![trigger db2[j]] 0 <= j < db2.len() ==> db1.contains(db2[j])
}

pub proof fn lemma_db_includes_implies(db1: Seq<Clause>, db2: Seq<Clause>)
    requires
        db_includes(db1, db2),
    ensures
        db_implies(db1, db2),
{
    assert forall|j: int| #![trigger db2[j]] 0 <= j < db2.len() implies implied_by(
        db1,
        db2[j],
    ) by {
        assert(db1.contains(db2[j]));
        let k = choose|k: int| 0 <= k < db1.len() && db1[k] == db2[j];
        lemma_clause_subset_refl(db2[j]);
        assert(clause_subset(db1[k], db2[j]));
    }
}

/// `db_implies` is compatible with prefixing both sides by the same clauses.
pub proof fn lemma_db_implies_append(base: Seq<Clause>, db1: Seq<Clause>, db2: Seq<Clause>)
    requires
        db_implies(db1, db2),
    ensures
        db_implies(base + db1, base + db2),
{
    let l = base + db1;
    let r = base + db2;
    assert forall|j: int| #![trigger r[j]] 0 <= j < r.len() implies implied_by(l, r[j]) by {
        if j < base.len() {
            assert(r[j] == base[j] && l[j] == base[j]);
            lemma_clause_subset_refl(base[j]);
            assert(clause_subset(l[j], r[j]));
        } else {
            let j2 = j - base.len();
            assert(r[j] == db2[j2]);
            let k = choose|k: int| #![trigger db1[k]]
                0 <= k < db1.len() && clause_subset(db1[k], db2[j2]);
            assert(l[base.len() + k] == db1[k]);
            assert(clause_subset(l[base.len() + k], r[j]));
        }
    }
}

} // verus!
