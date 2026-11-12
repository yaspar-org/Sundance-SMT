// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The CDCL(T) soundness argument, independent of any solver code.
//!
//! Sundance's theory modules influence the search only by adding clauses. So
//! soundness of `unsat` reduces to one invariant on the clause database
//! (`db_sound`), plus CaDiCaL's (trusted) guarantee `prop_unsat(db)`.
//!
//! `db_sound` says: every model of the input can be extended (by interpreting
//! fresh Skolem symbols) to a model in which every clause in the database
//! holds, read through the literal map. Each kind of clause Sundance emits has
//! a step lemma showing it preserves the invariant:
//!
//! | clause producer                               | step lemma               |
//! |-----------------------------------------------|--------------------------|
//! | Tseitin definitions, theory lemmas, QI, `ite`  | `lemma_add_valid`        |
//! | top-level units of input assertions           | `lemma_add_entailed`     |
//! | new SAT variables (atoms, instances)          | `lemma_extend_lits`      |
//! | skolemization                                 | `skolem.rs::lemma_add_skolem` |

use crate::clauses::*;
use crate::semantics::*;
use crate::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn db_sound(sig0: Sig, F: Seq<Term>, sig: Sig, lits: LitMap, db: Seq<Clause>) -> bool {
    &&& sig_extends(sig0, sig)
    &&& db_mapped(lits, db)
    &&& forall|I: Interp| #![trigger models(sig0, I, F)]
        wf_interp(sig0, I) && models(sig0, I, F) ==> exists|I2: Interp|
            #![trigger induced(sig.dt, I2, lits)]
            {
                &&& wf_interp(sig, I2)
                &&& agrees_on(sig0, I, I2)
                &&& models(sig, I2, F)
                &&& cnf_sat(induced(sig.dt, I2, lits), db)
            }
}

/// The empty database is sound.
pub proof fn lemma_db_sound_empty(sig0: Sig, F: Seq<Term>, lits: LitMap)
    ensures
        db_sound(sig0, F, sig0, lits, Seq::empty()),
{
    assert forall|I: Interp| wf_interp(sig0, I) && models(sig0, I, F) implies exists|I2: Interp|
        #![trigger induced(sig0.dt, I2, lits)]
        {
            &&& wf_interp(sig0, I2)
            &&& agrees_on(sig0, I, I2)
            &&& models(sig0, I2, F)
            &&& cnf_sat(induced(sig0.dt, I2, lits), Seq::<Clause>::empty())
        } by {
        assert(agrees_on(sig0, I, I));
        assert(cnf_sat(induced(sig0.dt, I, lits), Seq::<Clause>::empty()));
    }
    assert(sig0.funs.submap_of(sig0.funs));
    assert(db_mapped(lits, Seq::<Clause>::empty()));
}

/// Adding a valid clause preserves soundness.
pub proof fn lemma_add_valid(
    sig0: Sig,
    F: Seq<Term>,
    sig: Sig,
    lits: LitMap,
    db: Seq<Clause>,
    c: Clause,
)
    requires
        db_sound(sig0, F, sig, lits, db),
        valid_clause(sig, lits, c),
    ensures
        db_sound(sig0, F, sig, lits, db.push(c)),
{
    let db2 = db.push(c);
    assert forall|j: int| 0 <= j < db2.len() implies clause_mapped(lits, #[trigger] db2[j]) by {
        if j < db.len() {
            assert(db2[j] == db[j]);
        }
    }
    assert forall|I: Interp| wf_interp(sig0, I) && models(sig0, I, F) implies exists|I2: Interp|
        #![trigger induced(sig.dt, I2, lits)]
        {
            &&& wf_interp(sig, I2)
            &&& agrees_on(sig0, I, I2)
            &&& models(sig, I2, F)
            &&& cnf_sat(induced(sig.dt, I2, lits), db2)
        } by {
        let I2 = choose|I2: Interp|
            #![trigger induced(sig.dt, I2, lits)]
            {
                &&& wf_interp(sig, I2)
                &&& agrees_on(sig0, I, I2)
                &&& models(sig, I2, F)
                &&& cnf_sat(induced(sig.dt, I2, lits), db)
            };
        let a = induced(sig.dt, I2, lits);
        assert(clause_sat(a, c));
        assert forall|j: int| 0 <= j < db2.len() implies clause_sat(a, #[trigger] db2[j]) by {
            if j < db.len() {
                assert(db2[j] == db[j]);
            }
        }
    }
}

/// Adding a clause entailed by the input assertions preserves soundness.
pub proof fn lemma_add_entailed(
    sig0: Sig,
    F: Seq<Term>,
    sig: Sig,
    lits: LitMap,
    db: Seq<Clause>,
    c: Clause,
)
    requires
        db_sound(sig0, F, sig, lits, db),
        entailed_clause(sig, F, lits, c),
    ensures
        db_sound(sig0, F, sig, lits, db.push(c)),
{
    let db2 = db.push(c);
    assert forall|j: int| 0 <= j < db2.len() implies clause_mapped(lits, #[trigger] db2[j]) by {
        if j < db.len() {
            assert(db2[j] == db[j]);
        }
    }
    assert forall|I: Interp| wf_interp(sig0, I) && models(sig0, I, F) implies exists|I2: Interp|
        #![trigger induced(sig.dt, I2, lits)]
        {
            &&& wf_interp(sig, I2)
            &&& agrees_on(sig0, I, I2)
            &&& models(sig, I2, F)
            &&& cnf_sat(induced(sig.dt, I2, lits), db2)
        } by {
        let I2 = choose|I2: Interp|
            #![trigger induced(sig.dt, I2, lits)]
            {
                &&& wf_interp(sig, I2)
                &&& agrees_on(sig0, I, I2)
                &&& models(sig, I2, F)
                &&& cnf_sat(induced(sig.dt, I2, lits), db)
            };
        let a = induced(sig.dt, I2, lits);
        assert(clause_sat(a, c));
        assert forall|j: int| 0 <= j < db2.len() implies clause_sat(a, #[trigger] db2[j]) by {
            if j < db.len() {
                assert(db2[j] == db[j]);
            }
        }
    }
}

/// Two literal maps that agree on a clause's variables give it the same truth value.
pub proof fn lemma_clause_sat_lits_agree(dt: DtSig, I: Interp, lits: LitMap, lits2: LitMap, c: Clause)
    requires
        clause_mapped(lits, c),
        lits_extend(lits, lits2),
        clause_sat(induced(dt, I, lits), c),
    ensures
        clause_sat(induced(dt, I, lits2), c),
{
    let a = induced(dt, I, lits);
    let a2 = induced(dt, I, lits2);
    let i = choose|i: int| #![trigger c[i]] 0 <= i < c.len() && lit_true(a, c[i]);
    assert(lits.contains_key(var_of(c[i])));
    assert(lits2[var_of(c[i])] == lits[var_of(c[i])]);
    assert(lit_true(a2, c[i]));
}

/// Registering new SAT variables (growing the literal map) preserves soundness.
pub proof fn lemma_extend_lits(
    sig0: Sig,
    F: Seq<Term>,
    sig: Sig,
    lits: LitMap,
    lits2: LitMap,
    db: Seq<Clause>,
)
    requires
        db_sound(sig0, F, sig, lits, db),
        lits_extend(lits, lits2),
    ensures
        db_sound(sig0, F, sig, lits2, db),
{
    assert forall|j: int| 0 <= j < db.len() implies clause_mapped(lits2, #[trigger] db[j]) by {
        assert(clause_mapped(lits, db[j]));
        assert forall|i: int| 0 <= i < db[j].len() implies (#[trigger] db[j][i]) != 0
            && lits2.contains_key(var_of(db[j][i])) by {
            assert(db[j][i] != 0 && lits.contains_key(var_of(db[j][i])));
        }
    }
    assert forall|I: Interp| wf_interp(sig0, I) && models(sig0, I, F) implies exists|I2: Interp|
        #![trigger induced(sig.dt, I2, lits2)]
        {
            &&& wf_interp(sig, I2)
            &&& agrees_on(sig0, I, I2)
            &&& models(sig, I2, F)
            &&& cnf_sat(induced(sig.dt, I2, lits2), db)
        } by {
        let I2 = choose|I2: Interp|
            #![trigger induced(sig.dt, I2, lits)]
            {
                &&& wf_interp(sig, I2)
                &&& agrees_on(sig0, I, I2)
                &&& models(sig, I2, F)
                &&& cnf_sat(induced(sig.dt, I2, lits), db)
            };
        assert forall|j: int| 0 <= j < db.len() implies clause_sat(
            induced(sig.dt, I2, lits2),
            #[trigger] db[j],
        ) by {
            lemma_clause_sat_lits_agree(sig.dt, I2, lits, lits2, db[j]);
        }
        assert(cnf_sat(induced(sig.dt, I2, lits2), db));
    }
}

/// **Main meta-theorem.** If every clause handed to the SAT solver keeps the
/// database sound, and the SAT solver reports the database propositionally
/// unsatisfiable, then the input is unsatisfiable.
pub proof fn theorem_cdcl_t_unsat_sound(
    sig0: Sig,
    F: Seq<Term>,
    sig: Sig,
    lits: LitMap,
    db: Seq<Clause>,
)
    requires
        db_sound(sig0, F, sig, lits, db),
        prop_unsat(db),
    ensures
        !satisfiable(sig0, F),
{
    if satisfiable(sig0, F) {
        let I = choose|I: Interp| wf_interp(sig0, I) && models(sig0, I, F);
        assert(models(sig0, I, F));
        let I2 = choose|I2: Interp|
            #![trigger induced(sig.dt, I2, lits)]
            {
                &&& wf_interp(sig, I2)
                &&& agrees_on(sig0, I, I2)
                &&& models(sig, I2, F)
                &&& cnf_sat(induced(sig.dt, I2, lits), db)
            };
        assert(!cnf_sat(induced(sig.dt, I2, lits), db));
    }
}

} // verus!

verus! {

/// Soundness only depends on which clauses the database contains: dropping or reordering
/// clauses keeps it. (Used to reorder `added ++ queued` when either part grows.)
pub proof fn lemma_db_sound_sub(
    sig0: Sig,
    F: Seq<Term>,
    sig: Sig,
    lits: LitMap,
    db: Seq<Clause>,
    db2: Seq<Clause>,
)
    requires
        db_sound(sig0, F, sig, lits, db),
        db_includes(db, db2),
    ensures
        db_sound(sig0, F, sig, lits, db2),
{
    assert forall|j: int| 0 <= j < db2.len() implies clause_mapped(lits, #[trigger] db2[j]) by {
        assert(db.contains(db2[j]));
        let k = choose|k: int| 0 <= k < db.len() && db[k] == db2[j];
        assert(clause_mapped(lits, db[k]));
    }
    assert forall|I: Interp| wf_interp(sig0, I) && models(sig0, I, F) implies exists|I2: Interp|
        #![trigger induced(sig.dt, I2, lits)]
        {
            &&& wf_interp(sig, I2)
            &&& agrees_on(sig0, I, I2)
            &&& models(sig, I2, F)
            &&& cnf_sat(induced(sig.dt, I2, lits), db2)
        } by {
        let I2 = choose|I2: Interp|
            #![trigger induced(sig.dt, I2, lits)]
            {
                &&& wf_interp(sig, I2)
                &&& agrees_on(sig0, I, I2)
                &&& models(sig, I2, F)
                &&& cnf_sat(induced(sig.dt, I2, lits), db)
            };
        let a = induced(sig.dt, I2, lits);
        assert forall|j: int| 0 <= j < db2.len() implies clause_sat(a, #[trigger] db2[j]) by {
            assert(db.contains(db2[j]));
            let k = choose|k: int| 0 <= k < db.len() && db[k] == db2[j];
            assert(clause_sat(a, db[k]));
        }
    }
}

} // verus!
