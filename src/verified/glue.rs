// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified glue between the solver and CaDiCaL (P1.6–P1.8).
//!
//! [`Glue`] owns the external-clause queue and the ghost state of the soundness proof. Every
//! clause that reaches CaDiCaL passes through one of its methods:
//! * input clauses (`cdcl.rs`, before `solve()`): [`Glue::add_input_clause`] and
//!   [`Glue::add_side_clause`], which call `cadical_spec::add_clause`;
//! * external clauses (the propagator, during `solve()`): [`Glue::push_valid`] and the
//!   admitted choke points [`Glue::push_theory`], [`Glue::push_instance`] and
//!   [`Glue::push_skolem`]. CaDiCaL pulls them with [`Glue::next_lit`].
//!
//! The `unsat` answer comes from [`Glue::unsat`], whose postcondition is the top-level
//! theorem: `unsat_sound(sig0, F, Unsat)`, where [`Glue::new`] fixes `sig0 = ctx_sig(ctx)`
//! and `F = view_all(sig0, assertions)` under the trusted input precondition `input_ok`.
//!
//! **Ghost state.** `SolverGhost` (`sundance_spec::top`) is assembled from:
//! * `sig`, `lits`: snapshots of the `CNFCache`'s ghost `sig()`/`lits()`, refreshed at every
//!   call that takes the cache ([`Glue::tracks`]: the cache has only grown since);
//! * `db`: `base` (the clauses given to CaDiCaL directly, `= added(s)`) followed by the queued
//!   clauses (`ClauseQueue::queued`).
//!
//! [`Glue::inv`] is `solver_inv` of that ghost state, plus `ClauseQueue::wf` and the P0.6
//! freshness invariant `names_interned`. All fields are private, every constructor and
//! `&mut` method ensures `inv()`, and `sig0`/`F` never change. So `inv()` holds of every
//! `Glue` value, and the `requires inv()` at unverified call sites is discharged by this
//! encapsulation (a Verus `type_invariant` would say the same, but it rejects `&mut` calls
//! that may unwind, such as `Vec::push`).
//!
//! **Admits.** Each clause producer is an `assume` at its choke point, tagged `ADMIT (A…)`
//! (`VERIFICATION_PLAN.md` §6, P1.8). Later phases prove the producers and switch their call
//! sites to [`Glue::push_valid`], which needs no admit.

use crate::verified::cadical_spec;
#[cfg(verus_only)]
use crate::verified::cadical_spec::added;
use crate::verified::clause_queue::*;
use crate::verified::cnf_cache::CNFCache;
#[cfg(verus_only)]
use crate::verified::view::*;
#[cfg(verus_only)]
use crate::verified::yaspar_spec::*;
use cadical_sys::CaDiCal;
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::soundness::*;
use sundance_spec::syntax::{Sig, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::top::*;
use vstd::prelude::*;
use yaspar_ir::ast::{Context, Term};

verus! {

// The ghost fields are erased by `cargo build`.
#[allow(dead_code)]
pub struct Glue {
    /// External clauses waiting for CaDiCaL.
    queue: ClauseQueue,
    /// The input signature (`ctx_sig(ctx)`). Never changes.
    sig0: Ghost<Sig>,
    /// The views of the input assertions (`F`). Never changes.
    inputs: Ghost<Seq<STerm>>,
    /// The current signature (`sig0` plus Skolem constants, P3.3).
    sig: Ghost<Sig>,
    /// The literal map, as of the last call that took the cache.
    lits: Ghost<LitMap>,
    /// Interned strings every symbol of `sig` is drawn from (P0.6; grows in P3.3).
    strs: Ghost<Set<Seq<char>>>,
    /// The clauses given to CaDiCaL directly (`added(s)`).
    base: Ghost<Seq<Clause>>,
}

impl Glue {
    pub closed spec fn sig0(&self) -> Sig {
        self.sig0@
    }

    pub closed spec fn inputs(&self) -> Seq<STerm> {
        self.inputs@
    }

    pub closed spec fn sig(&self) -> Sig {
        self.sig@
    }

    pub closed spec fn lits(&self) -> LitMap {
        self.lits@
    }

    pub closed spec fn base(&self) -> Seq<Clause> {
        self.base@
    }

    pub closed spec fn queue(&self) -> ClauseQueue {
        self.queue
    }

    /// The ghost clause database: everything given to CaDiCaL directly, then everything
    /// queued.
    pub open spec fn db(&self) -> Seq<Clause> {
        self.base() + self.queue().queued()
    }

    pub open spec fn ghost(&self) -> SolverGhost {
        SolverGhost { sig: self.sig(), lits: self.lits(), db: self.db() }
    }

    /// The global invariant.
    pub closed spec fn inv(&self) -> bool {
        &&& solver_inv(self.sig0@, self.inputs@, self.ghost())
        &&& self.queue.wf()
        &&& names_interned(self.sig@, self.strs@)
    }

    /// `cache` is the solver's cache, and it has only grown since the last call that took
    /// it. Every `&mut CNFCache` method keeps `sig()` and ensures `lits_extend`, so this
    /// holds whenever the caller passes the same cache (`SolverState::cnf_cache`).
    pub open spec fn tracks(&self, cache: &CNFCache) -> bool {
        &&& cache.inv()
        &&& cache.sig() == self.sig()
        &&& lits_extend(self.lits(), cache.lits())
    }

    /// The fixed part of the ghost state is unchanged.
    pub open spec fn same_top(&self, other: Glue) -> bool {
        &&& self.sig0() == other.sig0()
        &&& self.inputs() == other.inputs()
        &&& self.sig() == other.sig()
    }

    /// The verified entry point: no clause given or queued yet. The cache may already hold
    /// the input's Tseitin variables.
    ///
    /// `input_ok` is the trusted hypothesis of the theorem (T-F1, T-F2, T-Y6, T-Y7, T-Y9).
    /// `cache.sig() == ctx_sig(ctx)` holds because `SolverState::new` builds the cache with
    /// `CNFCache::new_for(ctx)`, nothing changes its signature before `solve()`, and the
    /// `Context` declares nothing after typechecking.
    pub fn new(ctx: &Context, cache: &CNFCache, fs: &[Term]) -> (r: Self)
        requires
            input_ok(*ctx, fs@),
            cache.inv(),
            cache.sig() == ctx_sig(*ctx),
        ensures
            r.inv(),
            r.sig0() == ctx_sig(*ctx),
            r.inputs() == view_all(ctx_sig(*ctx), fs@),
            r.base() == Seq::<Clause>::empty(),
            r.tracks(cache),
            r.queue().idle(),
    {
        let _ = (ctx, cache, fs);
        let r = Glue {
            queue: ClauseQueue::new(),
            sig0: Ghost(ctx_sig(*ctx)),
            inputs: Ghost(view_all(ctx_sig(*ctx), fs@)),
            sig: Ghost(ctx_sig(*ctx)),
            lits: Ghost(cache.lits()),
            strs: Ghost(interned(*ctx)),
            base: Ghost(Seq::empty()),
        };
        proof {
            cache.lemma_inv_lits_wf();
            lemma_db_sound_empty(r.sig0@, r.inputs@, r.lits@);
            assert(r.db() =~= Seq::<Clause>::empty());
        }
        r
    }

    /// Refresh the `lits` snapshot from the cache (ghost only).
    #[inline(always)]
    fn sync(&mut self, cache: &CNFCache)
        requires
            old(self).inv(),
            old(self).tracks(cache),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).lits() == cache.lits(),
            final(self).base() == old(self).base(),
            final(self).queue() == old(self).queue(),
            final(self).tracks(cache),
    {
        let _ = cache;
        let ghost lits = self.lits@;
        proof {
            lemma_extend_lits(self.sig0@, self.inputs@, self.sig@, lits, cache.lits(), self.db());
            cache.lemma_inv_lits_wf();
        }
        self.lits = Ghost(cache.lits());
    }

    // ---------------------------------------------------------------------------------
    // Clauses given to CaDiCaL directly (before `solve()`)
    // ---------------------------------------------------------------------------------

    /// Give CaDiCaL a clause that holds in every model of the input (`entailed_clause`;
    /// valid clauses are entailed too). `s` must be the solver this `Glue` was built for, so
    /// that `added(s) == base()`: every `cadical_spec::add_clause` call goes through here.
    fn add_entailed(&mut self, s: &mut CaDiCal, cache: &CNFCache, c: &[i32])
        requires
            old(self).inv(),
            old(self).tracks(cache),
            old(self).lits() == cache.lits(),
            added(*old(s)) == old(self).base(),
            entailed_clause(old(self).sig(), old(self).inputs(), cache.lits(), clause_of(c@)),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            added(*final(s)) == final(self).base(),
    {
        let _ = cache;
        let ghost cl = clause_of(c@);
        let ghost db = self.db();
        let ghost base = self.base@;
        let ghost queued = self.queue.queued();
        proof {
            lemma_clause_lits_ok(cache, c@);
            lemma_add_entailed(self.sig0@, self.inputs@, self.sig@, self.lits@, db, cl);
        }
        cadical_spec::add_clause(s, c);
        self.base = Ghost(base.push(cl));
        proof {
            lemma_reorder_base_push(self.sig0@, self.inputs@, self.sig@, self.lits@, base, queued, cl);
            assert(self.db() =~= base.push(cl) + queued);
        }
    }

    /// An input clause: a Tseitin definition (valid) or the top-level unit of an asserted
    /// formula (entailed), `cdcl.rs`.
    pub fn add_input_clause(&mut self, s: &mut CaDiCal, cache: &CNFCache, c: &[i32])
        requires
            old(self).inv(),
            old(self).tracks(cache),
            added(*old(s)) == old(self).base(),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            added(*final(s)) == final(self).base(),
    {
        self.sync(cache);
        proof {
            // ADMIT (A1): Tseitin definitions are valid and the top units are entailed (P2.1, P2.2).
            assume(entailed_clause(self.sig@, self.inputs@, self.lits@, clause_of(c@)));
        }
        self.add_entailed(s, cache, c);
    }

    /// An input side constraint (`preprocess::check_for_function_bool`: `ite`, `abs`,
    /// Boolean terms under functions, datatype axioms), `cdcl.rs`.
    pub fn add_side_clause(&mut self, s: &mut CaDiCal, cache: &CNFCache, c: &[i32])
        requires
            old(self).inv(),
            old(self).tracks(cache),
            added(*old(s)) == old(self).base(),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            added(*final(s)) == final(self).base(),
    {
        self.sync(cache);
        proof {
            // ADMIT (A2): the side constraints are valid (P2.3, P6.1).
            assume(valid_clause(self.sig@, self.lits@, clause_of(c@)));
            lemma_valid_entailed(self.sig@, self.inputs@, self.lits@, clause_of(c@));
        }
        self.add_entailed(s, cache, c);
    }

    // ---------------------------------------------------------------------------------
    // External clauses (queued during `solve()`)
    // ---------------------------------------------------------------------------------

    /// Queue `c`, given that the database stays sound with it.
    fn push_sound(&mut self, cache: &CNFCache, c: Vec<i32>)
        requires
            old(self).inv(),
            old(self).tracks(cache),
            old(self).lits() == cache.lits(),
            clause_mapped(cache.lits(), clause_of(c@)),
            db_sound(
                old(self).sig0(),
                old(self).inputs(),
                old(self).sig(),
                cache.lits(),
                old(self).db().push(clause_of(c@)),
            ),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            final(self).base() == old(self).base(),
    {
        let _ = cache;
        let ghost db = self.db();
        let ghost cl = clause_of(c@);
        proof {
            lemma_clause_lits_ok(cache, c@);
        }
        self.queue.push(c);
        proof {
            assert(self.db() =~= db.push(cl));
        }
    }

    /// Queue a clause that is valid under the current literal map. This is the endpoint for
    /// proved clause producers; it needs no admit.
    pub fn push_valid(&mut self, cache: &CNFCache, c: Vec<i32>)
        requires
            old(self).inv(),
            old(self).tracks(cache),
            valid_clause(old(self).sig(), cache.lits(), clause_of(c@)),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            final(self).base() == old(self).base(),
    {
        self.sync(cache);
        proof {
            lemma_add_valid(self.sig0@, self.inputs@, self.sig@, self.lits@, self.db(), clause_of(c@));
        }
        self.push_sound(cache, c);
    }

    /// The theory-lemma choke point (`CustomExternalPropagator::queue_theory_clause`):
    /// e-graph, arithmetic, Nelson–Oppen and datatype conflicts and lemmas.
    pub fn push_theory(&mut self, cache: &CNFCache, c: Vec<i32>)
        requires
            old(self).inv(),
            old(self).tracks(cache),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            final(self).base() == old(self).base(),
    {
        proof {
            // ADMIT (A3): theory lemmas are valid (P4, P5, P6).
            assume(valid_clause(self.sig@, cache.lits(), clause_of(c@)));
        }
        self.push_valid(cache, c);
    }

    /// A clause of a quantifier instantiation (the guarded instance or its Tseitin
    /// definitions, `quantifiers/`).
    pub fn push_instance(&mut self, cache: &CNFCache, c: Vec<i32>)
        requires
            old(self).inv(),
            old(self).tracks(cache),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            final(self).base() == old(self).base(),
    {
        proof {
            // ADMIT (A4): instance clauses are valid (P3.1, P3.2).
            assume(valid_clause(self.sig@, cache.lits(), clause_of(c@)));
        }
        self.push_valid(cache, c);
    }

    /// A clause of a Skolemization (`quantifiers/skolem.rs`). Skolem clauses are not valid;
    /// they keep the database sound once the signature is extended by the Skolem constants
    /// (`lemma_add_skolem`, P3.3). Until then the step itself is admitted.
    pub fn push_skolem(&mut self, cache: &CNFCache, c: Vec<i32>)
        requires
            old(self).inv(),
            old(self).tracks(cache),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            final(self).base() == old(self).base(),
    {
        self.sync(cache);
        proof {
            // ADMIT (A5): the Skolemization step keeps the database sound (P3.3, P3.4).
            assume(clause_mapped(self.lits@, clause_of(c@)));
            assume(db_sound(self.sig0@, self.inputs@, self.sig@, self.lits@, self.db().push(clause_of(c@))));
        }
        self.push_sound(cache, c);
    }

    /// Whether no external clause is waiting (`cb_has_external_clause`).
    pub fn is_empty(&self) -> bool {
        self.queue.is_empty()
    }

    /// The length of the next external clause (for statistics).
    pub fn next_len(&self) -> usize {
        self.queue.next_len()
    }

    /// The external clauses waiting to be delivered (for debug output).
    pub fn pending(&self) -> &Vec<Vec<i32>> {
        self.queue.pending()
    }

    /// `cb_add_external_clause_lit`: the next literal of the external clause being
    /// delivered, or `0` at its end. Changes no ghost state.
    pub fn next_lit(&mut self) -> (r: i32)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).lits() == old(self).lits(),
            final(self).base() == old(self).base(),
    {
        let r = self.queue.next_lit();
        proof {
            assert(self.db() == old(self).db());
        }
        r
    }

    // ---------------------------------------------------------------------------------
    // The `unsat` exit
    // ---------------------------------------------------------------------------------

    /// Whether CaDiCaL's last `solve()` returned `UNSATISFIABLE`. If so, the input is
    /// unsatisfiable: this postcondition is the phase-1 theorem.
    ///
    /// `s` must be the solver this `Glue` was built for and is connected to, so that
    /// `added(s) == base()` (`solve()` keeps `added`, T-C1) and `self`'s queue is the one
    /// CaDiCaL pulled from (`cadical_spec::unsat_certificate`).
    pub fn unsat(&self, s: &CaDiCal) -> (r: bool)
        requires
            self.inv(),
            added(*s) == self.base(),
        ensures
            r ==> unsat_sound(self.sig0(), self.inputs(), SolveResult::Unsat),
    {
        let r = cadical_spec::cadical_unsat(s, &self.queue);
        proof {
            if r {
                theorem_top_level_unsat(self.sig0@, self.inputs@, self.ghost());
            }
        }
        r
    }
}

/// A clause over allocated variables is one CaDiCaL accepts.
proof fn lemma_clause_lits_ok(cache: &CNFCache, c: Seq<i32>)
    requires
        cache.inv(),
        clause_mapped(cache.lits(), clause_of(c)),
    ensures
        lits_ok(c),
{
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies lit_ok(c[i] as int) by {
        assert(clause_of(c)[i] == c[i] as int);
        cache.lemma_mapped_lit_ok(c[i] as int);
    }
}

/// A valid clause is entailed.
proof fn lemma_valid_entailed(sig: Sig, F: Seq<STerm>, lits: LitMap, c: Clause)
    requires
        valid_clause(sig, lits, c),
    ensures
        entailed_clause(sig, F, lits, c),
{
}

/// `(base ++ queued).push(c)` and `base.push(c) ++ queued` contain the same clauses.
proof fn lemma_reorder_base_push(
    sig0: Sig,
    F: Seq<STerm>,
    sig: Sig,
    lits: LitMap,
    base: Seq<Clause>,
    queued: Seq<Clause>,
    c: Clause,
)
    requires
        db_sound(sig0, F, sig, lits, (base + queued).push(c)),
    ensures
        db_sound(sig0, F, sig, lits, base.push(c) + queued),
{
    let db1 = (base + queued).push(c);
    let db2 = base.push(c) + queued;
    assert forall|j: int| #![trigger db2[j]] 0 <= j < db2.len() implies db1.contains(db2[j]) by {
        let na = base.len() as int;
        if j < na {
            assert(db2[j] == db1[j]);
        } else if j == na {
            assert(db2[j] == c && db1[(base + queued).len() as int] == c);
        } else {
            assert(db2[j] == db1[j - 1]);
        }
    }
    lemma_db_sound_sub(sig0, F, sig, lits, db1, db2);
}

} // verus!

impl std::fmt::Debug for Glue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.queue.fmt(f)
    }
}
