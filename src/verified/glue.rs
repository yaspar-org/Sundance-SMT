// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified glue between the solver and the SAT solver (Sunstone, or CaDiCaL with the
//! `cadical` feature).
//!
//! [`Glue`] owns the external-clause queue and the ghost state of the soundness proof. Every
//! clause that reaches the SAT solver passes through one of its methods:
//! * input clauses (before `solve()`): `main` buffers the input CNF ([`Glue::encode_input`]) and the side constraints ([`Glue::side_constraints`]), and the
//!   driver gives them to the SAT solver with [`Glue::add_buffered_sunstone`] (Sunstone's
//!   verified `add_clause`) or `Glue::add_buffered_cadical` (`cadical_spec::add_clause`);
//! * external clauses (the propagator, during `solve()`): [`Glue::push_valid`],
//!   [`Glue::push_proved`] (e-graph conflicts, including the Nelson–Oppen probe
//!   conflicts, `euf::conflict_clause`; the trichotomies; the lazy datatype lemmas, `dt_lazy`;
//!   the occurs-check conflicts; the arithmetic conflicts, `ArithTranslator::check_backend`),
//!   [`Glue::push_buffered`] (quantifier instances, `instance.rs`) and the Skolemization batch
//!   [`Glue::push_skolem_batch`]. They leave the queue through [`Glue::next_lit`] (Sunstone's
//!   shell, or CaDiCaL and MiniSat pulling them). The arithmetic
//!   conflicts of the backends outside the verified configuration go through
//!   [`Glue::push_unverified`], whose precondition is `false`.
//!
//! On CaDiCaL, the `unsat` answer comes from `Glue::unsat_cadical`, whose postcondition is the
//! top-level theorem: `unsat_sound(sig0, F, Unsat)`, where [`Glue::new`] fixes `sig0 = ctx_sig(ctx)`
//! and `F = view_all(sig0, assertions)` under the trusted input precondition `input_ok`.
//!
//! **Ghost state.** `SolverGhost` (`sundance_spec::top`) is assembled from:
//! * `sig`, `lits`: snapshots of the `CNFCache`'s ghost `sig()`/`lits()`, refreshed at every
//!   call that takes the cache (`Glue::tracks`: the cache has only grown since);
//! * `db`: `base` (the clauses given to the SAT solver directly: Sunstone's `clauses()`, or
//!   CaDiCaL's `added(s)`) followed by the queued
//!   clauses (`ClauseQueue::queued`).
//!
//! `Glue::inv` is `solver_inv` of that ghost state, plus `ClauseQueue::wf` and the Skolem
//! freshness invariant `names_interned`. All fields are private, every constructor and
//! `&mut` method ensures `inv()`, and `sig0`/`F` never change. So `inv()` holds of every
//! `Glue` value, and the `requires inv()` at unverified call sites is discharged by this
//! encapsulation (a Verus `type_invariant` would say the same, but it rejects `&mut` calls
//! that may unwind, such as `Vec::push`).
//!
//! **Admits.** None: every clause producer of the verified configuration is proved, so no
//! choke point `assume`s anything (the last admit, `ADMIT (A3)` of the arithmetic conflicts, is
//! discharged; `VERIFICATION_PLAN.md`).

use crate::solver_state::SolverState;
#[cfg(feature = "cadical")]
use crate::verified::cadical_spec;
#[cfg(all(feature = "cadical", verus_only))]
use crate::verified::cadical_spec::added;
use crate::verified::clause_buf::ClauseBuf;
use crate::verified::clause_queue::*;
use crate::verified::cnf_cache::CNFCache;
use crate::verified::nnf::nnf;
use crate::verified::sig_anchor::SigAnchor;
use crate::verified::skolem::SkolemBatch;
use crate::verified::solver_state_spec::*;
use crate::verified::tseitin::tseitin;
#[cfg(verus_only)]
use crate::verified::view::*;
#[cfg(verus_only)]
use crate::verified::yaspar_spec::*;
#[cfg(feature = "cadical")]
use cadical_sys::CaDiCal;
use std::rc::Rc;
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::denote::lemma_wf_interp_mono;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
#[cfg(verus_only)]
use sundance_spec::skolem::*;
#[cfg(verus_only)]
use sundance_spec::soundness::*;
#[cfg(verus_only)]
use sundance_spec::syntax::sig_extends;
use sundance_spec::syntax::{Sig, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::top::*;
#[cfg(verus_only)]
use sundance_spec::tseitin::*;
#[cfg(verus_only)]
use sundance_spec::typing::lemma_sort_of_extends;
use vstd::prelude::*;
use yaspar_ir::ast::{Context, Term};

verus! {

// The ghost fields are erased by `cargo build`.
#[allow(dead_code)]
pub struct Glue {
    /// External clauses waiting for CaDiCaL.
    queue: ClauseQueue,
    /// The input assertions (after let-elimination and `define-fun` inlining).
    assertions: Vec<Term>,
    /// The CNF of the assertions (Tseitin definitions and top-level units), in order. All proved.
    input: ClauseBuf,
    /// The input side constraints (`side_constraints`), in order. All proved.
    side: ClauseBuf,
    /// The input signature (`ctx_sig(ctx)`). Never changes.
    sig0: Ghost<Sig>,
    /// The views of the input assertions (`F`). Never changes.
    inputs: Ghost<Seq<STerm>>,
    /// The current signature (`sig0` plus Skolem constants).
    sig: Ghost<Sig>,
    /// The literal map, as of the last call that took the cache.
    lits: Ghost<LitMap>,
    /// Interned strings every symbol of `sig` is drawn from (grows with Skolemization).
    strs: Ghost<Set<Seq<char>>>,
    /// The clauses given to CaDiCaL directly (`added(s)`).
    base: Ghost<Seq<Clause>>,
    /// `sig`, as exec data.
    anchor: Rc<SigAnchor>,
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
        &&& self.inputs@ == view_all(self.sig0@, self.assertions@)
        &&& forall|i: int| 0 <= i < self.assertions@.len() ==> in_fragment(#[trigger] self.assertions@[i])
        &&& self.buf_ok(&self.input)
        &&& self.input.proved_from(0)
        &&& self.buf_ok(&self.side)
        &&& self.side.proved_from(0)
        &&& self.sig0@ == input_sig()
        &&& self.sig@ == self.anchor.sig()
    }

    /// The current signature, as exec data.
    pub fn anchor(&self) -> (r: &SigAnchor)
        requires
            self.inv(),
        ensures
            r.sig() == self.sig(),
    {
        &self.anchor
    }

    /// Every variable stands for a closed, well-sorted formula of the current signature.
    pub proof fn lemma_lits_wf(&self)
        requires
            self.inv(),
        ensures
            lits_wf(self.sig(), self.lits()),
            wf_sig(self.sig()),
    {
    }

    /// The input signature is the anchored one (T-Y4).
    pub proof fn lemma_sig0(&self)
        requires
            self.inv(),
        ensures
            self.sig0() == input_sig(),
    {
    }

    /// `b` collects clauses entailed by the input, under an older snapshot of the cache. The
    /// buffers are filled and drained before `solve()`, so their signature is the input one, not
    /// the current one (which Skolemization grows).
    pub open spec fn buf_ok(&self, b: &ClauseBuf) -> bool {
        &&& b.wf()
        &&& b.hyps() == self.inputs()
        &&& b.sig() == self.sig0()
        &&& lits_extend(b.lits(), self.lits())
    }

    pub closed spec fn input_buf(&self) -> ClauseBuf {
        self.input
    }

    pub closed spec fn side_buf(&self) -> ClauseBuf {
        self.side
    }

    pub closed spec fn num_inputs_spec(&self) -> int {
        self.assertions@.len() as int
    }

    /// `cache` is the solver's cache, and it has only grown since the last call that took
    /// it. Every `&mut CNFCache` method keeps `sig()` and ensures `lits_extend`, so this
    /// holds whenever the caller passes the same cache (`SolverState::cnf_cache`).
    pub open spec fn tracks(&self, cache: &CNFCache) -> bool {
        &&& cache.inv()
        &&& cache.sig() == self.sig()
        &&& cache.vsig() == self.sig()
        &&& lits_extend(self.lits(), cache.lits())
    }

    /// The fixed part of the ghost state is unchanged.
    pub open spec fn same_top(&self, other: Glue) -> bool {
        &&& self.sig0() == other.sig0()
        &&& self.inputs() == other.inputs()
        &&& self.sig() == other.sig()
        &&& self.num_inputs_spec() == other.num_inputs_spec()
    }

    /// The buffered input clauses are unchanged.
    pub open spec fn same_bufs(&self, other: Glue) -> bool {
        &&& self.input_buf().view() == other.input_buf().view()
        &&& self.side_buf().view() == other.side_buf().view()
    }

    /// The verified entry point: no clause given or queued yet. The cache may already hold
    /// some variables (`true`/`false`).
    ///
    /// `input_ok` is the trusted hypothesis of the theorem (T-F1, T-F2, T-Y6, T-Y7, T-Y9).
    /// `cache.sig() == cache.vsig() == ctx_sig(ctx)` holds because `SolverState::new` builds the
    /// cache with `CNFCache::new_for(ctx)`, nothing changes its signatures before `solve()`, and
    /// the `Context` declares nothing after typechecking.
    ///
    /// `ctx` is the run's one `Context`, whose signature `input_sig()` stands for (T-Y4).
    pub fn new(ctx: &Context, cache: &CNFCache, fs: Vec<Term>) -> (r: Self)
        requires
            ctx_sig(*ctx) == input_sig(),
            input_ok(*ctx, fs@),
            cache.inv(),
            cache.sig() == ctx_sig(*ctx),
            cache.vsig() == ctx_sig(*ctx),
        ensures
            r.inv(),
            r.sig0() == ctx_sig(*ctx),
            r.inputs() == view_all(ctx_sig(*ctx), fs@),
            r.num_inputs_spec() == fs@.len(),
            r.base() == Seq::<Clause>::empty(),
            r.tracks(cache),
            r.queue().idle(),
            r.queue().delivered() == Seq::<Clause>::empty(),
            r.queue().emitted() == Seq::<int>::empty(),
            r.input_buf().view().len() == 0,
            r.side_buf().view().len() == 0,
    {
        let _ = ctx;
        let ghost inputs = view_all(ctx_sig(*ctx), fs@);
        let input = ClauseBuf::new_with_hyps(cache, Ghost(inputs));
        let side = ClauseBuf::new_with_hyps(cache, Ghost(inputs));
        let r = Glue {
            queue: ClauseQueue::new(),
            assertions: fs,
            input,
            side,
            sig0: Ghost(ctx_sig(*ctx)),
            inputs: Ghost(inputs),
            sig: Ghost(ctx_sig(*ctx)),
            lits: Ghost(cache.lits()),
            strs: Ghost(interned(*ctx)),
            base: Ghost(Seq::empty()),
            anchor: cache.anchor(),
        };
        proof {
            cache.lemma_inv_lits_wf();
            lemma_db_sound_empty(r.sig0@, r.inputs@, r.lits@);
            assert(r.db() =~= Seq::<Clause>::empty());
        }
        r
    }

    /// The number of input assertions.
    pub fn num_inputs(&self) -> (r: usize)
        ensures
            r == self.num_inputs_spec(),
    {
        self.assertions.len()
    }

    /// Refresh the `lits` snapshot from the cache (ghost only).
    #[inline(always)]
    pub fn sync(&mut self, cache: &CNFCache)
        requires
            old(self).inv(),
            old(self).tracks(cache),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).lits() == cache.lits(),
            final(self).base() == old(self).base(),
            final(self).queue() == old(self).queue(),
            final(self).input_buf() == old(self).input_buf(),
            final(self).side_buf() == old(self).side_buf(),
            final(self).tracks(cache),
    {
        let _ = cache;
        let ghost lits = self.lits@;
        proof {
            lemma_extend_lits(self.sig0@, self.inputs@, self.sig@, lits, cache.lits(), self.db());
            cache.lemma_inv_lits_wf();
            lemma_lits_extend_trans(self.input.lits(), lits, cache.lits());
            lemma_lits_extend_trans(self.side.lits(), lits, cache.lits());
        }
        self.lits = Ghost(cache.lits());
    }

    /// Set the `lits` snapshot to the cache's, after the buffers were written with a newer
    /// snapshot than the old one (ghost only).
    #[inline(always)]
    fn resync(&mut self, cache: &CNFCache)
        requires
            solver_inv(old(self).sig0@, old(self).inputs@, old(self).ghost()),
            old(self).queue.wf(),
            names_interned(old(self).sig@, old(self).strs@),
            old(self).inputs@ == view_all(old(self).sig0@, old(self).assertions@),
            forall|i: int| 0 <= i < old(self).assertions@.len() ==> in_fragment(#[trigger] old(self).assertions@[i]),
            old(self).tracks(cache),
            old(self).input.wf(),
            old(self).input.hyps() == old(self).inputs(),
            old(self).input.sig() == old(self).sig0(),
            old(self).input.tracks(cache),
            old(self).input.proved_from(0),
            old(self).side.wf(),
            old(self).side.hyps() == old(self).inputs(),
            old(self).side.sig() == old(self).sig0(),
            old(self).side.tracks(cache),
            old(self).side.proved_from(0),
            old(self).sig0@ == input_sig(),
            old(self).sig@ == old(self).anchor.sig(),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).lits() == cache.lits(),
            final(self).base() == old(self).base(),
            final(self).queue() == old(self).queue(),
            final(self).input_buf() == old(self).input_buf(),
            final(self).side_buf() == old(self).side_buf(),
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
    // The input CNF (before `solve()`, `main.rs`)
    // ---------------------------------------------------------------------------------

    /// Encode assertion `i`: its NNF, then its Tseitin clauses (valid) and the
    /// top-level unit (entailed by the assertion), into the input buffer.
    ///
    /// `main` computes the same NNF just before (for `insert_predecessor`), so the NNF here is a
    /// cache hit; the encoding is the one `cnf_tseitin` produces.
    pub fn encode_input(&mut self, ctx: &mut Context, cache: &mut CNFCache, i: usize)
        requires
            old(self).inv(),
            old(self).tracks(old(cache)),
            old(self).sig() == old(self).sig0(),
            sig_extends(ctx_sig(*old(ctx)), old(cache).vsig()),
            i < old(self).num_inputs_spec(),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(final(cache)),
            final(self).base() == old(self).base(),
            final(self).queue() == old(self).queue(),
            old(cache).grows_to(final(cache)),
            ctx_frame(*old(ctx), *final(ctx)),
    {
        let ghost sig0 = self.sig0@;
        let ghost sig = self.sig@;
        let ghost F = self.inputs@;
        proof {
            cache.lemma_vsig_extends();
            lemma_lits_extend_trans(self.input.lits(), self.lits@, cache.lits());
            // The view does not change when the signature grows by Skolem constants.
            lemma_view_dt(sig0, sig, self.assertions@[i as int]);
            assert(F[i as int] == view(sig0, self.assertions@[i as int]));
            assert(in_fragment(self.assertions@[i as int]));
            assert(fwf(sig0, self.assertions@[i as int]));
            lemma_sort_of_extends(sig0, sig, Map::empty(), view(sig0, self.assertions@[i as int]));
            assert(fwf(sig, self.assertions@[i as int]));
        }
        let n = nnf(ctx, cache, &self.assertions[i], true);
        proof {
            lemma_view_dt(sig0, sig, n);
        }
        let ghost c0 = *cache;
        let v = tseitin(ctx, cache, &n, &mut self.input);
        proof {
            // The unit holds in every model of the input: the NNF is equivalent to `F[i]`.
            assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig0, n))] wf_interp(sig, I) && models(
                sig,
                I,
                F,
            ) implies holds(sig.dt, I, view(sig0, n)) by {
                reveal(models);
                assert(holds(sig.dt, I, F[i as int]));
                lemma_wf_interp_mono(sig0, sig, I);
                assert(holds(sig0.dt, I, view(sig0, n)) == (holds(sig0.dt, I, view(sig0, self.assertions@[i as int])) == true));
            }
            lemma_unit_entailed(sig, F, cache.lits(), v as int, view(sig0, n));
        }
        let cl = vec![v];
        proof {
            assert(clause_of(cl@) =~= seq![v as int]);
        }
        self.input.push_entailed(cache, cl);
        proof {
            lemma_lits_extend_trans(self.side.lits(), self.lits@, cache.lits());
            assert forall|j: int| #![trigger self.input.proved()[j]] 0 <= j < self.input.proved().len() implies self.input.proved()[j] by {
                if j < old(self).input.proved().len() {
                    assert(old(self).input.proved()[j]);
                }
            }
            lemma_lits_extend_trans(old(self).lits@, c0.lits(), cache.lits());
        }
        self.resync(cache);
    }

    /// The number of buffered input clauses (`side`: side constraints).
    pub fn buffered_len(&self, side: bool) -> (r: usize)
        ensures
            r == (if side { self.side_buf().view().len() } else { self.input_buf().view().len() }),
    {
        if side {
            self.side.len()
        } else {
            self.input.len()
        }
    }

    /// Buffered clause `j` (`side`: side constraint `j`).
    pub fn buffered(&self, side: bool, j: usize) -> (r: &Vec<i32>)
        requires
            j < (if side { self.side_buf().view().len() } else { self.input_buf().view().len() }),
        ensures
            *r == (if side { self.side_buf().view()[j as int] } else { self.input_buf().view()[j as int] }),
    {
        if side {
            self.side.get(j)
        } else {
            self.input.get(j)
        }
    }

    /// The buffered input clauses (`side`: the side constraints), for debug output.
    pub fn buffered_all(&self, side: bool) -> &Vec<Vec<i32>> {
        if side {
            self.side.clauses()
        } else {
            self.input.clauses()
        }
    }

    /// The side constraints of assertion `i` (`check_for_function_bool`): the NNF of the
    /// assertion (a cache hit: `main` computed it before), then the verified traversal
    /// `side::side_constraints` into the side buffer. The `ite`/`abs` axioms, the Tseitin
    /// definitions of Boolean subterms and the datatype axioms are all proved.
    ///
    /// `lazy_dt` is always true (S11). `ss` must be the solver state whose cache this `Glue`
    /// tracks (S3). `--ddsmt` is outside the
    /// verified configuration.
    pub fn side_constraints(&mut self, ss: &mut SolverState, i: usize, ddsmt: bool, lazy_dt: bool)
        requires
            old(self).inv(),
            old(self).tracks(&ss_cache(*old(ss))),
            old(self).sig() == old(self).sig0(),
            crate::verified::side::ss_ok(*old(ss)),
            i < old(self).num_inputs_spec(),
            !ddsmt,
            lazy_dt,
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(&ss_cache(*final(ss))),
            final(self).base() == old(self).base(),
            final(self).queue() == old(self).queue(),
            ss_grows(*old(ss), *final(ss)),
    {
        let ghost sig0 = self.sig0@;
        let ghost s0 = *ss;
        proof {
            self.lemma_wf_sig();
            lemma_view_dt(sig0, self.sig@, self.assertions@[i as int]);
            assert(self.inputs@[i as int] == view(sig0, self.assertions@[i as int]));
            assert(in_fragment(self.assertions@[i as int]));
            assert(fwf(sig0, self.assertions@[i as int]));
            lemma_sort_of_extends(sig0, self.sig@, Map::empty(), view(sig0, self.assertions@[i as int]));
            assert(fwf(self.sig@, self.assertions@[i as int]));
            lemma_lits_extend_trans(self.side.lits(), self.lits@, ss_cache(s0).lits());
            lemma_lits_extend_trans(self.input.lits(), self.lits@, ss_cache(s0).lits());
        }
        let (ctx, cache) = ss_parts(ss);
        let n = nnf(ctx, cache, &self.assertions[i], true);
        let ghost s1 = *ss;
        proof {
            ss_cache(s0).lemma_grows_refl();
            assert(ss_cache(s0).grows_to(&ss_cache(s1)));
            lemma_view_dt(sig0, self.sig@, n);
            assert(closed_term(ss_cache(s1).vsig(), n));
        }
        crate::verified::side::side_constraints(ss, &n, false, ddsmt, lazy_dt, &mut self.side);
        proof {
            let c = ss_cache(*ss);
            ss_cache(s0).lemma_grows_trans(&ss_cache(s1), &c);
            lemma_lits_extend_trans(self.input.lits(), ss_cache(s0).lits(), c.lits());
            lemma_lits_extend_trans(self.lits@, ss_cache(s0).lits(), c.lits());
        }
        self.resync(ss_cache_ref(ss));
    }

    // ---------------------------------------------------------------------------------
    // Clauses given to CaDiCaL directly (before `solve()`)
    // ---------------------------------------------------------------------------------

    /// Give CaDiCaL buffered clause `j` (`side`: side constraint `j`, else input clause `j`).
    /// `s` must be the solver this `Glue` was built for, so that `added(s) == base()`: every
    /// `cadical_spec::add_clause` call goes through here.
    ///
    /// Input clauses and side constraints are all proved.
    #[cfg(feature = "cadical")]
    pub fn add_buffered_cadical(&mut self, s: &mut CaDiCal, cache: &CNFCache, side: bool, j: usize)
        requires
            old(self).inv(),
            old(self).tracks(cache),
            old(self).sig() == old(self).sig0(),
            added(*old(s)) == old(self).base(),
            j < (if side { old(self).side_buf().view().len() } else { old(self).input_buf().view().len() }),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).same_bufs(*old(self)),
            final(self).tracks(cache),
            added(*final(s)) == final(self).base(),
    {
        self.sync(cache);
        let ghost b = if side { self.side } else { self.input };
        let ghost cl = clause_of(b.view()[j as int]@);
        let ghost db = self.db();
        let ghost base = self.base@;
        let ghost queued = self.queue.queued();
        proof {
            // Every buffered clause is proved: the input ones by `encode_input`, the side
            // constraints by `side::side_constraints` (`side_post`).
            assert(b.proved()[j as int]);
            b.lemma_proved(j as int);
            lemma_entailed_extend(self.sig@, self.inputs@, b.lits(), self.lits@, cl);
            lemma_clause_lits_ok(cache, b.view()[j as int]@);
            lemma_add_entailed(self.sig0@, self.inputs@, self.sig@, self.lits@, db, cl);
        }
        if side {
            cadical_spec::add_clause(s, self.side.get(j).as_slice());
        } else {
            cadical_spec::add_clause(s, self.input.get(j).as_slice());
        }
        self.base = Ghost(base.push(cl));
        proof {
            lemma_reorder_base_push(self.sig0@, self.inputs@, self.sig@, self.lits@, base, queued, cl);
            assert(self.db() =~= base.push(cl) + queued);
        }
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
            final(self).lits() == old(self).lits(),
            final(self).db() == old(self).db().push(clause_of(c@)),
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

    /// An arithmetic conflict of a backend outside the verified configuration
    /// (`CustomExternalPropagator::queue_unverified_clause`): the Z3 backends and the
    /// from-scratch `Internal` backend. Its precondition is `false`: it is never reached in the
    /// verified configuration, whose arithmetic backend (`--arithmetic internalincremental`)
    /// reports proved conflicts ([`Glue::push_proved`], `ArithTranslator::check_backend`).
    pub fn push_unverified(&mut self, cache: &CNFCache, c: Vec<i32>)
        requires
            false,
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            final(self).base() == old(self).base(),
    {
        self.push_valid(cache, c);
    }

    /// Queue clause `j` of a buffer of external clauses without hypotheses (a quantifier
    /// instance, `instance.rs`). The clause is proved, hence valid: the buffer holds the
    /// instance's clauses (`instance_clauses`) and its side constraints (`instance_side`), all
    /// proved (S12). The buffer was written with an older snapshot of `cache` (S3).
    pub fn push_buffered(&mut self, cache: &CNFCache, b: &ClauseBuf, j: usize)
        requires
            old(self).inv(),
            old(self).tracks(cache),
            b.wf(),
            b.hyps() == Seq::<STerm>::empty(),
            b.sig() == old(self).sig(),
            lits_extend(b.lits(), cache.lits()),
            j < b.view().len(),
            b.proved()[j as int],
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            final(self).base() == old(self).base(),
    {
        self.sync(cache);
        let c = b.get(j).clone();
        let ghost cl = clause_of(c@);
        proof {
            b.lemma_proved(j as int);
            lemma_entailed_extend(self.sig@, Seq::empty(), b.lits(), cache.lits(), cl);
            lemma_entailed_empty_valid(self.sig@, cache.lits(), cl);
            lemma_add_valid(self.sig0@, self.inputs@, self.sig@, self.lits@, self.db(), cl);
        }
        self.push_sound(cache, c);
    }

    /// Queue clause `j` of a buffer of proved clauses without hypotheses (an e-graph conflict,
    /// `euf::conflict_clause`). It needs no admit. The buffer was written with an older
    /// snapshot of `cache` (S3).
    pub fn push_proved(&mut self, cache: &CNFCache, b: &ClauseBuf, j: usize)
        requires
            old(self).inv(),
            old(self).tracks(cache),
            b.wf(),
            b.hyps() == Seq::<STerm>::empty(),
            b.sig() == old(self).sig(),
            lits_extend(b.lits(), cache.lits()),
            j < b.view().len(),
            b.proved()[j as int],
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            final(self).base() == old(self).base(),
    {
        let c = b.get(j).clone();
        let ghost cl = clause_of(c@);
        proof {
            b.lemma_proved(j as int);
            lemma_entailed_extend(self.sig@, Seq::empty(), b.lits(), cache.lits(), cl);
            lemma_entailed_empty_valid(self.sig@, cache.lits(), cl);
        }
        self.push_valid(cache, c);
    }

    /// The signature is well-formed.
    pub proof fn lemma_wf_sig(&self)
        requires
            self.inv(),
        ensures
            wf_sig(self.sig()),
    {
    }

    /// Queue a clause whose soundness the database already covers (it belongs to a batch that
    /// `lemma_add_skolem` has already been applied to).
    #[allow(unused_variables)]
    fn push_covered(&mut self, cache: &CNFCache, c: Vec<i32>, cs: Ghost<Seq<Clause>>)
        requires
            old(self).inv(),
            old(self).tracks(cache),
            old(self).lits() == cache.lits(),
            clause_mapped(cache.lits(), clause_of(c@)),
            cs@.contains(clause_of(c@)),
            db_sound(
                old(self).sig0(),
                old(self).inputs(),
                old(self).sig(),
                cache.lits(),
                old(self).db() + cs@,
            ),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).tracks(cache),
            final(self).base() == old(self).base(),
            final(self).lits() == old(self).lits(),
            db_sound(
                final(self).sig0(),
                final(self).inputs(),
                final(self).sig(),
                cache.lits(),
                final(self).db() + cs@,
            ),
    {
        let ghost db = self.db();
        let ghost cl = clause_of(c@);
        proof {
            lemma_sub_covered(self.sig0@, self.inputs@, self.sig@, self.lits@, db, cs@, cl);
        }
        self.push_sound(cache, c);
        proof {
            assert(self.db() =~= db.push(cl));
            lemma_covered_push(self.sig0@, self.inputs@, self.sig@, self.lits@, db, cs@, cl);
        }
    }

    /// The Skolemization choke point. A Skolemization extends the signature by fresh constants
    /// and adds, in one batch, the guarded clause that makes them witnesses of the quantifier
    /// together with the definitional clauses of the skolemized body. `lemma_add_skolem` takes
    /// the whole batch at once, because the witnesses are chosen when the batch goes in; the
    /// clauses are then queued one at a time, which only ever shrinks the database
    /// (`lemma_db_sound_sub`).
    ///
    /// `batch` must have been built from the solver state this `Glue` tracks, with the cache
    /// already carrying the extended signature (`skolem::skolem_clauses`).
    pub fn push_skolem_batch(&mut self, cache: &CNFCache, batch: &SkolemBatch)
        requires
            old(self).inv(),
            cache.inv(),
            cache.sig() == batch.sig2(),
            cache.vsig() == batch.sig2(),
            lits_extend(old(self).lits(), cache.lits()),
            lits_extend(batch.lits(), cache.lits()),
            batch.wf(),
            old(self).sig() == batch.sig_before(),
        ensures
            final(self).inv(),
            final(self).tracks(cache),
            final(self).sig() == batch.sig2(),
            final(self).sig0() == old(self).sig0(),
            final(self).inputs() == old(self).inputs(),
            final(self).num_inputs_spec() == old(self).num_inputs_spec(),
            final(self).base() == old(self).base(),
    {
        let ghost sig_b = self.sig@;
        let ghost sig2 = batch.sig2();
        let ghost lits2 = cache.lits();
        let ghost db = self.db();
        let ghost cs = batch.clauses_spec();
        proof {
            cache.lemma_inv_lits_wf();
            batch.lemma_step_facts();
            batch.lemma_clauses_index();
            assert forall|k: int| #![trigger cs[k]]
                0 <= k < cs.len() implies skolem_cond_clause(
                sig2,
                batch.vq(),
                batch.ks(),
                lits2,
                cs[k],
            ) by {
                if k == 0 {
                    batch.lemma_top(lits2);
                } else {
                    batch.lemma_rest_proved(k - 1);
                    batch.lemma_rest(lits2, k - 1);
                }
            }
            lemma_skolem_batch_ok(sig2, batch.vq(), batch.ks(), lits2, cs);
            lemma_add_skolem(
                self.sig0@,
                self.inputs@,
                sig_b,
                self.lits@,
                db,
                batch.vq(),
                batch.ks(),
                sig2,
                lits2,
                cs,
            );
        }
        self.sig = Ghost(sig2);
        self.lits = Ghost(lits2);
        self.strs = Ghost(batch.strs2());
        self.anchor = batch.anchor_after();
        proof {
            // The buffered input clauses are unchanged; they are read only before `solve()`.
            lemma_lits_extend_trans(self.input.lits(), old(self).lits@, lits2);
            lemma_lits_extend_trans(self.side.lits(), old(self).lits@, lits2);
            assert(db_includes(db + cs, db)) by {
                assert forall|k: int| #![trigger db[k]] 0 <= k < db.len() implies (db + cs).contains(
                    db[k],
                ) by {
                    assert((db + cs)[k] == db[k]);
                }
            }
            lemma_db_sound_sub(self.sig0@, self.inputs@, sig2, lits2, db + cs, db);
            assert(cs[0] == clause_of(batch.top_clause()));
            assert(cs.contains(clause_of(batch.top_clause())));
        }
        self.push_covered(cache, batch.top(), Ghost(cs));
        let n = batch.rest_len();
        let mut j: usize = 0;
        while j < n
            invariant
                j <= n,
                n == batch.rest_clauses().len(),
                cs == batch.clauses_spec(),
                batch.wf(),
                lits_extend(batch.lits(), lits2),
                cache.lits() == lits2,
                cache.sig() == sig2,
                cache.vsig() == sig2,
                forall|k: int| #![trigger cs[k]]
                    0 <= k < cs.len() ==> skolem_cond_clause(sig2, batch.vq(), batch.ks(), lits2, cs[k]),
                cs.len() == 1 + n,
                forall|k: int| #![trigger batch.rest_clauses()[k]]
                    0 <= k < n ==> cs[1 + k] == clause_of(batch.rest_clauses()[k]),
                self.inv(),
                self.tracks(cache),
                self.lits() == lits2,
                self.sig() == sig2,
                self.sig0() == old(self).sig0(),
                self.inputs() == old(self).inputs(),
                self.num_inputs_spec() == old(self).num_inputs_spec(),
                self.base() == old(self).base(),
                db_sound(self.sig0(), self.inputs(), sig2, lits2, self.db() + cs),
            decreases n - j,
        {
            let c = batch.rest_clause(j);
            proof {
                assert(cs[1 + j as int] == clause_of(c@));
                assert(cs.contains(clause_of(c@)));
            }
            self.push_covered(cache, c, Ghost(cs));
            j = j + 1;
        }
    }

    // ---------------------------------------------------------------------------------
    // The Sunstone backend
    // ---------------------------------------------------------------------------------

    /// The input assertions, for comparing two glues' inputs (`term_uid`, T-Y4).
    pub fn assertions(&self) -> (r: &Vec<Term>)
        requires
            self.inv(),
        ensures
            self.inputs() == view_all(input_sig(), r@),
    {
        &self.assertions
    }

    /// `add_buffered_cadical` for Sunstone: give buffered clause `j` to the solver `s`, before `solve()`.
    pub fn add_buffered_sunstone<P: sunstone::ExternalPropagator>(
        &mut self,
        s: &mut sunstone::Solver<P>,
        cache: &CNFCache,
        side: bool,
        j: usize,
    )
        requires
            old(self).inv(),
            old(self).tracks(cache),
            old(self).sig() == old(self).sig0(),
            old(s).solver_invariant(),
            old(s).clauses() == old(self).base(),
            j < (if side { old(self).side_buf().view().len() } else { old(self).input_buf().view().len() }),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).same_bufs(*old(self)),
            final(self).tracks(cache),
            final(self).queue() == old(self).queue(),
            final(s).solver_invariant(),
            final(s).clauses() == final(self).base(),
            final(s).assumptions() == old(s).assumptions(),
            final(s).is_external_propagator_connected() == old(s).is_external_propagator_connected(),
            ipasir_spec::protocol::transition(
                old(s).control(),
                ipasir_spec::protocol::Event::AddClause,
                final(s).control(),
            ),
    {
        self.sync(cache);
        let ghost b = if side { self.side } else { self.input };
        let ghost cl = clause_of(b.view()[j as int]@);
        let ghost db = self.db();
        let ghost base = self.base@;
        let ghost queued = self.queue.queued();
        proof {
            assert(b.proved()[j as int]);
            b.lemma_proved(j as int);
            lemma_entailed_extend(self.sig@, self.inputs@, b.lits(), self.lits@, cl);
            lemma_clause_lits_ok(cache, b.view()[j as int]@);
            lemma_add_entailed(self.sig0@, self.inputs@, self.sig@, self.lits@, db, cl);
            assert(cl =~= ipasir_spec::satisfiability::view_clause(b.view()[j as int]@));
        }
        if side {
            s.add_clause(self.side.get(j).as_slice());
        } else {
            s.add_clause(self.input.get(j).as_slice());
        }
        self.base = Ghost(base.push(cl));
        proof {
            lemma_reorder_base_push(self.sig0@, self.inputs@, self.sig@, self.lits@, base, queued, cl);
            assert(self.db() =~= base.push(cl) + queued);
        }
    }

    /// The `unsat` exit for Sunstone: if the base plus the delivered clauses are
    /// propositionally unsatisfiable, the input is unsatisfiable.
    pub proof fn lemma_unsat_delivered(&self)
        requires
            self.inv(),
            prop_unsat(self.base() + self.queue().delivered()),
        ensures
            unsat_sound(self.sig0(), self.inputs(), SolveResult::Unsat),
    {
        self.queue.lemma_unsat_transfer(self.base@);
        theorem_top_level_unsat(self.sig0@, self.inputs@, self.ghost());
    }

    // ---------------------------------------------------------------------------------
    // Pushes against a checked literal map (the Sunstone shell)
    // ---------------------------------------------------------------------------------

    /// Queue a clause that is valid under `lits2`: an extension of the glue's literal map that
    /// the caller checked at the clause's variables. The glue's map becomes `lits2`. This is the
    /// endpoint of the verified Sunstone shell, which cannot rely on `tracks(cache)` because
    /// unverified code holds the cache between its steps.
    pub fn push_valid_lits(&mut self, lits2: Ghost<LitMap>, c: Vec<i32>)
        requires
            old(self).inv(),
            lits_extend(old(self).lits(), lits2@),
            lits_wf(old(self).sig(), lits2@),
            valid_clause(old(self).sig(), lits2@, clause_of(c@)),
            lits_ok(c@),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).base() == old(self).base(),
            final(self).lits() == lits2@,
            final(self).queue().queued() == old(self).queue().queued().push(clause_of(c@)),
            final(self).queue().delivered() == old(self).queue().delivered(),
            final(self).queue().emitted() == old(self).queue().emitted(),
    {
        let ghost lits = self.lits@;
        proof {
            lemma_extend_lits(self.sig0@, self.inputs@, self.sig@, lits, lits2@, self.db());
            lemma_lits_extend_trans(self.input.lits(), lits, lits2@);
            lemma_lits_extend_trans(self.side.lits(), lits, lits2@);
        }
        self.lits = lits2;
        let ghost db = self.db();
        proof {
            lemma_add_valid(self.sig0@, self.inputs@, self.sig@, self.lits@, db, clause_of(c@));
        }
        self.queue.push(c);
        proof {
            assert(self.db() =~= db.push(clause_of(c@)));
        }
    }

    /// Queue clause `j` of a buffer of proved clauses without hypotheses, checked against
    /// `lits2` at the clause's variables (see [`Glue::push_valid_lits`]).
    pub fn push_buf_lits(&mut self, lits2: Ghost<LitMap>, b: &ClauseBuf, j: usize)
        requires
            old(self).inv(),
            b.wf(),
            b.hyps() == Seq::<STerm>::empty(),
            b.sig() == old(self).sig(),
            j < b.view().len(),
            b.proved()[j as int],
            agree_on(b.lits(), lits2@, clause_of(b.view()[j as int]@)),
            lits_extend(old(self).lits(), lits2@),
            lits_wf(old(self).sig(), lits2@),
            lits_ok(b.view()[j as int]@),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).base() == old(self).base(),
            final(self).lits() == lits2@,
            final(self).queue().queued() == old(self).queue().queued().push(
                clause_of(b.view()[j as int]@),
            ),
            final(self).queue().delivered() == old(self).queue().delivered(),
            final(self).queue().emitted() == old(self).queue().emitted(),
    {
        let c = b.get(j).clone();
        let ghost cl = clause_of(c@);
        proof {
            b.lemma_proved(j as int);
            lemma_entailed_empty_valid(self.sig@, b.lits(), cl);
            lemma_valid_agree(self.sig@, b.lits(), lits2@, cl);
        }
        self.push_valid_lits(lits2, c);
    }

    /// Queue a clause whose soundness the database already covers, under the glue's own map
    /// (the checked-map counterpart of `push_covered`).
    #[allow(unused_variables)]
    fn push_covered_lits(&mut self, c: Vec<i32>, cs: Ghost<Seq<Clause>>)
        requires
            old(self).inv(),
            lits_ok(c@),
            clause_mapped(old(self).lits(), clause_of(c@)),
            cs@.contains(clause_of(c@)),
            db_sound(
                old(self).sig0(),
                old(self).inputs(),
                old(self).sig(),
                old(self).lits(),
                old(self).db() + cs@,
            ),
        ensures
            final(self).inv(),
            final(self).same_top(*old(self)),
            final(self).base() == old(self).base(),
            final(self).lits() == old(self).lits(),
            final(self).queue().queued() == old(self).queue().queued().push(clause_of(c@)),
            final(self).queue().delivered() == old(self).queue().delivered(),
            final(self).queue().emitted() == old(self).queue().emitted(),
            db_sound(
                final(self).sig0(),
                final(self).inputs(),
                final(self).sig(),
                final(self).lits(),
                final(self).db() + cs@,
            ),
    {
        let ghost db = self.db();
        let ghost cl = clause_of(c@);
        proof {
            lemma_sub_covered(self.sig0@, self.inputs@, self.sig@, self.lits@, db, cs@, cl);
        }
        self.queue.push(c);
        proof {
            assert(self.db() =~= db.push(cl));
            lemma_covered_push(self.sig0@, self.inputs@, self.sig@, self.lits@, db, cs@, cl);
        }
    }

    /// The Skolemization choke point against a checked literal map: `lits2` extends the glue's
    /// map and agrees with the batch's at the variables of each of its clauses. Otherwise as
    /// [`Glue::push_skolem_batch`].
    pub fn push_skolem_batch_lits(&mut self, lits2: Ghost<LitMap>, batch: &SkolemBatch)
        requires
            old(self).inv(),
            batch.wf(),
            old(self).sig() == batch.sig_before(),
            lits_extend(old(self).lits(), lits2@),
            lits_wf(batch.sig2(), lits2@),
            agree_on(batch.lits(), lits2@, clause_of(batch.top_clause())),
            lits_ok(batch.top_clause()),
            forall|k: int| #![trigger batch.rest_clauses()[k]]
                0 <= k < batch.rest_clauses().len() ==> agree_on(
                    batch.rest_lits(),
                    lits2@,
                    clause_of(batch.rest_clauses()[k]),
                ) && lits_ok(batch.rest_clauses()[k]),
        ensures
            final(self).inv(),
            final(self).sig() == batch.sig2(),
            final(self).sig0() == old(self).sig0(),
            final(self).inputs() == old(self).inputs(),
            final(self).num_inputs_spec() == old(self).num_inputs_spec(),
            final(self).base() == old(self).base(),
            final(self).lits() == lits2@,
            final(self).queue().queued() == old(self).queue().queued() + batch.clauses_spec(),
            final(self).queue().delivered() == old(self).queue().delivered(),
            final(self).queue().emitted() == old(self).queue().emitted(),
    {
        let ghost sig_b = self.sig@;
        let ghost sig2 = batch.sig2();
        let ghost l2 = lits2@;
        let ghost db = self.db();
        let ghost q0 = self.queue().queued();
        let ghost cs = batch.clauses_spec();
        proof {
            batch.lemma_step_facts();
            batch.lemma_clauses_index();
            assert forall|k: int| #![trigger cs[k]]
                0 <= k < cs.len() implies skolem_cond_clause(sig2, batch.vq(), batch.ks(), l2, cs[k]) by {
                if k == 0 {
                    batch.lemma_top_cond();
                    lemma_skolem_cond_agree(sig2, batch.vq(), batch.ks(), batch.lits(), l2, cs[0]);
                } else {
                    let cl = clause_of(batch.rest_clauses()[k - 1]);
                    batch.lemma_rest_proved(k - 1);
                    batch.lemma_rest_valid(k - 1);
                    lemma_valid_agree(sig2, batch.rest_lits(), l2, cl);
                    lemma_valid_skolem_cond(sig2, batch.vq(), batch.ks(), l2, cl);
                }
            }
            lemma_skolem_batch_ok(sig2, batch.vq(), batch.ks(), l2, cs);
            lemma_add_skolem(
                self.sig0@,
                self.inputs@,
                sig_b,
                self.lits@,
                db,
                batch.vq(),
                batch.ks(),
                sig2,
                l2,
                cs,
            );
        }
        self.sig = Ghost(sig2);
        self.lits = lits2;
        self.strs = Ghost(batch.strs2());
        self.anchor = batch.anchor_after();
        proof {
            lemma_lits_extend_trans(self.input.lits(), old(self).lits@, l2);
            lemma_lits_extend_trans(self.side.lits(), old(self).lits@, l2);
            assert(db_includes(db + cs, db)) by {
                assert forall|k: int| #![trigger db[k]] 0 <= k < db.len() implies (db + cs).contains(
                    db[k],
                ) by {
                    assert((db + cs)[k] == db[k]);
                }
            }
            lemma_db_sound_sub(self.sig0@, self.inputs@, sig2, l2, db + cs, db);
            assert(cs[0] == clause_of(batch.top_clause()));
            assert(cs.contains(clause_of(batch.top_clause())));
            assert(clause_mapped(l2, cs[0]));
        }
        self.push_covered_lits(batch.top(), Ghost(cs));
        let n = batch.rest_len();
        let mut j: usize = 0;
        while j < n
            invariant
                j <= n,
                n == batch.rest_clauses().len(),
                cs == batch.clauses_spec(),
                batch.wf(),
                cs.len() == 1 + n,
                forall|k: int| #![trigger batch.rest_clauses()[k]]
                    0 <= k < n ==> cs[1 + k] == clause_of(batch.rest_clauses()[k]),
                forall|k: int| #![trigger cs[k]]
                    0 <= k < cs.len() ==> clause_mapped(l2, cs[k]),
                forall|k: int| #![trigger batch.rest_clauses()[k]]
                    0 <= k < n ==> lits_ok(batch.rest_clauses()[k]),
                self.inv(),
                self.lits() == l2,
                self.sig() == sig2,
                self.sig0() == old(self).sig0(),
                self.inputs() == old(self).inputs(),
                self.num_inputs_spec() == old(self).num_inputs_spec(),
                self.base() == old(self).base(),
                self.queue().queued() == q0 + cs.subrange(0, 1 + j as int),
                self.queue().delivered() == old(self).queue().delivered(),
                self.queue().emitted() == old(self).queue().emitted(),
                db_sound(self.sig0(), self.inputs(), sig2, l2, self.db() + cs),
            decreases n - j,
        {
            let c = batch.rest_clause(j);
            proof {
                assert(cs[1 + j as int] == clause_of(c@));
                assert(cs.contains(clause_of(c@)));
            }
            self.push_covered_lits(c, Ghost(cs));
            proof {
                assert(cs.subrange(0, 1 + j as int + 1) =~= cs.subrange(0, 1 + j as int).push(
                    cs[1 + j as int],
                ));
                assert(q0 + cs.subrange(0, 1 + j as int + 1) =~= (q0 + cs.subrange(0, 1 + j as int)).push(
                    cs[1 + j as int],
                ));
            }
            j = j + 1;
        }
        proof {
            assert(cs.subrange(0, 1 + n as int) =~= cs);
        }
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
            final(self).queue().queued() == old(self).queue().queued(),
            r == 0 ==> final(self).queue().delivered() == old(self).queue().delivered().push(
                old(self).queue().emitted(),
            ) && final(self).queue().emitted() == Seq::<int>::empty(),
            r != 0 ==> lit_ok(r as int) && final(self).queue().delivered() == old(
                self,
            ).queue().delivered() && final(self).queue().emitted() == old(self).queue().emitted().push(
                r as int,
            ),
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
    /// unsatisfiable: this postcondition is the top-level `unsat` theorem.
    ///
    /// `s` must be the solver this `Glue` was built for and is connected to, so that
    /// `added(s) == base()` (`solve()` keeps `added`, T-C1) and `self`'s queue is the one
    /// CaDiCaL pulled from (`cadical_spec::unsat_certificate`).
    #[cfg(feature = "cadical")]
    pub fn unsat_cadical(&self, s: &CaDiCal) -> (r: bool)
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

/// `l2` gives every variable of `c` the term `l1` gives it.
pub open spec fn agree_on(l1: LitMap, l2: LitMap, c: Clause) -> bool {
    forall|i: int| #![trigger c[i]]
        0 <= i < c.len() ==> l1.contains_key(var_of(c[i])) && l2.contains_key(var_of(c[i]))
            && l2[var_of(c[i])] == l1[var_of(c[i])]
}

/// A clause is satisfied by the assignments two literal maps induce alike, if they agree at its
/// variables.
pub proof fn lemma_induced_agree(dt: sundance_spec::syntax::DtSig, interp: Interp, l1: LitMap, l2: LitMap, c: Clause)
    requires
        agree_on(l1, l2, c),
    ensures
        clause_sat(induced(dt, interp, l1), c) == clause_sat(induced(dt, interp, l2), c),
{
    let a1 = induced(dt, interp, l1);
    let a2 = induced(dt, interp, l2);
    assert forall|i: int| #![trigger c[i]] 0 <= i < c.len() implies lit_true(a1, c[i]) == lit_true(
        a2,
        c[i],
    ) by {
        assert(l2[var_of(c[i])] == l1[var_of(c[i])]);
    }
    if clause_sat(a1, c) {
        let i = choose|i: int| #![trigger c[i]] 0 <= i < c.len() && lit_true(a1, c[i]);
        assert(lit_true(a2, c[i]));
    }
    if clause_sat(a2, c) {
        let i = choose|i: int| #![trigger c[i]] 0 <= i < c.len() && lit_true(a2, c[i]);
        assert(lit_true(a1, c[i]));
    }
}

/// Validity of a clause reads the literal map only at the clause's variables.
pub proof fn lemma_valid_agree(sig: Sig, l1: LitMap, l2: LitMap, c: Clause)
    requires
        valid_clause(sig, l1, c),
        agree_on(l1, l2, c),
    ensures
        valid_clause(sig, l2, c),
{
    assert forall|I: Interp| #![trigger induced(sig.dt, I, l2)] wf_interp(sig, I) implies clause_sat(
        induced(sig.dt, I, l2),
        c,
    ) by {
        assert(clause_sat(induced(sig.dt, I, l1), c));
        lemma_induced_agree(sig.dt, I, l1, l2, c);
    }
}

/// Likewise for a clause that holds under any choice of Skolem witnesses.
pub proof fn lemma_skolem_cond_agree(sig: Sig, q: STerm, ks: Seq<sundance_spec::syntax::Sym>, l1: LitMap, l2: LitMap, c: Clause)
    requires
        skolem_cond_clause(sig, q, ks, l1, c),
        agree_on(l1, l2, c),
    ensures
        skolem_cond_clause(sig, q, ks, l2, c),
{
    assert forall|I: Interp| #![trigger induced(sig.dt, I, l2)] wf_interp(sig, I) && skolem_chosen(
        sig.dt,
        I,
        q,
        ks,
    ) implies clause_sat(induced(sig.dt, I, l2), c) by {
        assert(clause_sat(induced(sig.dt, I, l1), c));
        lemma_induced_agree(sig.dt, I, l1, l2, c);
    }
}

/// A batch whose every clause holds under any choice of Skolem witnesses is what the
/// Skolemization step lemma needs.
proof fn lemma_skolem_batch_ok(
    sig2: Sig,
    vq: STerm,
    ks: Seq<sundance_spec::syntax::Sym>,
    lits2: LitMap,
    cs: Seq<Clause>,
)
    requires
        forall|k: int| #![trigger cs[k]]
            0 <= k < cs.len() ==> skolem_cond_clause(sig2, vq, ks, lits2, cs[k]),
    ensures
        db_mapped(lits2, cs),
        forall|I: Interp| #![trigger induced(sig2.dt, I, lits2)]
            wf_interp(sig2, I) && skolem_chosen(sig2.dt, I, vq, ks) ==> cnf_sat(
                induced(sig2.dt, I, lits2),
                cs,
            ),
{
    assert forall|I: Interp| #![trigger induced(sig2.dt, I, lits2)]
        wf_interp(sig2, I) && skolem_chosen(sig2.dt, I, vq, ks) implies cnf_sat(
        induced(sig2.dt, I, lits2),
        cs,
    ) by {
        assert forall|k: int| #![trigger cs[k]] 0 <= k < cs.len() implies clause_sat(
            induced(sig2.dt, I, lits2),
            cs[k],
        ) by {
        }
    }
}

/// Soundness of the database together with a pending batch, restricted to the database plus one
/// clause of that batch.
proof fn lemma_sub_covered(
    sig0: Sig,
    F: Seq<STerm>,
    sig: Sig,
    lits: LitMap,
    db: Seq<Clause>,
    cs: Seq<Clause>,
    cl: Clause,
)
    requires
        db_sound(sig0, F, sig, lits, db + cs),
        cs.contains(cl),
    ensures
        db_sound(sig0, F, sig, lits, db.push(cl)),
{
    let d1 = db + cs;
    let d2 = db.push(cl);
    assert forall|j: int| #![trigger d2[j]] 0 <= j < d2.len() implies d1.contains(d2[j]) by {
        if j < db.len() {
            assert(d2[j] == db[j] && d1[j] == db[j]);
        } else {
            let k = choose|k: int| 0 <= k < cs.len() && cs[k] == cl;
            assert(d1[db.len() + k] == cs[k]);
            assert(d2[j] == cl);
        }
    }
    lemma_db_sound_sub(sig0, F, sig, lits, d1, d2);
}

/// ... and the same once that clause has moved into the database.
proof fn lemma_covered_push(
    sig0: Sig,
    F: Seq<STerm>,
    sig: Sig,
    lits: LitMap,
    db: Seq<Clause>,
    cs: Seq<Clause>,
    cl: Clause,
)
    requires
        db_sound(sig0, F, sig, lits, db + cs),
        cs.contains(cl),
    ensures
        db_sound(sig0, F, sig, lits, db.push(cl) + cs),
{
    let d1 = db + cs;
    let d2 = db.push(cl) + cs;
    assert forall|j: int| #![trigger d2[j]] 0 <= j < d2.len() implies d1.contains(d2[j]) by {
        let na = db.len() as int;
        if j < na {
            assert(d2[j] == db[j] && d1[j] == db[j]);
        } else if j == na {
            let k = choose|k: int| 0 <= k < cs.len() && cs[k] == cl;
            assert(d1[na + k] == cs[k]);
            assert(d2[j] == cl);
        } else {
            assert(d2[j] == cs[j - na - 1] && d1[j - 1] == cs[j - na - 1]);
        }
    }
    lemma_db_sound_sub(sig0, F, sig, lits, d1, d2);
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

/// A clause entailed by no hypotheses is valid.
proof fn lemma_entailed_empty_valid(sig: Sig, lits: LitMap, c: Clause)
    requires
        entailed_clause(sig, Seq::empty(), lits, c),
    ensures
        valid_clause(sig, lits, c),
{
    reveal(models);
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
