// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Verified Skolemization (formerly `quantifiers/skolem.rs` and the skolemization half of
//! `quantifiers/quantifier.rs`).
//!
//! Sundance skolemizes a quantifier `q` whose literal is assigned so that `q` has existential
//! force: an `exists` assigned true, or a `forall` assigned false. It declares one fresh constant
//! per bound variable and asserts the body with the constants substituted, guarded by the
//! quantifier's literal.
//!
//! * [`Skolemization::new`] draws the fresh names (`Context::fresh_var`), builds the constants,
//!   and substitutes them into the body (`Term::subst`), at matching time. It records as ghost
//!   state what the clause needs: the names are fresh for everything interned so far, and the
//!   substitution maps each binder to its constant. It reads the quantifier's kind off the term,
//!   so the search heuristic that picks skolemization over instantiation has no say in how the
//!   guarded clause is signed.
//! * [`skolem_clauses`] materializes it. It first grows the signature by the constants
//!   (`CNFCache::extend_sig`) -- the skolemized body is well-sorted only under the extension --
//!   then computes the body's NNF, its side constraints, and its Tseitin definitions, and
//!   assembles the batch: the guarded clause `(not q) or v` for an `exists` (`q or v` for a
//!   `forall`), proved by `sundance_spec::skolem::lemma_skolem_clause`, followed by the
//!   definitional clauses, each guarded by the body's own literal.
//! * `Glue::push_skolem_batch` queues the batch and applies the Skolemization step lemma
//!   (`lemma_add_skolem`), which chooses the constants as witnesses at that moment. That is why
//!   the whole batch goes in at once.
//!
//! The computation, the order in which terms and variables are allocated, and the clauses are the
//! ones the unverified code produced. The `let_elim` of the skolemized body is dropped: the body
//! has no `let` (the input is let-eliminated and substitution introduces none), and on a let-free
//! term yaspar's `let_elim` returns the term itself without allocating.

use crate::solver_state::SolverState;
use crate::verified::clause_buf::ClauseBuf;
#[cfg(verus_only)]
use crate::verified::clause_queue::clause_of;
use crate::verified::cnf_cache::CNFCache;
#[cfg(verus_only)]
use crate::verified::cnf_cache::described;
use crate::verified::glue::Glue;
#[cfg(verus_only)]
use crate::verified::instance::{is_quant, lemma_view_quant, qbody, qvars};
#[cfg(verus_only)]
use crate::verified::nnf::lemma_view_not;
use crate::verified::nnf::nnf;
use crate::verified::solver_state_spec::*;
use crate::verified::tseitin::tseitin;
#[cfg(verus_only)]
use crate::verified::sig_anchor::*;
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::yaspar_spec::*;
use sundance_spec::clauses::LitMap;
#[cfg(verus_only)]
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::denote::*;
#[cfg(verus_only)]
use sundance_spec::instance::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
#[cfg(verus_only)]
use sundance_spec::skolem::*;
#[cfg(verus_only)]
use sundance_spec::subst::*;
#[cfg(verus_only)]
use sundance_spec::syntax::sig_extends;
use sundance_spec::syntax::{Sig, Sym, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::tseitin::{lemma_entailed_extend, lemma_lits_extend_trans};
#[cfg(verus_only)]
use sundance_spec::typing::*;
use crate::verified::sig_anchor::SigAnchor;
use std::rc::Rc;
use vstd::prelude::*;
use yaspar_ir::ast::Sort as YSort;
#[cfg(verus_only)]
use yaspar_ir::ast::alg;
use yaspar_ir::ast::{Context, Str, Term};

verus! {

broadcast use axiom_depth;

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn no_literal_for(what: &str) -> (r: i32)
    ensures
        false,
{
    panic!("no literal for the {} of a skolemization", what)
}

// ---------------------------------------------------------------------------
// Fresh Skolem symbols
// ---------------------------------------------------------------------------

/// The names of the symbols `ks`.
pub open spec fn sym_chars(ks: Seq<Sym>) -> Set<Seq<char>> {
    ks.map_values(|k: Sym| k->Id_0).to_set()
}

/// The Skolem symbols are unindexed identifiers whose names were not interned when they were
/// drawn, and they are pairwise distinct.
pub open spec fn skolem_names_fresh(ks: Seq<Sym>, strs: Set<Seq<char>>) -> bool {
    forall|i: int| #![trigger ks[i]]
        0 <= i < ks.len() ==> ks[i] == Sym::Id(ks[i]->Id_0, Seq::empty()) && !strs.contains(
            ks[i]->Id_0,
        )
}

/// The name of `ks[i]` is one of the names of `ks`.
pub proof fn lemma_sym_chars_index(ks: Seq<Sym>, i: int)
    requires
        0 <= i < ks.len(),
    ensures
        sym_chars(ks).contains(ks[i]->Id_0),
{
    assert(ks.map_values(|k: Sym| k->Id_0)[i] == ks[i]->Id_0);
}

/// Every name of `ks` is the name of some `ks[j]`.
pub proof fn lemma_sym_chars_mem(ks: Seq<Sym>, c: Seq<char>)
    requires
        sym_chars(ks).contains(c),
    ensures
        exists|j: int| 0 <= j < ks.len() && #[trigger] ks[j]->Id_0 == c,
{
    let m = ks.map_values(|k: Sym| k->Id_0);
    assert(m.contains(c));
    let j = choose|j: int| 0 <= j < m.len() && m[j] == c;
    assert(ks[j]->Id_0 == c);
}

/// Names that were not interned are fresh for any signature all of whose symbols are interned
/// ones, which is the freshness `lemma_skolem_sig` needs.
pub proof fn lemma_skolem_fresh(sig: Sig, ks: Seq<Sym>, strs: Set<Seq<char>>)
    requires
        names_interned(sig, strs),
        skolem_names_fresh(ks, strs),
        ks.no_duplicates(),
    ensures
        sig_syms_in(sig, sig.funs.dom() + sig.dt.funs.dom()),
        fresh_for(sig.funs.dom() + sig.dt.funs.dom(), ks),
{
    assert forall|i: int| #![trigger ks[i]]
        0 <= i < ks.len() implies !(sig.funs.dom() + sig.dt.funs.dom()).contains(ks[i]) by {
        lemma_fresh_name(sig, strs, ks[i]->Id_0);
    }
}

// ---------------------------------------------------------------------------
// Skolemizations
// ---------------------------------------------------------------------------

/// The obligation at the unverified caller of [`Skolemization::new`]
/// (`instantiate_quantifiers`): `q` is a closed, well-sorted quantifier in the fragment whose
/// body is capture-free and whose binders are pairwise distinct (the last two from the uniqueness
/// of yaspar's `LocalId`s).
///
/// It says nothing about which *kind* of quantifier `q` is. The caller's mode choice -- whether
/// to skolemize `q` or to instantiate it -- is therefore not part of the obligation:
/// [`Skolemization::new`] reads the kind off the term itself, so the guarded clause is signed
/// from the term and not from the caller's claim about it.
pub open spec fn skolem_pre(vsig: Sig, q: Term) -> bool {
    &&& is_quant(q)
    &&& fwf(vsig, q)
    &&& closed(view(vsig, q))
    &&& no_capture(view(vsig, qbody(q)))
    &&& binders_distinct(qvars(vsig, q))
}

/// No two binders of a quantifier are the same variable.
pub open spec fn binders_distinct(vars: Seq<(Sym, sundance_spec::syntax::Sort)>) -> bool {
    forall|i: int, j: int| #![trigger vars[i], vars[j]]
        0 <= i < vars.len() && 0 <= j < vars.len() && vars[i].0 == vars[j].0 ==> i == j
}

/// A pending Skolemization: the quantifier, the skolemized body, and the fresh constants.
// The ghost fields are erased by `cargo build`.
#[allow(dead_code)]
pub struct Skolemization {
    /// The quantifier being skolemized.
    quant: Term,
    /// The skolemized body: `body[k/x]`, negated for a `forall`.
    term: Term,
    is_exists: bool,
    /// The fresh constants' names and sorts, for proof output.
    skolem_vars: Vec<(Str, YSort)>,
    vsig: Ghost<Sig>,
    ks: Ghost<Seq<Sym>>,
    sigma: Ghost<Map<Sym, STerm>>,
    rho: Ghost<Map<Sym, Sym>>,
    strs: Ghost<Set<Seq<char>>>,
}

impl Skolemization {
    pub closed spec fn vsig(&self) -> Sig {
        self.vsig@
    }

    pub closed spec fn strs(&self) -> Set<Seq<char>> {
        self.strs@
    }

    pub closed spec fn ks(&self) -> Seq<Sym> {
        self.ks@
    }

    pub closed spec fn is_exists(&self) -> bool {
        self.is_exists
    }

    pub closed spec fn sigma(&self) -> Map<Sym, STerm> {
        self.sigma@
    }

    pub closed spec fn rho(&self) -> Map<Sym, Sym> {
        self.rho@
    }

    /// The binders of the quantifier.
    pub closed spec fn vars(&self) -> Seq<(Sym, sundance_spec::syntax::Sort)> {
        qvars(self.vsig@, self.quant)
    }

    /// The substituted body, as a spec term.
    pub closed spec fn body_inst(&self) -> STerm {
        subst(view(self.vsig@, qbody(self.quant)), self.sigma@, self.rho@)
    }

    /// What the Skolem clause needs. The fields are private and only [`Skolemization::new`]
    /// builds a `Skolemization`, so this holds of every value.
    pub closed spec fn wf(&self) -> bool {
        let vsig = self.vsig@;
        let q = self.quant;
        let b = view(vsig, qbody(q));
        let vars = qvars(vsig, q);
        &&& is_quant(q)
        &&& self.is_exists == repr_of(q) is Exists
        &&& fwf(vsig, q)
        &&& closed(view(vsig, q))
        &&& no_capture(b)
        &&& binders_distinct(vars)
        &&& self.ks@.len() == vars.len()
        &&& self.ks@.no_duplicates()
        &&& skolem_names_fresh(self.ks@, self.strs@)
        &&& self.skolem_vars@.len() == vars.len()
        &&& forall|i: int| #![trigger self.skolem_vars@[i]]
            0 <= i < vars.len() ==> Sym::Id(str_chars(self.skolem_vars@[i].0), Seq::empty())
                == self.ks@[i] && sort_view(vsig, self.skolem_vars@[i].1) == vars[i].1
        &&& self.sigma@.dom() =~= binder_syms(vars)
        &&& forall|i: int| #![trigger vars[i]]
            0 <= i < vars.len() ==> self.sigma@[vars[i].0] == STerm::App(self.ks@[i], Seq::empty())
        &&& rename_ok(b, self.sigma@, self.rho@)
        &&& in_fragment(self.term)
        &&& view(vsig, self.term) == (if self.is_exists {
            subst(b, self.sigma@, self.rho@)
        } else {
            STerm::Not(Box::new(subst(b, self.sigma@, self.rho@)))
        })
    }

    /// The fresh constants' names and sorts, for proof output.
    pub fn into_vars(self) -> Vec<(Str, YSort)> {
        self.skolem_vars
    }

    /// The skolemized body.
    pub fn term(&self) -> (r: &Term) {
        &self.term
    }

    /// Skolemize `q`: one fresh constant per bound variable, substituted into the body (negated
    /// for a `forall`, which is skolemized when it is assigned false).
    ///
    /// The kind of `q` is read off the term, not supplied by the caller, so the polarity the
    /// guarded clause is signed with cannot disagree with the quantifier it guards.
    ///
    /// `cache` is read only for its viewing signature.
    pub fn new(ctx: &mut Context, cache: &CNFCache, q: &Term) -> (r: Skolemization)
        requires
            cache.inv(),
            sig_extends(ctx_sig(*old(ctx)), cache.vsig()),
            skolem_pre(cache.vsig(), *q),
        ensures
            r.wf(),
            r.vsig() == cache.vsig(),
            r.strs() == interned(*old(ctx)),
            ctx_sig(*final(ctx)) == ctx_sig(*old(ctx)),
            interned(*old(ctx)).subset_of(interned(*final(ctx))),
    {
        let _ = cache;
        let ghost vsig = cache.vsig();
        let ghost csig = ctx_sig(*ctx);
        let ghost strs0 = interned(*ctx);
        let ghost vars = qvars(vsig, *q);
        let (vbs, m, is_exists) = match term_repr(q) {
            ATerm::Forall(vbs, m) => (vbs, m, false),
            ATerm::Exists(vbs, m) => (vbs, m, true),
            _ => {
                proof {
                    assert(false);
                }
                return no_skolem();
            },
        };
        let body = match term_repr(m) {
            ATerm::Annotated(i, _) => term_clone(i),
            _ => term_clone(m),
        };
        proof {
            lemma_view_quant(vsig, *q);
            assert(body == qbody(*q));
            assert(in_fragment(*q));
            assert(vars =~= binders_view(vsig, vbs@));
        }
        let mut subst = subst_empty();
        let mut skolem_vars: Vec<(Str, YSort)> = Vec::new();
        let ghost mut ks: Seq<Sym> = Seq::empty();
        let mut i: usize = 0;
        while i < vbs.len()
            invariant
                i <= vbs.len(),
                vbs@.len() == vars.len(),
                forall|j: int| #![trigger vars[j]]
                    0 <= j < vars.len() ==> vars[j].0 == Sym::Local(vbs@[j].1 as nat),
                binders_distinct(vars),
                ks.len() == i,
                skolem_vars@.len() == i,
                forall|j: int| #![trigger skolem_vars@[j]]
                    0 <= j < i ==> Sym::Id(str_chars(skolem_vars@[j].0), Seq::empty()) == ks[j]
                        && skolem_vars@[j].1 == vbs@[j].2,
                ctx_sig(*ctx) == csig,
                interned(*ctx) =~= strs0 + sym_chars(ks),
                skolem_names_fresh(ks, strs0),
                ks.no_duplicates(),
                forall|n: nat| #![trigger subst_map(subst).contains_key(n)]
                    subst_map(subst).contains_key(n) <==> exists|j: int|
                        0 <= j < i && #[trigger] vbs@[j].1 as nat == n,
                forall|j: int| #![trigger vbs@[j]]
                    0 <= j < i ==> subst_map(subst).contains_key(vbs@[j].1 as nat) && view(
                        vsig,
                        subst_map(subst)[vbs@[j].1 as nat],
                    ) == STerm::App(ks[j], Seq::empty()) && in_fragment(
                        subst_map(subst)[vbs@[j].1 as nat],
                    ),
            decreases vbs.len() - i,
        {
            let name = fresh_var(ctx, "skolem-variable");
            let ghost nc = str_chars(name);
            let sort = sort_clone(&vbs[i].2);
            skolem_vars.push((str_clone(&name), sort_clone(&sort)));

            let g = mk_skolem_const(ctx, name, sort);
            subst_push(&mut subst, &vbs[i], g);
            proof {
                // Binders have distinct ids, so the new binding overwrites none.
                assert forall|j: int| #![trigger vbs@[j]]
                    0 <= j < i implies vbs@[j].1 != vbs@[i as int].1 by {
                    assert(vars[j].0 == Sym::Local(vbs@[j].1 as nat));
                    assert(vars[i as int].0 == Sym::Local(vbs@[i as int].1 as nat));
                }
                let ghost ks_old = ks;
                ks = ks.push(Sym::Id(nc, Seq::empty()));
                assert(!sym_chars(ks_old).contains(nc));
                assert(ks.no_duplicates()) by {
                    assert forall|a: int, b: int|
                        0 <= a < ks.len() && 0 <= b < ks.len() && a != b implies ks[a] != ks[b] by {
                        if a == ks.len() - 1 || b == ks.len() - 1 {
                            let c = if a == ks.len() - 1 {
                                b
                            } else {
                                a
                            };
                            assert(ks_old[c] == ks[c]);
                            lemma_sym_chars_index(ks_old, c);
                        }
                    }
                }
                assert(sym_chars(ks) =~= sym_chars(ks_old).insert(nc)) by {
                    assert forall|c: Seq<char>| sym_chars(ks).contains(c) implies sym_chars(
                        ks_old,
                    ).insert(nc).contains(c) by {
                        lemma_sym_chars_mem(ks, c);
                        let j = choose|j: int| 0 <= j < ks.len() && #[trigger] ks[j]->Id_0 == c;
                        if j < ks_old.len() {
                            lemma_sym_chars_index(ks_old, j);
                        }
                    }
                    assert forall|c: Seq<char>| sym_chars(ks_old).insert(nc).contains(c) implies
                        sym_chars(ks).contains(c) by {
                        if c != nc {
                            lemma_sym_chars_mem(ks_old, c);
                            let j = choose|j: int|
                                0 <= j < ks_old.len() && #[trigger] ks_old[j]->Id_0 == c;
                            lemma_sym_chars_index(ks, j);
                        } else {
                            lemma_sym_chars_index(ks, ks.len() - 1);
                        }
                    }
                }
                lemma_view_global(vsig, g, nc);
                assert(ks[i as int] == Sym::Id(nc, Seq::<sundance_spec::syntax::IndexV>::empty()));
                assert(skolem_vars@[i as int].1 == vbs@[i as int].2);
            }
            i = i + 1;
        }
        proof {
            // The substituted terms are closed under the signature the `Context` declares too.
            assert forall|x: nat| #![trigger subst_map(subst)[x]]
                subst_map(subst).contains_key(x) implies closed(view(csig, subst_map(subst)[x])) by {
                lemma_view_dt(vsig, csig, subst_map(subst)[x]);
                assert(exists|j: int| 0 <= j < vbs@.len() && #[trigger] vbs@[j].1 as nat == x);
                let j = choose|j: int| 0 <= j < vbs@.len() && #[trigger] vbs@[j].1 as nat == x;
                assert(view(vsig, subst_map(subst)[x]) == STerm::App(ks[j], Seq::empty()));
                assert(free_vars_seq(Seq::<STerm>::empty(), 0) == Set::<Sym>::empty());
                assert(free_vars(STerm::App(ks[j], Seq::<STerm>::empty())) =~= Set::<Sym>::empty());
            }
        }
        let st = term_subst(ctx, &body, &subst);
        proof {
            lemma_view_dt(csig, vsig, body);
            lemma_view_dt(csig, vsig, st);
            lemma_subst_view_dt(csig, vsig, subst);
            let rho0 = choose|rho: Map<Sym, Sym>|
                #[trigger] subst_result(csig, body, subst, st, rho);
            assert(subst_result(vsig, body, subst, st, rho0));
            assert forall|x: nat| #![trigger subst_map(subst)[x]]
                subst_map(subst).contains_key(x) implies in_fragment(subst_map(subst)[x]) by {
                assert(exists|j: int| 0 <= j < vbs@.len() && #[trigger] vbs@[j].1 as nat == x);
                let j = choose|j: int| 0 <= j < vbs@.len() && #[trigger] vbs@[j].1 as nat == x;
            }
        }
        let ghost rho = choose|rho: Map<Sym, Sym>| #[trigger] subst_result(vsig, body, subst, st, rho);
        let ghost sigma = subst_view(vsig, subst);
        let term = if is_exists {
            st
        } else {
            mk_not(ctx, st)
        };
        proof {
            if !is_exists {
                lemma_view_not(vsig, term, st);
            }
            // The substitution's view maps each binder to its Skolem constant.
            assert(sigma.dom() =~= binder_syms(vars)) by {
                assert forall|x: Sym| sigma.dom().contains(x) implies binder_syms(vars).contains(
                    x,
                ) by {
                    assert(exists|n: nat|
                        subst_map(subst).contains_key(n) && x == Sym::Local(n));
                    let n = choose|n: nat| subst_map(subst).contains_key(n) && x == Sym::Local(n);
                    assert(exists|j: int| 0 <= j < vbs@.len() && #[trigger] vbs@[j].1 as nat == n);
                    let j = choose|j: int| 0 <= j < vbs@.len() && #[trigger] vbs@[j].1 as nat == n;
                    assert(vars[j].0 == x);
                    lemma_binder_syms(vars, x);
                }
                assert forall|x: Sym| binder_syms(vars).contains(x) implies sigma.dom().contains(
                    x,
                ) by {
                    lemma_binder_syms(vars, x);
                    let j = choose|j: int| 0 <= j < vars.len() && #[trigger] vars[j].0 == x;
                    assert(subst_map(subst).contains_key(vbs@[j].1 as nat));
                    assert(subst_map(subst).dom().map(|n: nat| Sym::Local(n)).contains(x));
                }
            }
            assert forall|j: int| #![trigger vars[j]]
                0 <= j < vars.len() implies sigma[vars[j].0] == STerm::App(ks[j], Seq::empty()) by {
                assert(vars[j].0 == Sym::Local(vbs@[j].1 as nat));
            }
        }
        Skolemization {
            quant: term_clone(q),
            term,
            is_exists,
            skolem_vars,
            vsig: Ghost(vsig),
            ks: Ghost(ks),
            sigma: Ghost(sigma),
            rho: Ghost(rho),
            strs: Ghost(strs0),
        }
    }
}

/// The term is not a quantifier.
///
/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn no_skolem() -> (r: Skolemization)
    ensures
        false,
{
    panic!("We can only skolemize an existential or a negated forall")
}

/// The view of an allocated constant is the application of its name to no arguments.
pub proof fn lemma_view_global(sig: Sig, g: Term, nc: Seq<char>)
    requires
        repr_of(g) matches ATerm::Global(f, _) && f.0.indices@.len() == 0 && str_chars(f.0.symbol)
            == nc,
    ensures
        view(sig, g) == STerm::App(Sym::Id(nc, Seq::empty()), Seq::<STerm>::empty()),
        in_fragment(g),
{
    match repr_of(g) {
        ATerm::Global(f, _) => {
            assert(f.0.indices@.map_values(|i: alg::Index<Str>| index_view(i)) =~= Seq::empty());
        },
        _ => {},
    }
}

// ---------------------------------------------------------------------------
// The clause batch
// ---------------------------------------------------------------------------

/// The clauses of a Skolemization: the guarded clause that makes the constants witnesses of the
/// quantifier, then the definitional clauses of the skolemized body, each guarded by the body's
/// own literal. Only [`skolem_clauses`] builds one, so `wf()` holds of every value.
// The ghost fields are erased by `cargo build`.
#[allow(dead_code)]
pub struct SkolemBatch {
    top: Vec<i32>,
    /// The uids of `top`'s literals' terms (`CNFCache::describe`).
    top_uids: Vec<u64>,
    rest: ClauseBuf,
    /// The NNF of the skolemized body, for proof output.
    nnf: Term,
    /// The skolemized body, for proof output.
    skolem: Term,
    /// The quantifier's literal, signed as the Skolemization's premise.
    pub quantifier: i32,
    /// The quantifier's literal as the cache holds it, for proof output.
    pub quantifier_lit: i32,
    /// The literal of the NNF of the skolemized body.
    pub nnf_lit: i32,
    /// The literal of the skolemized body if it differs from its NNF, else `0`.
    pub skolem_lit: i32,
    sig_before: Ghost<Sig>,
    sig2: Ghost<Sig>,
    /// `sig_before`, as exec data (`sig2`'s is `rest`'s).
    before: Rc<SigAnchor>,
    ks: Ghost<Seq<Sym>>,
    vq: Ghost<STerm>,
    lits: Ghost<LitMap>,
    strs2: Ghost<Set<Seq<char>>>,
}

impl SkolemBatch {
    /// The batch is never mutated after `skolem_clauses` builds it, so `wf()` is its type
    /// invariant: verified code knows it of a batch that unverified code hands over.
    #[verifier::type_invariant]
    closed spec fn type_inv(&self) -> bool {
        self.wf()
    }

    /// Every batch is well formed (the type invariant).
    /// (No run-time effect.)
    #[inline(always)]
    pub fn lemma_wf(&self)
        ensures
            self.wf(),
    {
        proof {
            use_type_invariant(self);
        }
    }

    pub closed spec fn sig_before(&self) -> Sig {
        self.sig_before@
    }

    pub closed spec fn sig2(&self) -> Sig {
        self.sig2@
    }

    pub closed spec fn ks(&self) -> Seq<Sym> {
        self.ks@
    }

    pub closed spec fn vq(&self) -> STerm {
        self.vq@
    }

    pub closed spec fn lits(&self) -> LitMap {
        self.lits@
    }

    pub closed spec fn strs2(&self) -> Set<Seq<char>> {
        self.strs2@
    }

    pub closed spec fn top_clause(&self) -> Seq<i32> {
        self.top@
    }

    pub closed spec fn rest_clauses(&self) -> Seq<Seq<i32>> {
        self.rest.view().map_values(|c: Vec<i32>| c@)
    }

    pub closed spec fn rest_proved(&self, j: int) -> bool {
        self.rest.proved()[j]
    }

    pub closed spec fn rest_lits(&self) -> LitMap {
        self.rest.lits()
    }

    /// The batch, as a clause database: the guarded clause, then the definitions.
    pub open spec fn clauses_spec(&self) -> Seq<Clause> {
        seq![clause_of(self.top_clause())] + self.rest_clauses().map_values(
            |c: Seq<i32>| clause_of(c),
        )
    }

    /// What the Skolemization step lemma needs of the batch.
    pub closed spec fn wf(&self) -> bool {
        &&& skolem_extends(self.sig_before@, self.sig2@, self.ks@, quant_vars(self.vq@))
        &&& names_interned(self.sig2@, self.strs2@)
        &&& (self.vq@ is Exists || self.vq@ is Forall)
        &&& wf_formula(self.sig_before@, self.vq@)
        &&& skolem_cond_clause(
            self.sig2@,
            self.vq@,
            self.ks@,
            self.lits@,
            clause_of(self.top@),
        )
        &&& self.rest.wf()
        &&& self.rest.hyps() == Seq::<STerm>::empty()
        &&& self.rest.sig() == self.sig2@
        &&& lits_extend(self.rest_lits(), self.lits@)
        &&& self.rest.view().len() == self.rest_clauses().len()
        &&& forall|j: int| #![trigger self.rest.view()[j]]
            0 <= j < self.rest.view().len() ==> self.rest.view()[j]@ == self.rest_clauses()[j]
        &&& self.rest.proved_from(0)
        &&& self.before.sig() == self.sig_before@
        &&& described(self.lits@, self.top@, self.top_uids@)
        &&& lits_wf(self.sig2@, self.lits@)
    }

    /// The description of the guarded clause.
    pub fn top_uids(&self) -> (r: &Vec<u64>)
        requires
            self.wf(),
        ensures
            described(self.lits(), self.top_clause(), r@),
    {
        &self.top_uids
    }

    /// The descriptions of the definitional clauses.
    pub closed spec fn rest_uids_spec(&self) -> Seq<Seq<u64>> {
        self.rest.uids_spec()
    }

    /// Whether the definitional clauses carry descriptions.
    pub fn rest_describing(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r ==> forall|j: int| #![trigger self.rest_clauses()[j]]
                0 <= j < self.rest_clauses().len() ==> described(
                    self.rest_lits(),
                    self.rest_clauses()[j],
                    self.rest_uids_spec()[j],
                ),
    {
        let r = self.rest.describing();
        proof {
            if r {
                assert forall|j: int| #![trigger self.rest_clauses()[j]]
                    0 <= j < self.rest_clauses().len() implies described(
                    self.rest_lits(),
                    self.rest_clauses()[j],
                    self.rest.uids_spec()[j],
                ) by {
                    assert(self.rest.proved()[j]);
                    assert(self.rest.view()[j]@ == self.rest_clauses()[j]);
                    self.rest.lemma_described(j);
                }
            }
        }
        r
    }

    /// The description of definitional clause `j`.
    pub fn rest_uids(&self, j: usize) -> (r: &Vec<u64>)
        requires
            self.wf(),
            j < self.rest_clauses().len(),
        ensures
            r@ == self.rest_uids_spec()[j as int],
    {
        self.rest.uids(j)
    }

    /// The signature before the batch, as exec data.
    pub fn anchor_before(&self) -> (r: &SigAnchor)
        requires
            self.wf(),
        ensures
            r.sig() == self.sig_before(),
    {
        &self.before
    }

    /// The signature after the batch, as exec data, shared.
    pub fn anchor_after(&self) -> (r: Rc<SigAnchor>)
        requires
            self.wf(),
        ensures
            r.sig() == self.sig2(),
    {
        self.rest.anchor_rc()
    }

    /// Every definitional clause is proved.
    pub proof fn lemma_rest_proved(&self, j: int)
        requires
            self.wf(),
            0 <= j < self.rest_clauses().len(),
        ensures
            self.rest_proved(j),
    {
        assert(self.rest.proved()[j]);
    }

    /// The guarded clause.
    pub fn top(&self) -> (r: Vec<i32>)
        ensures
            r@ == self.top_clause(),
    {
        crate::verified::clause_buf::clone_clause(&self.top)
    }

    pub fn rest_len(&self) -> (r: usize)
        ensures
            r == self.rest_clauses().len(),
    {
        self.rest.len()
    }

    pub fn rest_clause(&self, j: usize) -> (r: Vec<i32>)
        requires
            j < self.rest_clauses().len(),
        ensures
            r@ == self.rest_clauses()[j as int],
    {
        crate::verified::clause_buf::clone_clause(self.rest.get(j))
    }

    /// Definitional clause `j`, borrowed, for proof output.
    pub fn rest_ref(&self, j: usize) -> (r: &Vec<i32>)
        requires
            j < self.rest_clauses().len(),
    {
        self.rest.get(j)
    }

    /// The skolemized body and its NNF, for proof output.
    pub fn terms(&self) -> (r: (&Term, &Term)) {
        (&self.skolem, &self.nnf)
    }

    /// The structural facts the Skolemization step lemma needs of the batch.
    pub proof fn lemma_step_facts(&self)
        requires
            self.wf(),
        ensures
            skolem_extends(self.sig_before(), self.sig2(), self.ks(), quant_vars(self.vq())),
            names_interned(self.sig2(), self.strs2()),
            self.vq() is Exists || self.vq() is Forall,
            wf_formula(self.sig_before(), self.vq()),
    {
    }

    /// The guarded clause holds under any choice of witnesses, read through a larger literal map.
    pub proof fn lemma_top(&self, lits2: LitMap)
        requires
            self.wf(),
            lits_extend(self.lits(), lits2),
        ensures
            skolem_cond_clause(self.sig2(), self.vq(), self.ks(), lits2, clause_of(self.top_clause())),
    {
        lemma_skolem_cond_extend(
            self.sig2(),
            self.vq(),
            self.ks(),
            self.lits(),
            lits2,
            clause_of(self.top_clause()),
        );
    }

    /// The guarded clause holds under any choice of witnesses, read through the batch's map.
    pub proof fn lemma_top_cond(&self)
        requires
            self.wf(),
        ensures
            skolem_cond_clause(self.sig2(), self.vq(), self.ks(), self.lits(), clause_of(self.top_clause())),
    {
    }

    /// The batch's literal maps stand for closed, well-sorted formulas.
    pub proof fn lemma_lits_wf(&self)
        requires
            self.wf(),
        ensures
            lits_wf(self.sig2(), self.lits()),
            lits_wf(self.sig2(), self.rest_lits()),
    {
        self.rest.lemma_lits_wf();
    }

    /// A proved definitional clause is valid under the definitions' own map.
    pub proof fn lemma_rest_valid(&self, j: int)
        requires
            self.wf(),
            0 <= j < self.rest_clauses().len(),
            self.rest_proved(j),
        ensures
            valid_clause(self.sig2(), self.rest_lits(), clause_of(self.rest_clauses()[j])),
    {
        let cl = clause_of(self.rest_clauses()[j]);
        self.rest.lemma_proved(j);
        lemma_entailed_empty_valid(self.sig2(), self.rest_lits(), cl);
    }

    /// A proved definitional clause is valid, so it holds under any choice of witnesses.
    pub proof fn lemma_rest(&self, lits2: LitMap, j: int)
        requires
            self.wf(),
            lits_extend(self.lits(), lits2),
            0 <= j < self.rest_clauses().len(),
            self.rest_proved(j),
        ensures
            skolem_cond_clause(
                self.sig2(),
                self.vq(),
                self.ks(),
                lits2,
                clause_of(self.rest_clauses()[j]),
            ),
    {
        let cl = clause_of(self.rest_clauses()[j]);
        self.rest.lemma_proved(j);
        lemma_lits_extend_trans(self.rest_lits(), self.lits(), lits2);
        lemma_entailed_extend(self.sig2(), Seq::empty(), self.rest_lits(), lits2, cl);
        lemma_entailed_empty_valid(self.sig2(), lits2, cl);
        lemma_valid_skolem_cond(self.sig2(), self.vq(), self.ks(), lits2, cl);
    }

    /// Indexing `clauses_spec`.
    pub proof fn lemma_clauses_index(&self)
        requires
            self.wf(),
        ensures
            self.clauses_spec().len() == 1 + self.rest_clauses().len(),
            self.clauses_spec()[0] == clause_of(self.top_clause()),
            forall|j: int| #![trigger self.rest_clauses()[j]]
                0 <= j < self.rest_clauses().len() ==> self.clauses_spec()[1 + j] == clause_of(
                    self.rest_clauses()[j],
                ),
    {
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

// ---------------------------------------------------------------------------
// Materialization
// ---------------------------------------------------------------------------

/// What a Skolemization does to the solver state: the cache's signature grows by the Skolem
/// constants, the literal map only grows, the `Context` declares the same symbols, and its
/// interned strings only grow.
pub open spec fn skolem_grows(a: SolverState, b: SolverState, sig2: Sig) -> bool {
    &&& ss_cache(b).inv()
    &&& ss_cache(b).sig() == sig2
    &&& ss_cache(b).vsig() == sig2
    &&& lits_extend(ss_cache(a).lits(), ss_cache(b).lits())
    &&& ctx_sig(ss_ctx(b)) == ctx_sig(ss_ctx(a))
    &&& interned(ss_ctx(a)).subset_of(interned(ss_ctx(b)))
}

/// Materialize `sk`: grow the signature by its Skolem constants, then build the clause batch.
///
/// `glue` is the solver's glue, which tracks `ss`'s cache; it provides `wf_sig`. The
/// `names_interned` precondition is the freshness obligation at the unverified caller: every
/// symbol of the current signature was interned before `sk` drew its names, which holds because
/// Skolemizations are materialized in the order they were created.
pub fn skolem_clauses(
    glue: &Glue,
    ss: &mut SolverState,
    sk: &Skolemization,
    ddsmt: bool,
    lazy_dt: bool,
) -> (r: SkolemBatch)
    requires
        !ddsmt,
        lazy_dt,
        glue.inv(),
        glue.tracks(&ss_cache(*old(ss))),
        crate::verified::side::ss_ok(*old(ss)),
        sk.wf(),
        sig_extends(sk.vsig(), ss_cache(*old(ss)).vsig()),
        names_interned(ss_cache(*old(ss)).sig(), sk.strs()),
    ensures
        skolem_grows(*old(ss), *final(ss), r.sig2()),
        crate::verified::side::ss_ok(*final(ss)),
        r.wf(),
        r.sig_before() == ss_cache(*old(ss)).sig(),
        lits_extend(r.lits(), ss_cache(*final(ss)).lits()),
        lits_extend(ss_cache(*old(ss)).lits(), r.lits()),
{
    let _ = glue;
    let ghost s0 = *ss;
    let ghost sig_b = ss_cache(s0).sig();
    let ghost vars = qvars(sig_b, sk.quant);
    let ghost ks = sk.ks@;
    let ghost sig2 = skolem_sig(sig_b, ks, vars);
    let ghost vq = view(sig_b, sk.quant);
    let ghost csig = ctx_sig(ss_ctx(s0));
    proof {
        glue.lemma_wf_sig();
        ss_cache(s0).lemma_grows_refl();
        // The facts recorded at matching time carry over to the current signature.
        lemma_sk_extend(sk, sig_b);
        lemma_skolem_fresh(sig_b, ks, sk.strs@);
        lemma_skolem_sig(sig_b, sig_b.funs.dom() + sig_b.dt.funs.dom(), ks, vars);
        lemma_skolem_wf_sig(sig_b, sig2, ks, vars);
        lemma_skolem_names_interned(sig_b, sig2, ks, vars, sk.strs@);
        lemma_sig_extends_trans(csig, sig_b, sig2);
    }
    let before = ss_cache_ref(ss).anchor();
    // The NNF of the skolemized body, under the extended signature.
    let n = {
        let (ctx, cache) = ss_parts(ss);
        proof {
            // The exec constants of `sk` give exactly the extension `sig2`.
            let es = entries_view(sk.skolem_vars@);
            ss_cache(s0).lemma_anchored();
            assert(entry_syms(es) =~= ks);
            assert forall|i: int| #![trigger es[i]] 0 <= i < es.len() implies es[i].1 == vars[i].1 by {
                assert(sk.skolem_vars@[i] == sk.skolem_vars@[i]);
                lemma_sort_view_dt(input_sig(), sk.vsig(), sk.skolem_vars@[i].1);
            }
            lemma_skolem_sig_sorts(sig_b, ks, es, vars);
            assert(consts_fresh(sig_b, es)) by {
                assert forall|i: int| #![trigger es[i]] 0 <= i < es.len() implies !sig_b.funs.contains_key(
                    es[i].0,
                ) by {
                    assert(entry_syms(es)[i] == ks[i]);
                }
            }
        }
        cache.extend_sig(&sk.skolem_vars);
        proof {
            lemma_sk_extend(sk, sig2);
            lemma_skolem_body_wf(sk, sig_b, sig2, ks, vars);
        }
        nnf(ctx, cache, &sk.term, true)
    };
    let ghost s2 = *ss;
    proof {
        assert(closed_term(sig2, n));
    }
    // Its side constraints, then its registration, as the unverified code did.
    let mut side = ClauseBuf::new(ss_cache_ref(ss));
    if ddsmt {
        // `--ddsmt` is outside the verified configuration; this branch is unreachable here.
        let extra = ss_unverified_side(ss, &n, true, ddsmt, lazy_dt);
        side.extend_unproved(extra);
    } else {
        crate::verified::side::side_constraints(ss, &n, true, ddsmt, lazy_dt, &mut side);
    }
    ss_insert_predecessor(ss, &n, true);
    let ghost s3 = *ss;
    let (ctx, cache) = ss_parts(ss);
    // `cnf_tseitin` of the NNF: the NNF again (a cache hit), then its Tseitin definitions.
    let n2 = nnf(ctx, cache, &n, true);
    let mut inner = ClauseBuf::new(cache);
    let _ = tseitin(ctx, cache, &n2, &mut inner);
    let ghost c3 = *cache;
    let nnf_lit = match cache.lookup(&n) {
        Some(l) => l,
        None => no_literal_for("body"),
    };
    // Must happen after the Tseitin definitions, so their literals are allocated first.
    let skolem_lit = if term_uid(&sk.term) != term_uid(&n) {
        match cache.lookup(&sk.term) {
            Some(l) => l,
            None => cache.new_var_for_term(&sk.term),
        }
    } else {
        0
    };
    let ql = match cache.lookup(&sk.quant) {
        Some(l) => l,
        None => no_literal_for("quantifier"),
    };
    let ghost c4 = *cache;
    proof {
        lemma_denotes_extend(sig2, sig2, c3.lits(), c4.lits(), nnf_lit as int, view(sig2, n));
        c4.lemma_mapped_lit_ok(ql as int);
        c4.lemma_mapped_lit_ok(nnf_lit as int);
    }
    let qdl = if sk.is_exists {
        ql
    } else {
        -ql
    };
    let top = vec![-qdl, nnf_lit];
    proof {
        assert(clause_of(top@) =~= skolem_clause(sk.is_exists, ql as int, nnf_lit as int));
        lemma_skolem_top(sk, &c4, sig_b, sig2, ks, vars, ql as int, nnf_lit as int, n);
    }
    let nnf_neg = -nnf_lit;
    let mut rest = ClauseBuf::new(cache);
    rest.extend_guarded(cache, &inner, nnf_neg);
    rest.extend_guarded(cache, &side, nnf_neg);
    let ghost c5 = *cache;
    proof {
        lemma_skolem_cond_extend(sig2, vq, ks, c4.lits(), c5.lits(), clause_of(top@));
    }
    let top_uids = cache.describe(&top);
    proof {
        c5.lemma_inv_lits_wf();
    }
    SkolemBatch {
        top,
        top_uids,
        rest,
        nnf: n,
        skolem: term_clone(&sk.term),
        quantifier: qdl,
        quantifier_lit: ql,
        nnf_lit,
        skolem_lit,
        sig_before: Ghost(sig_b),
        sig2: Ghost(sig2),
        before,
        ks: Ghost(ks),
        vq: Ghost(vq),
        lits: Ghost(c5.lits()),
        strs2: Ghost(sk.strs@ + sym_chars(ks)),
    }
}

/// A Skolem extension of a well-formed signature is well-formed: the datatype part is unchanged,
/// and the new symbols are not datatype symbols.
pub proof fn lemma_skolem_wf_sig(
    sig: Sig,
    sig2: Sig,
    ks: Seq<Sym>,
    vars: Seq<(Sym, sundance_spec::syntax::Sort)>,
)
    requires
        wf_sig(sig),
        skolem_extends(sig, sig2, ks, vars),
    ensures
        wf_sig(sig2),
{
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

/// The Skolem names join the set the signature's symbols are drawn from.
pub proof fn lemma_skolem_names_interned(
    sig: Sig,
    sig2: Sig,
    ks: Seq<Sym>,
    vars: Seq<(Sym, sundance_spec::syntax::Sort)>,
    strs: Set<Seq<char>>,
)
    requires
        names_interned(sig, strs),
        skolem_extends(sig, sig2, ks, vars),
        skolem_names_fresh(ks, strs),
    ensures
        names_interned(sig2, strs + sym_chars(ks)),
{
    assert forall|f: Sym| #[trigger] sig2.funs.contains_key(f) implies f is Id && (strs + sym_chars(
        ks,
    )).contains(f->Id_0) by {
        if !sig.funs.contains_key(f) {
            assert(ks.contains(f));
            let i = choose|i: int| 0 <= i < ks.len() && ks[i] == f;
            lemma_sym_chars_index(ks, i);
        }
    }
}

/// `sig_extends` is transitive.
pub proof fn lemma_sig_extends_trans(a: Sig, b: Sig, c: Sig)
    requires
        sig_extends(a, b),
        sig_extends(b, c),
    ensures
        sig_extends(a, c),
{
    vstd::map_lib::lemma_submap_of_trans(a.funs, b.funs, c.funs);
}

/// A Skolemization's recorded facts, read under a signature that extends the one it was built
/// under: the view does not change and well-sortedness is preserved.
proof fn lemma_sk_extend(sk: &Skolemization, sig2: Sig)
    requires
        sk.wf(),
        sig_extends(sk.vsig(), sig2),
    ensures
        view(sig2, sk.quant) == view(sk.vsig(), sk.quant),
        view(sig2, qbody(sk.quant)) == view(sk.vsig(), qbody(sk.quant)),
        view(sig2, sk.term) == view(sk.vsig(), sk.term),
        qvars(sig2, sk.quant) == qvars(sk.vsig(), sk.quant),
        wf_formula(sig2, view(sig2, sk.quant)),
{
    let vsig = sk.vsig@;
    let q = sk.quant;
    lemma_view_dt(vsig, sig2, q);
    lemma_view_dt(vsig, sig2, qbody(q));
    lemma_view_dt(vsig, sig2, sk.term);
    match repr_of(q) {
        ATerm::Forall(vbs, _) => {
            lemma_binders_view_dt(vsig, sig2, vbs@);
        },
        ATerm::Exists(vbs, _) => {
            lemma_binders_view_dt(vsig, sig2, vbs@);
        },
        _ => {},
    }
    lemma_sort_of_extends(vsig, sig2, Map::empty(), view(vsig, q));
}

/// The skolemized body is a closed, well-sorted formula of the extended signature, and the
/// substitution is a proper instantiation of the quantifier's binders by the constants.
proof fn lemma_skolem_body_wf(
    sk: &Skolemization,
    sig_b: Sig,
    sig2: Sig,
    ks: Seq<Sym>,
    vars: Seq<(Sym, sundance_spec::syntax::Sort)>,
)
    requires
        sk.wf(),
        wf_sig(sig2),
        skolem_extends(sig_b, sig2, ks, vars),
        ks == sk.ks(),
        vars == qvars(sk.vsig(), sk.quant),
        wf_formula(sig2, view(sig2, sk.quant)),
        qvars(sig2, sk.quant) == vars,
        view(sig2, sk.quant) == view(sk.vsig(), sk.quant),
        view(sig2, qbody(sk.quant)) == view(sk.vsig(), qbody(sk.quant)),
        view(sig2, sk.term) == view(sk.vsig(), sk.term),
    ensures
        inst_ok(sig2, vars, view(sig2, qbody(sk.quant)), sk.sigma()),
        fwf(sig2, sk.term),
{
    let b = view(sig2, qbody(sk.quant));
    let sigma = sk.sigma@;
    lemma_view_quant(sig2, sk.quant);
    // Every binder is mapped to its Skolem constant, which has the binder's sort.
    assert forall|i: int|
        #![trigger vars[i]]
        0 <= i < vars.len() && sigma.contains_key(vars[i].0) implies well_sorted(
        sig2,
        Map::empty(),
        sigma[vars[i].0],
        vars[i].1,
    ) by {
        lemma_skolem_const_sort(sig_b, sig2, ks, vars, i);
    }
    assert(free_vars(view(sig2, sk.quant)) =~= Set::<Sym>::empty());
    assert(view(sig2, sk.quant) == quant(sk.is_exists(), vars, b));
    assert(free_vars(quant(sk.is_exists(), vars, b)) == free_vars(b).difference(
        binder_syms(vars),
    ));
    assert(free_vars(b).subset_of(sigma.dom())) by {
        assert forall|x: Sym| #[trigger] free_vars(b).contains(x) implies sigma.dom().contains(
            x,
        ) by {
            assert(!free_vars(quant(sk.is_exists(), vars, b)).contains(x));
        }
    }
    // The instance of a well-sorted quantifier is a well-sorted formula.
    lemma_instance_sort(sig2, vars, b, sigma, sk.rho());
    assert(sort_of(sig2, bind_sorts(Map::empty(), vars), b) == Some(
        sundance_spec::syntax::Sort::Bool,
    ));
}

/// The guarded clause of the Skolemization holds whenever the constants are witnesses.
proof fn lemma_skolem_top(
    sk: &Skolemization,
    cache: &CNFCache,
    sig_b: Sig,
    sig2: Sig,
    ks: Seq<Sym>,
    vars: Seq<(Sym, sundance_spec::syntax::Sort)>,
    lq: Lit,
    lv: Lit,
    n: Term,
)
    requires
        sk.wf(),
        cache.inv(),
        cache.sig() == sig2,
        cache.vsig() == sig2,
        wf_sig(sig2),
        skolem_extends(sig_b, sig2, ks, vars),
        ks == sk.ks(),
        vars == qvars(sk.vsig(), sk.quant),
        qvars(sig2, sk.quant) == vars,
        wf_formula(sig2, view(sig2, sk.quant)),
        view(sig2, sk.quant) == view(sk.vsig(), sk.quant),
        view(sig2, qbody(sk.quant)) == view(sk.vsig(), qbody(sk.quant)),
        view(sig2, sk.term) == view(sk.vsig(), sk.term),
        inst_ok(sig2, vars, view(sig2, qbody(sk.quant)), sk.sigma()),
        cache.denotes(lq, sk.quant),
        cache.denotes(lv, n),
        nnf_rel(sig2, sk.term, n, true),
        fwf(sig2, sk.term),
    ensures
        skolem_cond_clause(
            sig2,
            view(sig2, sk.quant),
            ks,
            cache.lits(),
            skolem_clause(sk.is_exists(), lq, lv),
        ),
{
    let b = view(sig2, qbody(sk.quant));
    let psi = view(sig2, n);
    let st = subst(b, sk.sigma(), sk.rho());
    lemma_view_quant(sig2, sk.quant);
    assert(view(sig2, sk.quant) == quant(sk.is_exists(), vars, b));
    assert forall|I: Interp| #![trigger holds(sig2.dt, I, psi)]
        wf_interp(sig2, I) implies holds(sig2.dt, I, psi) == (holds(sig2.dt, I, st)
        == sk.is_exists()) by {
        assert(holds(sig2.dt, I, psi) == holds(sig2.dt, I, view(sig2, sk.term)));
    }
    assert forall|i: int| #![trigger ks[i]] 0 <= i < ks.len() implies !sig2.dt.funs.contains_key(
        ks[i],
    ) by {
    }
    assert(wf_sig(sig2));
    assert(wf_formula(sig2, quant(sk.is_exists(), vars, b)));
    assert(inst_ok(sig2, vars, b, sk.sigma()));
    assert(rename_ok(b, sk.sigma(), sk.rho()));
    assert(no_capture(b));
    assert(ks.len() == vars.len());
    assert forall|i: int| #![trigger vars[i]]
        0 <= i < vars.len() implies sk.sigma().contains_key(vars[i].0) && sk.sigma()[vars[i].0]
        == STerm::App(ks[i], Seq::<STerm>::empty()) by {
        lemma_binder_syms(vars, vars[i].0);
    }
    assert(forall|i: int, j: int| #![trigger vars[i], vars[j]]
        0 <= i < vars.len() && 0 <= j < vars.len() && vars[i].0 == vars[j].0 ==> i == j);
    assert(lit_denotes(sig2, cache.lits(), lq, quant(sk.is_exists(), vars, b)));
    assert(lit_denotes(sig2, cache.lits(), lv, psi));
    lemma_skolem_clause(
        sig2,
        cache.lits(),
        sk.is_exists(),
        vars,
        b,
        sk.sigma(),
        sk.rho(),
        ks,
        lq,
        lv,
        psi,
    );
}

} // verus!
