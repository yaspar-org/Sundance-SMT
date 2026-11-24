// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Verified quantifier instantiation (formerly the instance half of `quantifiers/quantifier.rs`).
//!
//! * [`Instance::new`] substitutes the matched terms into the body of a quantifier
//!   `Q = (forall x̄ body)` or `(exists x̄ body)` (yaspar's `Term::subst`, T-Y10), at matching
//!   time. The result records, as ghost state, the facts the instance clause needs.
//! * [`instance_clauses`] materializes it: for `t = body[σ]` (or `(not body[σ])` for `exists`), the
//!   NNF of `t`, its registration (`insert_predecessor`), its Tseitin definitions (valid), and
//!   the *guarded* top clause `¬Q ∨ nnf(t)` (or `Q ∨ nnf(t)` for `exists`), which is valid by
//!   `sundance_spec::instance::lemma_instance_clause`. The top literal is deliberately not
//!   asserted on its own: the Tseitin definitions are valid without a guard because they only
//!   define their variables.
//! * [`instance_side`] adds the side constraints of `nnf(t)` (`side::side_constraints`).
//!
//! Every clause goes into a [`ClauseBuf`] without hypotheses, so a proved clause is valid;
//! `Glue::push_buffered` queues it. Every clause is proved, the datatype axioms among the side
//! constraints included.
//!
//! The precondition of [`Instance::new`], `inst_pre`, is an obligation at its unverified caller
//! (`instantiate_quantifiers`): the quantifier is a closed, well-sorted formula in the fragment
//! whose body is capture-free, and the matched terms are closed terms in the fragment of their
//! binders' sorts, covering the variables of the body.
//!
//! The computation is the one `quantifier.rs` did, in the same order. `let_elim` of the instance
//! is skipped: the instance has no `let` (the input is let-eliminated and substitution introduces
//! none), and on a let-free term `let_elim` returns the term itself without allocating.

use crate::solver_state::SolverState;
use crate::verified::clause_buf::ClauseBuf;
#[cfg(verus_only)]
use crate::verified::clause_queue::clause_of;
use crate::verified::cnf_cache::CNFCache;
use crate::verified::glue::Glue;
use crate::verified::nnf::nnf;
#[cfg(verus_only)]
use crate::verified::nnf::{lemma_view_annot, lemma_view_not};
use crate::verified::solver_state_spec::*;
use crate::verified::tseitin::tseitin;
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::yaspar_spec::*;
#[cfg(verus_only)]
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::instance::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
#[cfg(verus_only)]
use sundance_spec::subst::*;
#[cfg(verus_only)]
use sundance_spec::syntax::sig_extends;
use sundance_spec::syntax::{Sig, Sym, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::tseitin::lemma_lits_extend_trans;
#[cfg(verus_only)]
use sundance_spec::typing::*;
use vstd::prelude::*;
use yaspar_ir::ast::{Context, Substitution, Term};

verus! {

broadcast use axiom_depth;

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn no_literal_for(what: &str) -> (r: i32)
    ensures
        false,
{
    panic!("no literal for the {}", what)
}

// ---------------------------------------------------------------------------
// Quantifiers in the view
// ---------------------------------------------------------------------------

/// `q` is a quantifier.
pub open spec fn is_quant(q: Term) -> bool {
    repr_of(q) is Forall || repr_of(q) is Exists
}

/// The body of a quantifier, without its annotation (the `:pattern`s).
pub open spec fn qbody(q: Term) -> Term {
    let m = match repr_of(q) {
        ATerm::Forall(_, m) => m,
        ATerm::Exists(_, m) => m,
        _ => q,
    };
    match repr_of(m) {
        ATerm::Annotated(i, _) => i,
        _ => m,
    }
}

/// The view of the binders of a quantifier.
pub open spec fn qvars(vsig: Sig, q: Term) -> Seq<(Sym, sundance_spec::syntax::Sort)> {
    match repr_of(q) {
        ATerm::Forall(vbs, _) => binders_view(vsig, vbs@),
        ATerm::Exists(vbs, _) => binders_view(vsig, vbs@),
        _ => Seq::empty(),
    }
}

/// The view of a quantifier is `quant` of its binders and its body; its body is in the fragment
/// if it is.
pub proof fn lemma_view_quant(vsig: Sig, q: Term)
    requires
        is_quant(q),
    ensures
        view(vsig, q) == quant(repr_of(q) is Exists, qvars(vsig, q), view(vsig, qbody(q))),
        in_fragment(q) ==> in_fragment(qbody(q)),
{
    let m = match repr_of(q) {
        ATerm::Forall(_, m) => m,
        ATerm::Exists(_, m) => m,
        _ => q,
    };
    assert(children(repr_of(q)) == seq![m]);
    lemma_view_child(vsig, q, 0);
    if let ATerm::Annotated(i, _) = repr_of(m) {
        lemma_view_annot(vsig, m, i);
    }
}

/// The obligation at the unverified caller of [`Instance::new`]: `q` is a closed, well-sorted
/// quantifier in the fragment whose body is capture-free, and `s` maps (some of) its binders to
/// closed terms in the fragment of the binders' sorts, covering the free variables of the body.
///
/// It says nothing about which *kind* of quantifier `q` is: [`Instance::new`] reads the kind off
/// the term, and the clause is valid for either kind (negated body and the opposite guard sign
/// for an `exists`). So the caller's choice of instantiating `q` rather than skolemizing it is a
/// heuristic with no soundness obligation attached.
pub open spec fn inst_pre(vsig: Sig, q: Term, s: Substitution) -> bool {
    &&& is_quant(q)
    &&& fwf(vsig, q)
    &&& no_capture(view(vsig, qbody(q)))
    &&& inst_ok(vsig, qvars(vsig, q), view(vsig, qbody(q)), subst_view(vsig, s))
    &&& forall|n: nat| #![trigger subst_map(s)[n]]
        subst_map(s).contains_key(n) ==> in_fragment(subst_map(s)[n]) && closed(
            view(vsig, subst_map(s)[n]),
        )
}

// ---------------------------------------------------------------------------
// Instances
// ---------------------------------------------------------------------------

/// A quantifier instance: the quantifier and its body with the matched terms substituted.
// The ghost fields are erased by `cargo build`.
#[allow(dead_code)]
pub struct Instance {
    quant: Term,
    term: Term,
    is_exists: bool,
    vsig: Ghost<Sig>,
    sigma: Ghost<Map<Sym, STerm>>,
    rho: Ghost<Map<Sym, Sym>>,
}

impl Instance {
    pub closed spec fn vsig(&self) -> Sig {
        self.vsig@
    }

    /// What the instance clause needs. The fields are private and only [`Instance::new`] builds
    /// an `Instance`, so this holds of every value.
    pub closed spec fn wf(&self) -> bool {
        let vsig = self.vsig@;
        let q = self.quant;
        let b = view(vsig, qbody(q));
        &&& is_quant(q)
        &&& self.is_exists == repr_of(q) is Exists
        &&& wf_formula(vsig, view(vsig, q))
        &&& no_capture(b)
        &&& inst_ok(vsig, qvars(vsig, q), b, self.sigma@)
        &&& rename_ok(b, self.sigma@, self.rho@)
        &&& view(vsig, self.term) == subst(b, self.sigma@, self.rho@)
        &&& in_fragment(self.term)
    }

    /// Substitute `s` into the body of the quantifier `q` (`Term::subst`).
    ///
    /// `cache` is read only for its viewing signature, which is the one the `Context` declares
    /// plus the Skolem constants introduced so far.
    pub fn new(ctx: &mut Context, cache: &CNFCache, q: &Term, s: &Substitution) -> (r: Instance)
        requires
            cache.inv(),
            sig_extends(ctx_sig(*old(ctx)), cache.vsig()),
            inst_pre(cache.vsig(), *q, *s),
        ensures
            r.wf(),
            r.vsig() == cache.vsig(),
            ctx_frame(*old(ctx), *final(ctx)),
    {
        let _ = cache;
        let ghost vsig = cache.vsig();
        let ghost csig = ctx_sig(*ctx);
        proof {
            // The matched terms are closed under the signature the `Context` declares too: the
            // view does not depend on the Skolem constants.
            assert forall|x: nat| #![trigger subst_map(*s)[x]]
                subst_map(*s).contains_key(x) implies closed(view(csig, subst_map(*s)[x])) by {
                lemma_view_dt(vsig, csig, subst_map(*s)[x]);
            }
        }
        let (m, is_exists) = match term_repr(q) {
            ATerm::Forall(_, m) => (m, false),
            ATerm::Exists(_, m) => (m, true),
            _ => {
                proof {
                    assert(false);
                }
                (q, false)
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
        }
        let term = term_subst(ctx, &body, s);
        proof {
            // Move the substitution's postcondition to the viewing signature.
            lemma_view_dt(csig, vsig, body);
            lemma_view_dt(csig, vsig, term);
            lemma_subst_view_dt(csig, vsig, *s);
            let rho0 = choose|rho: Map<Sym, Sym>| #[trigger] subst_result(csig, body, *s, term, rho);
            assert(subst_result(vsig, body, *s, term, rho0));
        }
        let ghost rho = choose|rho: Map<Sym, Sym>| #[trigger] subst_result(vsig, body, *s, term, rho);
        Instance {
            quant: term_clone(q),
            term,
            is_exists,
            vsig: Ghost(vsig),
            sigma: Ghost(subst_view(vsig, *s)),
            rho: Ghost(rho),
        }
    }
}

/// An instance, read under a signature that extends the one it was built under. Views do not
/// change when the signature grows by Skolem constants (`lemma_view_dt`), and well-sortedness is
/// preserved by any extension, so everything the instance clause needs still holds. This is what
/// lets a Skolemization come between the matching round that built the instance and the point
/// where its clauses are materialized.
proof fn lemma_inst_extend(inst: &Instance, vsig2: Sig)
    requires
        inst.wf(),
        sig_extends(inst.vsig(), vsig2),
    ensures
        view(vsig2, inst.quant) == view(inst.vsig(), inst.quant),
        view(vsig2, qbody(inst.quant)) == view(inst.vsig(), qbody(inst.quant)),
        view(vsig2, inst.term) == view(inst.vsig(), inst.term),
        qvars(vsig2, inst.quant) == qvars(inst.vsig(), inst.quant),
        wf_formula(vsig2, view(vsig2, inst.quant)),
        inst_ok(vsig2, qvars(vsig2, inst.quant), view(vsig2, qbody(inst.quant)), inst.sigma@),
{
    let vsig = inst.vsig@;
    let q = inst.quant;
    lemma_view_dt(vsig, vsig2, q);
    lemma_view_dt(vsig, vsig2, qbody(q));
    lemma_view_dt(vsig, vsig2, inst.term);
    match repr_of(q) {
        ATerm::Forall(vbs, _) => {
            lemma_binders_view_dt(vsig, vsig2, vbs@);
        },
        ATerm::Exists(vbs, _) => {
            lemma_binders_view_dt(vsig, vsig2, vbs@);
        },
        _ => {},
    }
    lemma_sort_of_extends(vsig, vsig2, Map::empty(), view(vsig, q));
    let vars = qvars(vsig, q);
    assert forall|i: int|
        #![trigger vars[i]]
        0 <= i < vars.len() && inst.sigma@.contains_key(vars[i].0) implies well_sorted(
        vsig2,
        Map::empty(),
        inst.sigma@[vars[i].0],
        vars[i].1,
    ) by {
        lemma_sort_of_extends(vsig, vsig2, Map::empty(), inst.sigma@[vars[i].0]);
    }
}

/// The NNF of an instance (or of its negation), for the side constraints. Only
/// [`instance_clauses`] builds one, so `wf()` holds of every value.
// The ghost field is erased by `cargo build`.
#[allow(dead_code)]
pub struct InstanceTerms {
    t: Term,
    nnf: Term,
    vsig: Ghost<Sig>,
}

impl InstanceTerms {
    pub closed spec fn wf(&self) -> bool {
        &&& fwf(self.vsig@, self.nnf)
        &&& wf_sig(self.vsig@)
    }

    pub closed spec fn vsig(&self) -> Sig {
        self.vsig@
    }

    /// The instance (or its negation, for `exists`), for proof output and debugging.
    pub fn t(&self) -> &Term {
        &self.t
    }

    /// Its NNF.
    pub fn nnf(&self) -> &Term {
        &self.nnf
    }
}

/// The literals of an instance, for proof output.
pub struct InstanceLits {
    /// The literal of the quantifier, negated for `exists` (the guard is its negation).
    pub quantifier: i32,
    /// The literal of the NNF of the instance.
    pub nnf: i32,
    /// The literal of the instance itself if it differs from its NNF, else `0`.
    pub subst: i32,
}

/// Materialize instance `inst` into `out`: the Tseitin definitions of the NNF of the instance,
/// then the guarded top clause. `glue` is the solver's glue, which tracks `ss`'s cache (S3); it
/// provides `wf_sig`.
pub fn instance_clauses(glue: &Glue, ss: &mut SolverState, inst: &Instance, out: &mut ClauseBuf) -> (r: (
    InstanceTerms,
    InstanceLits,
))
    requires
        glue.inv(),
        glue.tracks(&ss_cache(*old(ss))),
        crate::verified::side::ss_ok(*old(ss)),
        inst.wf(),
        sig_extends(inst.vsig(), ss_cache(*old(ss)).vsig()),
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
        old(out).hyps() == Seq::<STerm>::empty(),
    ensures
        ss_grows(*old(ss), *final(ss)),
        crate::verified::side::ss_ok(*final(ss)),
        final(out).wf(),
        final(out).tracks(&ss_cache(*final(ss))),
        final(out).extends(old(out)),
        final(out).proved_from(old(out).view().len() as int),
        r.0.wf(),
        r.0.vsig() == ss_cache(*final(ss)).vsig(),
{
    let _ = glue;
    let ghost s0 = *ss;
    let ghost vsig = ss_cache(s0).vsig();
    let ghost sig = ss_cache(s0).sig();
    let ghost q = inst.quant;
    let ghost vars = qvars(vsig, q);
    let ghost b = view(vsig, qbody(q));
    let ghost o0 = *out;
    proof {
        glue.lemma_wf_sig();
        ss_cache(s0).lemma_vsig_extends();
        ss_cache(s0).lemma_grows_refl();
        lemma_inst_extend(inst, vsig);
        lemma_view_quant(vsig, q);
        // The instance is a well-sorted formula.
        lemma_instance_sort(vsig, vars, b, inst.sigma@, inst.rho@);
        assert(wf_formula(vsig, view(vsig, inst.term)));
    }
    let (ctx, cache) = ss_parts(ss);
    let t = if inst.is_exists {
        mk_not(ctx, term_clone(&inst.term))
    } else {
        term_clone(&inst.term)
    };
    proof {
        if inst.is_exists {
            lemma_view_not(vsig, t, inst.term);
        }
        assert(fwf(vsig, t));
    }
    let n = nnf(ctx, cache, &t, true);
    let ghost s1 = *ss;
    proof {
        assert(ss_cache(s0).grows_to(&ss_cache(s1)));
    }
    ss_insert_predecessor(ss, &n, true);
    let ghost s2 = *ss;
    proof {
        ss_cache(s0).lemma_grows_trans(&ss_cache(s1), &ss_cache(s2));
        lemma_lits_extend_trans(o0.lits(), ss_cache(s0).lits(), ss_cache(s2).lits());
    }
    let (ctx, cache) = ss_parts(ss);
    // `cnf_tseitin` of the NNF: the NNF again (a cache hit), then its Tseitin definitions.
    let n2 = nnf(ctx, cache, &n, true);
    proof {
        lemma_sort_of_extends(vsig, sig, Map::empty(), view(vsig, n2));
    }
    let ghost c3 = *cache;
    let _ = tseitin(ctx, cache, &n2, out);
    let ghost c3b = *cache;
    let ghost o1 = *out;
    proof {
        lemma_sort_of_extends(vsig, sig, Map::empty(), view(vsig, t));
    }
    let subst_lit = if term_uid(&t) != term_uid(&n) {
        match cache.lookup(&t) {
            Some(l) => l,
            None => cache.new_var_for_term(&t),
        }
    } else {
        0
    };
    let nnf_lit = match cache.lookup(&n) {
        Some(l) => l,
        None => no_literal_for("NNF of an instance"),
    };
    let ql = match cache.lookup(&inst.quant) {
        Some(l) => l,
        None => no_literal_for("quantifier of an instance"),
    };
    let ghost c4 = *cache;
    proof {
        assert(lits_extend(c3b.lits(), c4.lits()));
        assert(out.tracks(&c4)) by {
            lemma_lits_extend_trans(out.lits(), c3b.lits(), c4.lits());
        }
        c4.lemma_mapped_lit_ok(ql as int);
    }
    let qdl = if inst.is_exists {
        -ql
    } else {
        ql
    };
    let c = vec![-qdl, nnf_lit];
    proof {
        let lq = ql as int;
        let lv = nnf_lit as int;
        let psi = view(vsig, n);
        assert forall|I: Interp| #![trigger holds(vsig.dt, I, psi)] wf_interp(vsig, I) implies holds(
            vsig.dt,
            I,
            psi,
        ) == (holds(vsig.dt, I, subst(b, inst.sigma@, inst.rho@)) != inst.is_exists) by {
            assert(holds(vsig.dt, I, psi) == holds(vsig.dt, I, view(vsig, t)));
        }
        lemma_instance_clause(
            vsig,
            sig,
            c4.lits(),
            inst.is_exists,
            vars,
            b,
            inst.sigma@,
            inst.rho@,
            lq,
            lv,
            psi,
        );
        assert(clause_of(c@) =~= seq![if inst.is_exists { lq } else { -lq }, lv]);
    }
    out.push_valid(cache, c);
    proof {
        c3.lemma_grows_trans(&c3b, &c4);
        ss_cache(s2).lemma_grows_trans(&c3, &c4);
        ss_cache(s0).lemma_grows_trans(&ss_cache(s2), &c4);
        // The Tseitin definitions, then the guard: all proved.
        assert forall|j: int| #![trigger out.proved()[j]]
            o0.view().len() <= j < out.proved().len() implies out.proved()[j] by {
            if j < o1.proved().len() {
                assert(o1.proved()[j]);
            }
        }
    }
    let terms = InstanceTerms { t, nnf: n, vsig: Ghost(vsig) };
    (terms, InstanceLits { quantifier: qdl, nnf: nnf_lit, subst: subst_lit })
}

/// The side constraints of the NNF of an instance (`check_for_function_bool`, from a
/// quantifier), into `out`.
pub fn instance_side(ss: &mut SolverState, terms: &InstanceTerms, lazy_dt: bool, out: &mut ClauseBuf)
    requires
        crate::verified::side::ss_ok(*old(ss)),
        lazy_dt,
        terms.wf(),
        terms.vsig() == ss_cache(*old(ss)).vsig(),
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        crate::verified::side::side_post(*old(ss), *final(ss), *old(out), *final(out)),
{
    crate::verified::side::side_constraints(ss, &terms.nnf, true, false, lazy_dt, out);
}

} // verus!
