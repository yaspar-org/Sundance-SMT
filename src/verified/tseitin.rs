// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified Tseitin encoding.
//!
//! [`tseitin`] is Sundance's `cnf_nnf_tseitin` (formerly in `cnf.rs`), moved into `verus!`. Every
//! variable it allocates stands for the subformula itself (`CNFCache::new_var`), so each
//! definitional clause is *valid* (`sundance_spec::tseitin`), and the returned literal stands for
//! the input formula. The clauses go into a [`ClauseBuf`] as proved clauses.
//!
//! [`cnf_valid`] adds the top-level unit for a formula that is valid (an axiom), and
//! `Glue::encode_input` adds it for an input assertion (entailed).
//!
//! The encoding, the order of variables and the order of clauses are unchanged.

use crate::verified::clause_buf::ClauseBuf;
#[cfg(verus_only)]
use crate::verified::clause_queue::clause_of;
#[cfg(verus_only)]
use crate::verified::nnf::*;
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::{cnf_cache::CNFCache, yaspar_spec::*};
#[cfg(verus_only)]
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::denote::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
#[cfg(verus_only)]
use sundance_spec::syntax::Sig;
use sundance_spec::syntax::Term as STerm;
#[cfg(verus_only)]
use sundance_spec::syntax::sig_extends;
#[cfg(verus_only)]
use sundance_spec::tseitin::*;
#[cfg(verus_only)]
use sundance_spec::typing::*;
use vstd::prelude::*;
use yaspar_ir::ast::{Context, Term};

verus! {

/// The negation of a literal that stands for something (it is not `i32::MIN`).
fn neg(cache: &CNFCache, l: i32, phi: Ghost<STerm>) -> (r: i32)
    requires
        cache.inv(),
        lit_denotes(cache.sig(), cache.lits(), l as int, phi@),
    ensures
        r as int == -(l as int),
{
    let _ = (cache, phi);
    proof {
        cache.lemma_lit_ok(l as int, phi@);
    }
    -l
}

/// What `tseitin` guarantees about the cache and the buffer.
pub open spec fn tseitin_post(
    old_cache: CNFCache,
    new_cache: CNFCache,
    old_out: ClauseBuf,
    new_out: ClauseBuf,
) -> bool {
    &&& old_cache.grows_to(&new_cache)
    &&& new_out.wf()
    &&& new_out.tracks(&new_cache)
    &&& new_out.extends(&old_out)
    &&& new_out.proved_from(old_out.view().len() as int)
}

/// The Tseitin encoding of the formula `t` (in NNF, or any Boolean formula: connectives other
/// than `and`, `or`, `not` are atoms). Returns the literal of `t`; the definitional clauses are
/// appended to `out`.
#[verifier::exec_allows_no_decreases_clause]
pub fn tseitin(ctx: &mut Context, cache: &mut CNFCache, t: &Term, out: &mut ClauseBuf) -> (v: i32)
    requires
        old(cache).inv(),
        wf_formula(old(cache).sig(), view(old(cache).vsig(), *t)),
        old(out).wf(),
        old(out).tracks(old(cache)),
    ensures
        tseitin_post(*old(cache), *final(cache), *old(out), *final(out)),
        ctx_frame(*old(ctx), *final(ctx)),
        final(cache).denotes(v as int, *t),
{
    let ghost sig = cache.sig();
    let ghost vsig = cache.vsig();
    proof {
        cache.lemma_grows_refl();
    }
    // Cache lookup
    if let Some(i) = cache.lookup(t) {
        return i;
    }
    let v = match term_repr(t) {
        ATerm::Constant(c, _) => match const_bool(c) {
            Some(b) => {
                let v = cache.new_var(t);
                if !b {
                    // the CNF of false is the negation of the false literal
                    proof {
                        lemma_view_bool_const(vsig, *t, b);
                        lemma_tseitin_false(sig, cache.lits(), v as int);
                    }
                    let nv = neg(cache, v, Ghost(view(vsig, *t)));
                    let cl = vec![nv];
                    proof {
                        assert(clause_of(cl@) =~= seq![-(v as int)]);
                    }
                    out.push_valid(cache, cl);
                }
                v
            },
            None => cache.new_var(t),
        },
        ATerm::And(ts) => {
            if ts.len() == 0 {
                let tr = mk_bool(ctx, true);
                proof {
                    lemma_view_bool_const(vsig, tr, true);
                }
                let v = tseitin(ctx, cache, &tr, out);
                proof {
                    assert(ts@ =~= Seq::<Term>::empty());
                    lemma_view_andor(vsig, *t, ts@, true);
                    assert(view_all(vsig, ts@) =~= Seq::<STerm>::empty());
                    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(vsig, *t))]
                        wf_interp(sig, I) implies holds(sig.dt, I, view(vsig, *t)) == holds(sig.dt, I, view(vsig, tr)) by {
                        lemma_holds_andor(sig.dt, I, Seq::empty(), true);
                    }
                    lemma_denotes_equiv(sig, cache.lits(), v as int, view(vsig, tr), view(vsig, *t));
                }
                v
            } else {
                tseitin_andor(ctx, cache, t, ts, out, true)
            }
        },
        ATerm::Or(ts) => {
            if ts.len() == 0 {
                let f = mk_bool(ctx, false);
                proof {
                    lemma_view_bool_const(vsig, f, false);
                }
                let v = tseitin(ctx, cache, &f, out);
                proof {
                    assert(ts@ =~= Seq::<Term>::empty());
                    lemma_view_andor(vsig, *t, ts@, false);
                    assert(view_all(vsig, ts@) =~= Seq::<STerm>::empty());
                    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(vsig, *t))]
                        wf_interp(sig, I) implies holds(sig.dt, I, view(vsig, *t)) == holds(sig.dt, I, view(vsig, f)) by {
                        lemma_holds_andor(sig.dt, I, Seq::empty(), false);
                    }
                    lemma_denotes_equiv(sig, cache.lits(), v as int, view(vsig, f), view(vsig, *t));
                }
                v
            } else {
                tseitin_andor(ctx, cache, t, ts, out, false)
            }
        },
        ATerm::Not(a) => {
            proof {
                lemma_view_not(vsig, *t, *a);
            }
            let l = tseitin(ctx, cache, a, out);
            proof {
                lemma_denotes_not(sig, cache.lits(), l as int, view(vsig, *a));
            }
            neg(cache, l, Ghost(view(vsig, *a)))
        },
        _ => cache.new_var(t),
    };
    let ghost c1 = *cache;
    cache.insert(t, v);
    proof {
        old(cache).lemma_grows_trans(&c1, &*cache);
    }
    v
}

/// `(and ts)` / `(or ts)` with at least one argument: a fresh variable for the term, the
/// arguments' literals, and the definitional clauses.
#[verifier::exec_allows_no_decreases_clause]
fn tseitin_andor(
    ctx: &mut Context,
    cache: &mut CNFCache,
    t: &Term,
    ts: &Vec<Term>,
    out: &mut ClauseBuf,
    is_and: bool,
) -> (v: i32)
    requires
        old(cache).inv(),
        wf_formula(old(cache).sig(), view(old(cache).vsig(), *t)),
        is_andor(*t, ts@, is_and),
        ts@.len() > 0,
        old(out).wf(),
        old(out).tracks(old(cache)),
    ensures
        tseitin_post(*old(cache), *final(cache), *old(out), *final(out)),
        ctx_frame(*old(ctx), *final(ctx)),
        final(cache).denotes(v as int, *t),
{
    let ghost sig = cache.sig();
    let ghost vsig = cache.vsig();
    let ghost phis = view_all(vsig, ts@);
    proof {
        lemma_view_andor(vsig, *t, ts@, is_and);
        lemma_wf_andor(sig, phis, is_and);
    }
    let nv = cache.new_var(t);
    let mut vs: Vec<i32> = Vec::new();
    let mut k: usize = 0;
    while k < ts.len()
        invariant
            k <= ts.len(),
            vs@.len() == k,
            ts@.len() > 0,
            phis == view_all(vsig, ts@),
            forall|j: int| 0 <= j < ts@.len() ==> #[trigger] wf_formula(sig, phis[j]),
            old(cache).grows_to(&*cache),
            sig == old(cache).sig(),
            vsig == old(cache).vsig(),
            ctx_frame(*old(ctx), *ctx),
            cache.denotes(nv as int, *t),
            view(vsig, *t) == mk_andor(phis, is_and),
            forall|j: int| 0 <= j < k ==> lit_denotes(sig, cache.lits(), #[trigger] vs@[j] as int, phis[j]),
            out.wf(),
            out.tracks(&*cache),
            out.extends(old(out)),
            out.proved_from(old(out).view().len() as int),
        decreases ts.len() - k,
    {
        let ghost lits0 = cache.lits();
        let ghost out0 = *out;
        assert(wf_formula(sig, phis[k as int]));
        let ghost c0 = *cache;
        let l = tseitin(ctx, cache, &ts[k], out);
        proof {
            old(cache).lemma_grows_trans(&c0, &*cache);
            assert forall|j: int| #![trigger out.proved()[j]] old(out).view().len() <= j < out.proved().len() implies out.proved()[j] by {
                if j < out0.proved().len() {
                    assert(out0.proved()[j]);
                }
            }
            lemma_lits_extend_trans(old(cache).lits(), lits0, cache.lits());
            assert forall|j: int| 0 <= j < k implies lit_denotes(sig, cache.lits(), #[trigger] vs@[j] as int, phis[j]) by {
                lemma_denotes_extend(sig, sig, lits0, cache.lits(), vs@[j] as int, phis[j]);
            }
            lemma_denotes_extend(sig, sig, lits0, cache.lits(), nv as int, view(vsig, *t));
            assert(out.extends(old(out)));
        }
        vs.push(l);
        k = k + 1;
    }
    let ghost ls = vs@.map_values(|x: i32| x as int);
    proof {
        assert(all_denote(sig, cache.lits(), ls, phis)) by {
            assert forall|j: int| 0 <= j < ls.len() implies lit_denotes(sig, cache.lits(), #[trigger] ls[j], phis[j]) by {
                assert(ls[j] == vs@[j] as int);
            }
        }
    }
    if is_and {
        // Forward direction: x -> (a1 ∧ a2 ∧ ... ∧ an)
        let mut i: usize = 0;
        while i < vs.len()
            invariant
                i <= vs@.len(),
                ls == vs@.map_values(|x: i32| x as int),
                all_denote(sig, cache.lits(), ls, phis),
                cache.denotes(nv as int, *t),
                view(vsig, *t) == mk_andor(phis, is_and),
                is_and,
                cache.inv(),
                cache.sig() == sig,
                cache.vsig() == vsig,
                out.wf(),
                out.tracks(&*cache),
                out.extends(old(out)),
                out.proved_from(old(out).view().len() as int),
            decreases vs.len() - i,
        {
            let nn = neg(cache, nv, Ghost(view(vsig, *t)));
            let cl = vec![vs[i], nn];
            proof {
                lemma_tseitin_and_fwd(sig, cache.lits(), nv as int, ls, phis, i as int);
                assert(clause_of(cl@) =~= seq![ls[i as int], -(nv as int)]);
            }
            out.push_valid(cache, cl);
            i = i + 1;
        }
        // Backward direction: (a1 ∧ a2 ∧ ... ∧ an) -> x
        let mut nvs: Vec<i32> = Vec::new();
        let mut i: usize = 0;
        while i < vs.len()
            invariant
                i <= vs@.len(),
                nvs@.len() == i,
                ls == vs@.map_values(|x: i32| x as int),
                all_denote(sig, cache.lits(), ls, phis),
                cache.inv(),
                cache.sig() == sig,
                forall|j: int| 0 <= j < i ==> #[trigger] nvs@[j] as int == -ls[j],
            decreases vs.len() - i,
        {
            assert(ls[i as int] == vs@[i as int] as int);
            assert(lit_denotes(sig, cache.lits(), ls[i as int], phis[i as int]));
            let x = neg(cache, vs[i], Ghost(phis[i as int]));
            nvs.push(x);
            i = i + 1;
        }
        nvs.push(nv);
        proof {
            let c = clause_of(nvs@);
            assert forall|j: int| 0 <= j < ls.len() implies #[trigger] c[j] == -ls[j] by {}
            assert(neg_all_then(c, ls, nv as int));
            lemma_tseitin_and_bwd(sig, cache.lits(), nv as int, ls, phis, c);
        }
        out.push_valid(cache, nvs);
    } else {
        // Forward direction: x -> (a1 ∨ a2 ∨ ... ∨ an)
        let mut fwd: Vec<i32> = Vec::new();
        let mut i: usize = 0;
        while i < vs.len()
            invariant
                i <= vs@.len(),
                fwd@.len() == i,
                forall|j: int| 0 <= j < i ==> #[trigger] fwd@[j] == vs@[j],
            decreases vs.len() - i,
        {
            fwd.push(vs[i]);
            i = i + 1;
        }
        let nn = neg(cache, nv, Ghost(view(vsig, *t)));
        fwd.push(nn);
        proof {
            let c = clause_of(fwd@);
            assert forall|j: int| 0 <= j < ls.len() implies #[trigger] c[j] == ls[j] by {}
            assert(all_then(c, ls, -(nv as int)));
            lemma_tseitin_or_fwd(sig, cache.lits(), nv as int, ls, phis, c);
        }
        out.push_valid(cache, fwd);
        // Backward direction: (a1 ∨ a2 ∨ ... ∨ an) -> x
        let mut i: usize = 0;
        while i < vs.len()
            invariant
                i <= vs@.len(),
                ls == vs@.map_values(|x: i32| x as int),
                all_denote(sig, cache.lits(), ls, phis),
                cache.denotes(nv as int, *t),
                view(vsig, *t) == mk_andor(phis, is_and),
                !is_and,
                cache.inv(),
                cache.sig() == sig,
                cache.vsig() == vsig,
                out.wf(),
                out.tracks(&*cache),
                out.extends(old(out)),
                out.proved_from(old(out).view().len() as int),
            decreases vs.len() - i,
        {
            assert(ls[i as int] == vs@[i as int] as int);
            assert(lit_denotes(sig, cache.lits(), ls[i as int], phis[i as int]));
            let nl = neg(cache, vs[i], Ghost(phis[i as int]));
            let cl = vec![nl, nv];
            proof {
                lemma_tseitin_or_bwd(sig, cache.lits(), nv as int, ls, phis, i as int);
                assert(clause_of(cl@) =~= seq![-ls[i as int], nv as int]);
            }
            out.push_valid(cache, cl);
            i = i + 1;
        }
    }
    nv
}

/// The CNF of a formula that holds in every well-formed interpretation (an axiom): its Tseitin
/// clauses and the top-level unit, all proved. This is `cnf_tseitin` (NNF, then Tseitin, then the
/// unit) for axioms.
pub fn cnf_valid(ctx: &mut Context, cache: &mut CNFCache, t: &Term, out: &mut ClauseBuf)
    requires
        old(cache).inv(),
        sig_extends(ctx_sig(*old(ctx)), old(cache).vsig()),
        fwf(old(cache).vsig(), *t),
        forall|I: Interp| #![trigger holds(old(cache).vsig().dt, I, view(old(cache).vsig(), *t))]
            wf_interp(old(cache).vsig(), I) ==> holds(old(cache).vsig().dt, I, view(old(cache).vsig(), *t)),
        old(out).wf(),
        old(out).tracks(old(cache)),
    ensures
        tseitin_post(*old(cache), *final(cache), *old(out), *final(out)),
        ctx_frame(*old(ctx), *final(ctx)),
{
    let ghost vsig = cache.vsig();
    let ghost sig = cache.sig();
    proof {
        cache.lemma_vsig_extends();
    }
    let n = crate::verified::nnf::nnf(ctx, cache, t, true);
    proof {
        lemma_sort_of_extends(vsig, sig, Map::empty(), view(vsig, n));
    }
    let v = tseitin(ctx, cache, &n, out);
    proof {
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(vsig, n))] wf_interp(sig, I) implies holds(
            sig.dt,
            I,
            view(vsig, n),
        ) by {
            lemma_wf_interp_mono(vsig, sig, I);
            assert(holds(vsig.dt, I, view(vsig, n)) == (holds(vsig.dt, I, view(vsig, *t)) == true));
        }
        lemma_unit_valid(sig, cache.lits(), v as int, view(vsig, n));
    }
    let cl = vec![v];
    proof {
        assert(clause_of(cl@) =~= seq![v as int]);
    }
    out.push_valid(cache, cl);
}

} // verus!
