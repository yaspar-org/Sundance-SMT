// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified lazy datatype lemmas, which the propagator adds during the search.
//!
//! * [`tester_exclusion`] (formerly `learn_or_not_term_tester_term`): when `((_ is C_j) x)` is
//!   assigned true while `x` is already known to be built by `C_i` (`i ≠ j`), the CNF of
//!   `(or (not ((_ is C_i) x)) (not ((_ is C_j) x)))`.
//! * [`ctor_selector_axiom`] (formerly `learn_ctor_selector_clauses`, under `--lazy-dt`): when
//!   `((_ is C) x)` is assigned true for the first time, the CNF of
//!   `(=> ((_ is C) x) (= x (C (sel_1 x) ... (sel_m x))))`, after the side constraints of the
//!   equation (`side::side_constraints`).
//! * [`deferred_split`] (formerly the body of `generate_deferred_tester_clauses`): the tester
//!   split of a term of a recursive datatype, deferred to the final check
//!   (`dt_axioms::exactly_one_tester`).
//!
//! Each axiom is a valid formula over finite constructor trees (a value is built by exactly one
//! constructor, and the selectors of its constructor return its fields), so every clause is
//! proved. The terms are read back from the tester literal (or the term table) and checked for
//! the shape the axiom needs; a term without it gets no clause. The constructor, tester and
//! selector names come from the declaration of the term's sort (`ss_datatype_dec`, T-S3).
//!
//! Call-site obligation (S13): the tester term, or the stored term of the uid, is a closed term
//! of the fragment, like every term the solver stores (the argument of S10).
//!
//! The term allocations, registrations, clauses and their order are unchanged.

use crate::solver_state::SolverState;
use crate::solver_types::TermOption;
use crate::verified::clause_buf::ClauseBuf;
use crate::verified::dt_axioms::{
    axiom_cnf_raw, exactly_one_tester, find_ctor, mk_tester, one_term, tester_parts,
};
#[cfg(verus_only)]
use crate::verified::dt_axioms::{
    built_by, dt_ctx, is_sel_app, is_tester_of, lemma_decl_syms, lemma_frame_post,
    lemma_ident_plain, lemma_tester,
};
use crate::verified::glue::Glue;
use crate::verified::nnf::nnf;
#[cfg(verus_only)]
use crate::verified::nnf::*;
use crate::verified::side::{axiom_cnf, side_constraints};
#[cfg(verus_only)]
use crate::verified::side::{
    lemma_args_closed, lemma_implies1, lemma_side_post_refl, lemma_side_post_trans,
    lemma_tracks_grow, side_post, ss_ok, valid_formula,
};
use crate::verified::solver_state_spec::*;
use crate::verified::tseitin::tseitin;
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::yaspar_spec::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
#[cfg(verus_only)]
use sundance_spec::syntax::{DtFun, Sig, Sort as SSort, Sym, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::tseitin::*;
#[cfg(verus_only)]
use sundance_spec::typing::*;
use vstd::prelude::*;
use yaspar_ir::ast::Sort as YSort;
use yaspar_ir::ast::alg;
use yaspar_ir::ast::{DatatypeDec, Str, Term};

verus! {

broadcast use {axiom_depth, axiom_uid_injective};

// ---------------------------------------------------------------------------
// Shapes
// ---------------------------------------------------------------------------

/// `r` is the constructor application `(c a_1 ... a_m)`, or the constant `c` if `m = 0`
/// (unindexed; the `as` annotation, which the view ignores, is free).
pub open spec fn is_ctor_app(r: Term, c: Str, args: Seq<Term>) -> bool {
    if args.len() == 0 {
        repr_of(r) matches ATerm::Global(f, _) && f.0.symbol == c && f.0.indices@.len() == 0
    } else {
        repr_of(r) matches ATerm::App(f, a, _) && f.0.symbol == c && f.0.indices@.len() == 0 && a@
            == args
    }
}

/// The stored term of uid `u`, if any, is a closed term of the fragment (S13).
pub open spec fn stored_closed(ss: SolverState, u: u64) -> bool {
    ss_terms(ss).term_at(u) matches Some(t) ==> closed_term(ss_cache(ss).vsig(), t)
}

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

/// `(or a b)` with two arguments.
proof fn lemma_or2(sig: Sig, r: Term, a: Term, b: Term)
    requires
        is_andor(r, seq![a, b], false),
    ensures
        in_fragment(r) == (in_fragment(a) && in_fragment(b)),
        wf_formula(sig, view(sig, r)) == (wf_formula(sig, view(sig, a)) && wf_formula(sig, view(sig, b))),
        forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))]
            holds(sig.dt, I, view(sig, r)) == (holds(sig.dt, I, view(sig, a)) || holds(sig.dt, I, view(sig, b))),
{
    lemma_view_andor(sig, r, seq![a, b], false);
    let vs = seq![view(sig, a), view(sig, b)];
    assert(view_all(sig, seq![a, b]) =~= vs);
    lemma_wf_andor(sig, vs, false);
    if in_fragment(a) && in_fragment(b) {
        let ss_ = seq![a, b];
        assert forall|i: int| 0 <= i < ss_.len() implies #[trigger] in_fragment(ss_[i]) by {}
    }
    if in_fragment(r) {
        assert(in_fragment(seq![a, b][0]));
        assert(in_fragment(seq![a, b][1]));
    }
    if wf_formula(sig, view(sig, a)) && wf_formula(sig, view(sig, b)) {
        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] wf_formula(sig, vs[i]) by {}
    }
    if wf_formula(sig, view(sig, r)) {
        assert(wf_formula(sig, vs[0]));
        assert(wf_formula(sig, vs[1]));
    }
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))]
        holds(sig.dt, I, view(sig, r)) == (holds(sig.dt, I, view(sig, a)) || holds(sig.dt, I, view(sig, b))) by {
        lemma_holds_andor(sig.dt, I, vs, false);
        if holds(sig.dt, I, view(sig, a)) {
            assert(holds(sig.dt, I, vs[0]));
        }
        if holds(sig.dt, I, view(sig, b)) {
            assert(holds(sig.dt, I, vs[1]));
        }
    }
}

/// **Tester exclusion.** `(or (not ((_ is C_i) x)) (not ((_ is C_j) x)))`, for `i ≠ j`, is a valid
/// formula: a value is built by one constructor.
proof fn lemma_exclusion(
    sig: Sig,
    x: Term,
    d: Sym,
    dec: DatatypeDec,
    i: int,
    j: int,
    ti: Term,
    tj: Term,
    ni: Term,
    nj: Term,
    r: Term,
)
    requires
        dt_ctx(sig, x, d, dec),
        0 <= i < dec.constructors@.len(),
        0 <= j < dec.constructors@.len(),
        i != j,
        is_tester_of(ti, x, dec.constructors@[i].ctor),
        is_tester_of(tj, x, dec.constructors@[j].ctor),
        repr_of(ni) == ATerm::Not(ti),
        repr_of(nj) == ATerm::Not(tj),
        is_andor(r, seq![ni, nj], false),
    ensures
        fwf(sig, r),
        valid_formula(sig, view(sig, r)),
{
    lemma_tester(sig, x, d, dec, i, ti);
    lemma_tester(sig, x, d, dec, j, tj);
    lemma_view_not(sig, ni, ti);
    lemma_view_not(sig, nj, tj);
    lemma_or2(sig, r, ni, nj);
    assert(fwf(sig, r));
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))] wf_interp(sig, I) implies holds(
        sig.dt,
        I,
        view(sig, r),
    ) by {
        let v = eval(sig.dt, I, Map::empty(), view(sig, x));
        assert(holds(sig.dt, I, view(sig, ti)) == built_by(v, d, i));
        assert(holds(sig.dt, I, view(sig, tj)) == built_by(v, d, j));
        assert(holds(sig.dt, I, view(sig, ni)) == !holds(sig.dt, I, view(sig, ti)));
        assert(holds(sig.dt, I, view(sig, nj)) == !holds(sig.dt, I, view(sig, tj)));
    }
}

/// The view of the selector application `(sel_j x)` of field `j` of constructor `k`: a term of
/// the field's sort, whose value is the selector's on the value of `x`.
proof fn lemma_sel_view(sig: Sig, x: Term, d: Sym, dec: DatatypeDec, k: int, j: int, s: Term)
    requires
        dt_ctx(sig, x, d, dec),
        0 <= k < dec.constructors@.len(),
        0 <= j < dec.constructors@[k].args@.len(),
        is_sel_app(s, x, dec.constructors@[k].args@[j].0),
    ensures
        ({
            let sel = Sym::Id(str_chars(dec.constructors@[k].args@[j].0), seq![]);
            &&& view(sig, s) == STerm::App(sel, seq![view(sig, x)])
            &&& sig.dt.funs.contains_key(sel)
            &&& sig.dt.funs[sel] == (DtFun::Sel { dt: d, ctor: k as nat, field: j as nat })
        }),
        in_fragment(s),
        j < sig.dt.dts[d][k].fields.len(),
        sort_of(sig, Map::empty(), view(sig, s)) == Some(sig.dt.dts[d][k].fields[j]),
{
    lemma_decl_syms(sig, d, dec, k);
    let sel = Sym::Id(str_chars(dec.constructors@[k].args@[j].0), seq![]);
    let vx = view(sig, x);
    let g = crate::verified::dt_axioms::head_qid(repr_of(s));
    lemma_ident_plain(g.0);
    assert(qid_arith(g) is None);
    assert(children(repr_of(s)) == seq![x]);
    lemma_view_args(sig, s, seq![x]);
    let vs = seq![vx];
    assert(view_all(sig, seq![x]) =~= vs);
    assert(view(sig, s) == STerm::App(sel, vs));
    assert(in_fragment(seq![x][0]));
    lemma_sort_seq_index(sig, Map::empty(), vs, 1);
    let os = sort_seq(sig, Map::empty(), vs, 1);
    assert(sorts_are(os, seq![SSort::Datatype(d)]));
    assert(sig.dt.dts[d][k].selectors.len() == sig.dt.dts[d][k].fields.len());
}

/// **The constructor-selector axiom.** `((_ is C_k) x)` implies `(= x (C_k (sel_1 x) ...
/// (sel_m x)))`: a value built by `C_k` is `C_k` of its fields, and `sel_j` returns field `j` of
/// it. Both are formulas.
proof fn lemma_ctor_eq(
    sig: Sig,
    x: Term,
    d: Sym,
    dec: DatatypeDec,
    k: int,
    tester: Term,
    sels: Seq<Term>,
    capp: Term,
    eq: Term,
)
    requires
        dt_ctx(sig, x, d, dec),
        0 <= k < dec.constructors@.len(),
        is_tester_of(tester, x, dec.constructors@[k].ctor),
        sels.len() == dec.constructors@[k].args@.len(),
        forall|j: int| 0 <= j < sels.len() ==> is_sel_app(#[trigger] sels[j], x, dec.constructors@[k].args@[j].0),
        is_ctor_app(capp, dec.constructors@[k].ctor, sels),
        repr_of(eq) == ATerm::Eq(x, capp),
    ensures
        fwf(sig, eq),
        fwf(sig, tester),
        forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, eq))]
            wf_interp(sig, I) && holds(sig.dt, I, view(sig, tester)) ==> holds(sig.dt, I, view(sig, eq)),
{
    lemma_decl_syms(sig, d, dec, k);
    lemma_tester(sig, x, d, dec, k, tester);
    let e = Map::<Sym, Value>::empty();
    let c = dec.constructors@[k];
    let name = Sym::Id(str_chars(c.ctor), seq![]);
    let fields = sig.dt.dts[d][k].fields;
    let m = sels.len();
    let vx = view(sig, x);
    let vsels = view_all(sig, sels);
    assert forall|j: int| 0 <= j < m implies {
        &&& #[trigger] vsels[j] == STerm::App(Sym::Id(str_chars(c.args@[j].0), seq![]), seq![vx])
        &&& sig.dt.funs[Sym::Id(str_chars(c.args@[j].0), seq![])] == (DtFun::Sel {
            dt: d,
            ctor: k as nat,
            field: j as nat,
        })
        &&& sig.dt.funs.contains_key(Sym::Id(str_chars(c.args@[j].0), seq![]))
        &&& in_fragment(sels[j])
        &&& sort_of(sig, Map::empty(), vsels[j]) == Some(fields[j])
    } by {
        lemma_sel_view(sig, x, d, dec, k, j, sels[j]);
    }
    // The view of the constructor application.
    let f = crate::verified::dt_axioms::head_qid(repr_of(capp));
    lemma_ident_plain(f.0);
    if m == 0 {
        assert(vsels =~= Seq::<STerm>::empty());
        assert(view(sig, capp) == STerm::App(name, vsels));
        assert(in_fragment(capp));
    } else {
        assert(qid_arith(f) is None);
        assert forall|j: int| 0 <= j < m implies #[trigger] in_fragment(sels[j]) by {
            assert(vsels[j] == view(sig, sels[j]));
        }
        assert(children(repr_of(capp)) == sels);
        lemma_view_args(sig, capp, sels);
        assert(view(sig, capp) == STerm::App(name, vsels));
        assert(in_fragment(capp));
    }
    let vc = view(sig, capp);
    lemma_sort_seq_index(sig, Map::empty(), vsels, m as int);
    let os = sort_seq(sig, Map::empty(), vsels, m as int);
    assert(sorts_are(os, fields));
    assert(sort_of(sig, Map::empty(), vc) == Some(SSort::Datatype(d)));
    // The equation.
    lemma_view_eq2(sig, eq, x, capp);
    assert(fwf(sig, eq));
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, eq))] wf_interp(sig, I) && holds(
        sig.dt,
        I,
        view(sig, tester),
    ) implies holds(sig.dt, I, view(sig, eq)) by {
        let v = eval(sig.dt, I, e, vx);
        {
            assert(built_by(v, d, k));
            assert(env_sorted(sig.dt, I, e, Map::empty()));
            lemma_eval_has_sort(sig, I, e, Map::empty(), vx, SSort::Datatype(d));
            let fs = v->Ctor_2;
            assert(fs.len() == m);
            lemma_eval_seq_index(sig.dt, I, e, vsels, m as int);
            let vals = eval_seq(sig.dt, I, e, vsels, m as int);
            assert forall|j: int| 0 <= j < m implies #[trigger] vals[j] == fs[j] by {
                let vs1 = seq![vx];
                lemma_eval_seq_index(sig.dt, I, e, vs1, 1);
                assert(eval_seq(sig.dt, I, e, vs1, 1) =~= seq![v]);
            }
            assert(vals =~= fs);
            assert(eval(sig.dt, I, e, vc) == Value::Ctor(d, k as nat, vals));
            assert(eval(sig.dt, I, e, vc) == v);
            assert(holds(sig.dt, I, view(sig, eq)));
        }
    }
}

// ---------------------------------------------------------------------------
// Exec
// ---------------------------------------------------------------------------

/// `(x, c)` if `t` is a tester `((_ is c) x)`; `is` is the symbol `is`.
pub(crate) fn tester_parts_of(t: &Term, is: &Str) -> (r: Option<(Term, Str)>)
    requires
        str_chars(*is) == seq!['i', 's'],
    ensures
        r matches Some(p) ==> is_tester_of(*t, p.0, p.1),
{
    match term_repr(t) {
        ATerm::App(f, args, _) => {
            if args.len() == 1 && f.0.indices.len() == 1 && str_eq(&f.0.symbol, is) {
                match &f.0.indices[0] {
                    alg::Index::Symbol(c) => {
                        proof {
                            assert(f.0.indices@ =~= seq![alg::Index::Symbol(*c)]);
                            assert(args@ =~= seq![args@[0]]);
                        }
                        Some((term_clone(&args[0]), str_clone(c)))
                    },
                    _ => None,
                }
            } else {
                None
            }
        },
        _ => None,
    }
}

/// The sort of the closed term `x`, and its declaration if that sort is a datatype
/// (`ss_datatype_dec`).
pub(crate) fn dt_of(ss: &mut SolverState, x: &Term) -> (r: Option<(YSort, DatatypeDec)>)
    requires
        ss_ok(*old(ss)),
        wf_sig(ss_cache(*old(ss)).vsig()),
        closed_term(ss_cache(*old(ss)).vsig(), *x),
    ensures
        ss_cache(*final(ss)) == ss_cache(*old(ss)),
        ss_terms(*final(ss)) == ss_terms(*old(ss)),
        ctx_sig(ss_ctx(*final(ss))) == ctx_sig(ss_ctx(*old(ss))),
        interned(ss_ctx(*old(ss))).subset_of(interned(ss_ctx(*final(ss)))),
        r matches Some(p) ==> {
            let vsig = ss_cache(*old(ss)).vsig();
            &&& sort_view(vsig, p.0) is Datatype
            &&& dt_ctx(vsig, *x, sort_view(vsig, p.0)->Datatype_0, p.1)
        },
{
    let ghost vsig = ss_cache(*ss).vsig();
    let (ctx, _cache) = ss_parts(ss);
    let sort = term_sort(ctx, x, Ghost(vsig));
    match ss_datatype_dec(ss, &sort) {
        Some(dec) => {
            proof {
                lemma_sort_view_dt(ctx_sig(ss_ctx(*ss)), vsig, sort);
            }
            Some((sort, dec))
        },
        None => None,
    }
}

/// The symbol `is`.
pub(crate) fn is_symbol(ss: &mut SolverState) -> (r: Str)
    ensures
        str_chars(r) == seq!['i', 's'],
        ss_cache(*final(ss)) == ss_cache(*old(ss)),
        ss_terms(*final(ss)) == ss_terms(*old(ss)),
        ctx_sig(ss_ctx(*final(ss))) == ctx_sig(ss_ctx(*old(ss))),
        interned(ss_ctx(*old(ss))).subset_of(interned(ss_ctx(*final(ss)))),
{
    let (ctx, _cache) = ss_parts(ss);
    mk_is_symbol(ctx)
}

/// **Tester exclusion** (formerly `learn_or_not_term_tester_term`): for the tester `t =
/// ((_ is C_j) x)` just assigned true, and the tester `prior = ((_ is C_i) x)` of the constructor
/// `x` is already known to have, the CNF of `(or (not prior) (not t))`. Its NNF is registered
/// (`insert_predecessor`, as from a quantifier). No clause unless both are testers of the same
/// term, of two different constructors of its datatype.
///
/// `glue` is the solver's glue, which tracks `ss`'s cache (S3); it provides `wf_sig`.
/// Call-site obligation (S13): `t` is a closed term of the fragment.
pub fn tester_exclusion(glue: &Glue, ss: &mut SolverState, prior: &Term, t: &Term) -> (r: ClauseBuf)
    requires
        glue.inv(),
        glue.tracks(&ss_cache(*old(ss))),
        ss_ok(*old(ss)),
        closed_term(ss_cache(*old(ss)).vsig(), *t),
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_ok(*final(ss)),
        r.wf(),
        r.tracks(&ss_cache(*final(ss))),
        r.hyps() == Seq::<STerm>::empty(),
        r.proved_from(0),
{
    let _ = glue;
    let ghost s0 = *ss;
    let ghost vsig = ss_cache(s0).vsig();
    proof {
        glue.lemma_wf_sig();
    }
    let out = ClauseBuf::new(ss_cache_ref(ss));
    let ghost o0 = out;
    let mut out = out;
    let is = is_symbol(ss);
    proof {
        lemma_frame_post(s0, *ss, o0);
    }
    let (x, cj) = match tester_parts_of(t, &is) {
        Some(p) => p,
        None => return out,
    };
    let (xi, ci) = match tester_parts_of(prior, &is) {
        Some(p) => p,
        None => return out,
    };
    if term_uid(&xi) != term_uid(&x) {
        return out;
    }
    proof {
        lemma_args_closed(vsig, *t, seq![x]);
        assert(seq![x][0] == x);
    }
    let ghost s1 = *ss;
    let (_sort, dec) = match dt_of(ss, &x) {
        Some(p) => p,
        None => {
            proof {
                lemma_frame_post(s0, *ss, o0);
            }
            return out;
        },
    };
    proof {
        lemma_frame_post(s0, *ss, o0);
    }
    let ghost d = sort_view(vsig, _sort)->Datatype_0;
    let i = match find_ctor(&dec, &ci) {
        Some(i) => i,
        None => return out,
    };
    let j = match find_ctor(&dec, &cj) {
        Some(j) => j,
        None => return out,
    };
    if i == j {
        return out;
    }
    let ghost s2 = *ss;
    let (ctx, _cache) = ss_parts(ss);
    let ni = mk_not(ctx, term_clone(prior));
    let nj = mk_not(ctx, term_clone(t));
    let ghost (gni, gnj) = (ni, nj);
    let ns = vec![ni, nj];
    proof {
        assert(ns@ =~= seq![gni, gnj]);
    }
    let ax = mk_or(ctx, ns);
    proof {
        lemma_exclusion(vsig, x, d, dec, i as int, j as int, *prior, *t, gni, gnj, ax);
        lemma_frame_post(s2, *ss, o0);
        lemma_side_post_trans(s0, s2, *ss, o0, o0, o0);
    }
    let ghost s3 = *ss;
    axiom_cnf(ss, &ax, true, &mut out);
    proof {
        lemma_side_post_trans(s0, s3, *ss, o0, o0, out);
    }
    out
}

/// **The lazy constructor-selector axiom** (formerly `learn_ctor_selector_clauses` under
/// `--lazy-dt`): for the tester `t = ((_ is C) x)` just assigned true, with `C` a constructor of
/// `x`'s datatype with selectors `sel_1, ..., sel_m`, the side constraints of the NNF of
/// `(= x (C (sel_1 x) ... (sel_m x)))` (registered as from a quantifier), then the CNF of
/// `(=> ((_ is C) x) (= x (C (sel_1 x) ... (sel_m x))))`. The selector applications at the
/// recursive positions become `x`'s children for the occurs check. No clause unless `t` is a
/// tester of a constructor of its argument's datatype.
///
/// `glue` is the solver's glue, which tracks `ss`'s cache (S3); it provides `wf_sig`.
/// Call-site obligations: S13 (`t` is a closed term of the fragment) and S11 (`lazy_dt`);
/// `--ddsmt` is outside the verified configuration.
pub fn ctor_selector_axiom(glue: &Glue, ss: &mut SolverState, t: &Term, ddsmt: bool, lazy_dt: bool) -> (r:
    ClauseBuf)
    requires
        glue.inv(),
        glue.tracks(&ss_cache(*old(ss))),
        ss_ok(*old(ss)),
        closed_term(ss_cache(*old(ss)).vsig(), *t),
        !ddsmt,
        lazy_dt,
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_ok(*final(ss)),
        r.wf(),
        r.tracks(&ss_cache(*final(ss))),
        r.hyps() == Seq::<STerm>::empty(),
        r.proved_from(0),
{
    let _ = glue;
    let ghost s0 = *ss;
    let ghost vsig = ss_cache(s0).vsig();
    proof {
        glue.lemma_wf_sig();
    }
    let out = ClauseBuf::new(ss_cache_ref(ss));
    let ghost o0 = out;
    let mut out = out;
    let is0 = is_symbol(ss);
    proof {
        lemma_frame_post(s0, *ss, o0);
    }
    let (x, c) = match tester_parts_of(t, &is0) {
        Some(p) => p,
        None => return out,
    };
    proof {
        lemma_args_closed(vsig, *t, seq![x]);
        assert(seq![x][0] == x);
    }
    let (sort, dec) = match dt_of(ss, &x) {
        Some(p) => p,
        None => {
            proof {
                lemma_frame_post(s0, *ss, o0);
            }
            return out;
        },
    };
    proof {
        lemma_frame_post(s0, *ss, o0);
    }
    let ghost d = sort_view(vsig, sort)->Datatype_0;
    let k = match find_ctor(&dec, &c) {
        Some(k) => k,
        None => return out,
    };
    // The tester `((_ is C) x)` and the selector applications `(sel_j x)`.
    let (is, bs) = tester_parts(ss);
    let tester = mk_tester(ss, &is, &dec.constructors[k].ctor, &x, &bs);
    let args = &dec.constructors[k].args;
    let mut sels: Vec<Term> = Vec::new();
    let mut j: usize = 0;
    while j < args.len()
        invariant
            j <= args@.len(),
            args@ == dec.constructors@[k as int].args@,
            sels@.len() == j,
            forall|i: int| 0 <= i < j ==> is_sel_app(#[trigger] sels@[i], x, args@[i].0),
            ss_cache(*ss) == ss_cache(s0),
            ctx_sig(ss_ctx(*ss)) == ctx_sig(ss_ctx(s0)),
            interned(ss_ctx(s0)).subset_of(interned(ss_ctx(*ss))),
        decreases args@.len() - j,
    {
        let (ctx, _cache) = ss_parts(ss);
        let q = alg::QualifiedIdentifier(
            alg::Identifier { symbol: str_clone(&args[j].0), indices: Vec::new() },
            None,
        );
        let s = mk_app(ctx, q, one_term(&x), Some(sort_clone(&args[j].2)));
        proof {
            assert(is_sel_app(s, x, args@[j as int].0));
        }
        sels.push(s);
        j = j + 1;
    }
    let ghost gsels = sels@;
    ss_note_rec_children(ss, &x, &dec.constructors[k].ctor, &sels);
    // `(= x (C (sel_1 x) ... (sel_m x)))`, with the datatype's sort on the constructor if it is
    // parametric.
    let (ctx, _cache) = ss_parts(ss);
    let ann = if sort_repr(&sort).1.len() == 0 {
        None
    } else {
        Some(sort_clone(&sort))
    };
    let cid = alg::QualifiedIdentifier(
        alg::Identifier { symbol: str_clone(&dec.constructors[k].ctor), indices: Vec::new() },
        ann,
    );
    let capp = if sels.len() == 0 {
        mk_global(ctx, cid, Some(sort_clone(&sort)))
    } else {
        mk_app(ctx, cid, sels, Some(sort_clone(&sort)))
    };
    let ghost gcapp = capp;
    let eq = mk_eq(ctx, term_clone(&x), capp);
    let ghost geq = eq;
    let hs = vec![term_clone(&tester)];
    proof {
        assert(hs@ =~= seq![tester]);
        assert(is_ctor_app(gcapp, dec.constructors@[k as int].ctor, gsels));
        lemma_ctor_eq(vsig, x, d, dec, k as int, tester, gsels, gcapp, geq);
    }
    let ghost s1 = *ss;
    proof {
        lemma_frame_post(s0, s1, o0);
    }
    // The side constraints of the equation's NNF.
    let (ctx, cache) = ss_parts(ss);
    let eq_nnf = nnf(ctx, cache, &eq, true);
    let ghost s2 = *ss;
    proof {
        ss_cache(s1).lemma_grows_refl();
        assert(ss_cache(s1).grows_to(&ss_cache(s2)));
        lemma_tracks_grow(o0, ss_cache(s1), ss_cache(s2));
    }
    ss_insert_predecessor(ss, &eq_nnf, true);
    let ghost s3 = *ss;
    proof {
        ss_cache(s1).lemma_grows_trans(&ss_cache(s2), &ss_cache(s3));
        lemma_tracks_grow(o0, ss_cache(s2), ss_cache(s3));
        lemma_side_post_trans(s0, s1, s3, o0, o0, o0);
        assert(closed_term(vsig, eq_nnf));
    }
    side_constraints(ss, &eq_nnf, false, ddsmt, lazy_dt, &mut out);
    let ghost s4 = *ss;
    let ghost o4 = out;
    proof {
        lemma_side_post_trans(s0, s3, s4, o0, o0, o4);
    }
    // `cnf_tseitin` of the equation's NNF, for its literal only (an atom: no clauses).
    {
        let (ctx, cache) = ss_parts(ss);
        let n2 = nnf(ctx, cache, &eq_nnf, true);
        proof {
            cache.lemma_vsig_extends();
            lemma_sort_of_extends(vsig, cache.sig(), Map::empty(), view(vsig, n2));
        }
        let mut scratch = ClauseBuf::new(cache);
        let _ = tseitin(ctx, cache, &n2, &mut scratch);
    }
    let ghost s5 = *ss;
    proof {
        ss_cache(s4).lemma_grows_refl();
        lemma_tracks_grow(o4, ss_cache(s4), ss_cache(s5));
        assert(side_post(s4, s5, o4, o4));
        lemma_side_post_trans(s0, s4, s5, o0, o4, o4);
    }
    // The implication.
    let (ctx, _cache) = ss_parts(ss);
    let imp = mk_implies(ctx, hs, eq);
    let ghost s6 = *ss;
    proof {
        lemma_frame_post(s5, s6, o4);
        lemma_side_post_trans(s0, s5, s6, o0, o4, o4);
        lemma_implies1(vsig, imp, tester, geq);
        assert(fwf(vsig, imp));
        assert forall|I: Interp| #![trigger holds(vsig.dt, I, view(vsig, imp))] wf_interp(vsig, I) implies holds(
            vsig.dt,
            I,
            view(vsig, imp),
        ) by {
            if holds(vsig.dt, I, view(vsig, tester)) {
                assert(holds(vsig.dt, I, view(vsig, geq)));
            }
        }
    }
    axiom_cnf_raw(ss, &imp, true, &mut out);
    proof {
        lemma_side_post_trans(s0, s6, *ss, o0, o4, out);
    }
    out
}

/// **A deferred tester split** (formerly the body of `generate_deferred_tester_clauses`): for
/// the stored term `t` of uid `u`, of a datatype sort, `dt_axioms::exactly_one_tester`, i.e.
/// `((_ is C_k) t)` if `t`'s head is `C_k`, and the split `(or ((_ is C_1) t) ... ((_ is C_n) t))`,
/// into `out`. Nothing for a uid without a (registered) term or of another sort.
///
/// `glue` is the solver's glue, which tracks `ss`'s cache (S3); it provides `wf_sig`.
/// Call-site obligation (S13): the stored term of `u` is a closed term of the fragment.
pub fn deferred_split(glue: &Glue, ss: &mut SolverState, u: u64, out: &mut ClauseBuf)
    requires
        glue.inv(),
        glue.tracks(&ss_cache(*old(ss))),
        ss_ok(*old(ss)),
        stored_closed(*old(ss), u),
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
{
    let _ = glue;
    let ghost s0 = *ss;
    let ghost o0 = *out;
    let ghost vsig = ss_cache(s0).vsig();
    proof {
        glue.lemma_wf_sig();
        lemma_side_post_refl(s0, o0);
    }
    let t = match ss_terms_ref(ss).get(u) {
        TermOption::Some(t) => t,
        _ => return,
    };
    let (_sort, dec) = match dt_of(ss, &t) {
        Some(p) => p,
        None => {
            proof {
                lemma_frame_post(s0, *ss, o0);
            }
            return;
        },
    };
    let ghost d = sort_view(vsig, _sort)->Datatype_0;
    let ghost s1 = *ss;
    proof {
        lemma_frame_post(s0, s1, o0);
    }
    let n0 = out.len();
    exactly_one_tester(ss, &t, &dec, false, out, Ghost(d));
    let ghost s2 = *ss;
    let ghost o2 = *out;
    proof {
        lemma_side_post_trans(s0, s1, s2, o0, o0, o2);
    }
    if out.len() > n0 {
        ss_stat_dt_split(ss);
        proof {
            lemma_frame_post(s2, *ss, o2);
            lemma_side_post_trans(s0, s2, *ss, o0, o2, o2);
        }
    }
}

} // verus!
