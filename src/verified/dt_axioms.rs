// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified eager datatype axioms of a term: `datatypes::axioms::find_datatype_axioms`, as
//! the side constraints reach it, moved into `verus!`.
//!
//! For a term `t` of datatype sort `d` with constructors `C_1, ..., C_n`, [`datatype_axioms`]
//! adds the CNF of:
//! * `((_ is C_k) t)`, if `t` is `(C_k ...)` or the constant `C_k`, and `d` is not recursive;
//! * `(or ((_ is C_1) t) ... ((_ is C_n) t))` (just the tester if `n = 1`), if `d` is not
//!   recursive (for a recursive `d` this split is deferred to the final check);
//! * if `t` is `(C_k a_1 ... a_m)`: `((_ is C_k) t)`, and `(= (sel_j t) a_j)` for every selector
//!   `sel_j` of `C_k`.
//!
//! Each is a valid formula over finite constructor trees, so every clause is proved
//! (`axiom_cnf`). The constructor, tester and selector names come from the datatype's
//! declaration, which `ss_datatype_dec` (T-S3) relates to the declared signature. The eager
//! `(=> ((_ is C) t) (= t (C (sel_1 t) ...)))` axioms are added only without `--lazy-dt`, which is
//! always on (S11); that path stays unverified.
//!
//! The order of the clauses, the allocation order and the bookkeeping (`term_constructors`, the
//! base-case tester literals, statistics) are unchanged.

use crate::solver_state::SolverState;
use crate::verified::clause_buf::ClauseBuf;
use crate::verified::nnf::nnf;
#[cfg(verus_only)]
use crate::verified::nnf::*;
use crate::verified::side::axiom_cnf;
#[cfg(verus_only)]
use crate::verified::side::{
    lemma_side_post_refl, lemma_side_post_trans, lemma_tracks_grow, side_post, ss_ok, valid_formula,
};
use crate::verified::solver_state_spec::*;
use crate::verified::tseitin::cnf_valid;
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::yaspar_spec::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
use sundance_spec::syntax::Sym;
#[cfg(verus_only)]
use sundance_spec::syntax::{DtFun, IndexV, Sig, Sort as SSort, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::tseitin::*;
#[cfg(verus_only)]
use sundance_spec::typing::*;
use vstd::prelude::*;
use yaspar_ir::ast::Sort as YSort;
use yaspar_ir::ast::alg;
use yaspar_ir::ast::{DatatypeDec, Str, Term};

verus! {

broadcast use axiom_depth;

// ---------------------------------------------------------------------------
// Shapes of the terms the axioms are built from
// ---------------------------------------------------------------------------

/// `t` is an application of the constructor named `c`, or the constant `c` (unindexed).
pub open spec fn ctor_head(t: Term, c: Str) -> bool {
    match repr_of(t) {
        ATerm::App(f, _, _) => f.0.indices@.len() == 0 && f.0.symbol == c,
        ATerm::Global(f, _) => f.0.indices@.len() == 0 && f.0.symbol == c,
        _ => false,
    }
}

/// The identifier at the head of an application or a constant.
pub open spec fn head_qid(a: ATerm) -> alg::QualifiedIdentifier<Str, YSort> {
    match a {
        ATerm::App(f, _, _) => f,
        ATerm::Global(f, _) => f,
        _ => arbitrary(),
    }
}

/// `r` is the tester `((_ is c) t)`.
pub open spec fn is_tester_of(r: Term, t: Term, c: Str) -> bool {
    repr_of(r) matches ATerm::App(f, args, _) && str_chars(f.0.symbol) == seq!['i', 's']
        && f.0.indices@ == seq![alg::Index::Symbol(c)] && args@ == seq![t]
}

/// `r` is the selector application `(s t)` (unindexed).
pub open spec fn is_sel_app(r: Term, t: Term, s: Str) -> bool {
    repr_of(r) matches ATerm::App(f, args, _) && f.0.symbol == s && f.0.indices@.len() == 0
        && args@ == seq![t]
}

/// The facts every lemma below starts from: `t` is a closed term of the declared datatype `d`
/// of a well-formed signature, and `dec` is `d`'s declaration.
pub open spec fn dt_ctx(sig: Sig, t: Term, d: Sym, dec: DatatypeDec) -> bool {
    &&& wf_sig(sig)
    &&& dec_matches(sig.dt, d, dec)
    &&& in_fragment(t)
    &&& sort_of(sig, Map::empty(), view(sig, t)) == Some(SSort::Datatype(d))
}

/// The value `v` is built by constructor `k` of `d`.
pub open spec fn built_by(v: Value, d: Sym, k: int) -> bool {
    v matches Value::Ctor(d2, c2, _) && d2 == d && c2 == k
}

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

/// A declared datatype has a constructor (`wf_sig` requires a well-founded base case).
proof fn lemma_has_ctor(sig: Sig, d: Sym)
    requires
        wf_sig(sig),
        sig.dt.dts.contains_key(d),
    ensures
        sig.dt.dts[d].len() > 0,
{
    let rank = choose|rank: spec_fn(Sym) -> nat| #[trigger] dt_well_founded(sig.dt, rank);
    assert(dt_well_founded(sig.dt, rank));
    let c = choose|c: int| 0 <= c < sig.dt.dts[d].len() && #[trigger] ctor_ranked(sig.dt, rank, d, c);
}

/// The declared symbols of constructor `k` of `d`: its name, tester and selectors.
pub(crate) proof fn lemma_decl_syms(sig: Sig, d: Sym, dec: DatatypeDec, k: int)
    requires
        wf_sig(sig),
        dec_matches(sig.dt, d, dec),
        0 <= k < dec.constructors@.len(),
    ensures
        ({
            let c = dec.constructors@[k];
            let decl = sig.dt.dts[d][k];
            &&& k < sig.dt.dts[d].len()
            &&& sig.dt.funs.contains_key(Sym::Id(str_chars(c.ctor), seq![]))
            &&& sig.dt.funs[Sym::Id(str_chars(c.ctor), seq![])] == (DtFun::Ctor {
                dt: d,
                ctor: k as nat,
            })
            &&& sig.dt.funs.contains_key(tester_sym(str_chars(c.ctor)))
            &&& sig.dt.funs[tester_sym(str_chars(c.ctor))] == (DtFun::Test { dt: d, ctor: k as nat })
            &&& arith_op(str_chars(c.ctor)) is None
            &&& decl.fields.len() == c.args@.len()
            &&& forall|j: int| #![trigger c.args@[j]]
                0 <= j < c.args@.len() ==> {
                    &&& sig.dt.funs.contains_key(Sym::Id(str_chars(c.args@[j].0), seq![]))
                    &&& sig.dt.funs[Sym::Id(str_chars(c.args@[j].0), seq![])] == (DtFun::Sel {
                        dt: d,
                        ctor: k as nat,
                        field: j as nat,
                    })
                    &&& arith_op(str_chars(c.args@[j].0)) is None
                }
        }),
{
    let c = dec.constructors@[k];
    let decl = sig.dt.dts[d][k];
    assert(decl.name == Sym::Id(str_chars(c.ctor), seq![]));
    assert forall|j: int| #![trigger c.args@[j]] 0 <= j < c.args@.len() implies {
        &&& sig.dt.funs.contains_key(Sym::Id(str_chars(c.args@[j].0), seq![]))
        &&& sig.dt.funs[Sym::Id(str_chars(c.args@[j].0), seq![])] == (DtFun::Sel {
            dt: d,
            ctor: k as nat,
            field: j as nat,
        })
        &&& arith_op(str_chars(c.args@[j].0)) is None
    } by {
        assert(decl.selectors[j] == Sym::Id(str_chars(c.args@[j].0), seq![]));
    }
}

/// An unindexed identifier is the symbol of its name.
pub(crate) proof fn lemma_ident_plain(id: alg::Identifier<Str>)
    requires
        id.indices@.len() == 0,
    ensures
        ident_sym(id) == Sym::Id(str_chars(id.symbol), seq![]),
{
    assert(id.indices@.map_values(|i: alg::Index<Str>| index_view(i)) =~= Seq::<IndexV>::empty());
}

/// The view of a tester `((_ is C_k) t)`: it is a well-sorted formula, true exactly when `t`'s
/// value is built by `C_k`.
pub(crate) proof fn lemma_tester(sig: Sig, t: Term, d: Sym, dec: DatatypeDec, k: int, r: Term)
    requires
        dt_ctx(sig, t, d, dec),
        0 <= k < dec.constructors@.len(),
        is_tester_of(r, t, dec.constructors@[k].ctor),
    ensures
        fwf(sig, r),
        forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))]
            holds(sig.dt, I, view(sig, r)) == built_by(
                eval(sig.dt, I, Map::empty(), view(sig, t)),
                d,
                k,
            ),
{
    lemma_decl_syms(sig, d, dec, k);
    let c = dec.constructors@[k].ctor;
    let f = head_qid(repr_of(r));
    assert(children(repr_of(r)) == seq![t]);
    lemma_view_args(sig, r, seq![t]);
    let vt = view(sig, t);
    let vs = seq![vt];
    assert(view_all(sig, seq![t]) =~= vs);
    assert(f.0.indices@.map_values(|i: alg::Index<Str>| index_view(i)) =~= seq![
        IndexV::Sym(str_chars(c)),
    ]);
    assert(ident_sym(f.0) == tester_sym(str_chars(c)));
    assert(qid_arith(f) is None);
    assert(view(sig, r) == STerm::App(tester_sym(str_chars(c)), vs));
    // Well-sorted.
    lemma_sort_seq_index(sig, Map::empty(), vs, 1);
    let os = sort_seq(sig, Map::empty(), vs, 1);
    assert(os[0] == Some(SSort::Datatype(d)));
    assert(sorts_are(os, seq![SSort::Datatype(d)]));
    assert(sort_of(sig, Map::empty(), view(sig, r)) == Some(SSort::Bool));
    assert(in_fragment(seq![t][0]));
    // Its truth value.
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))] holds(sig.dt, I, view(sig, r))
        == built_by(eval(sig.dt, I, Map::empty(), vt), d, k) by {
        lemma_eval_seq_index(sig.dt, I, Map::empty(), vs, 1);
    }
}

/// A term whose head is constructor `C_k` has a value built by `C_k`.
pub(crate) proof fn lemma_ctor_value(sig: Sig, t: Term, d: Sym, dec: DatatypeDec, k: int)
    requires
        dt_ctx(sig, t, d, dec),
        0 <= k < dec.constructors@.len(),
        ctor_head(t, dec.constructors@[k].ctor),
    ensures
        forall|I: Interp| #![trigger eval(sig.dt, I, Map::empty(), view(sig, t))]
            built_by(eval(sig.dt, I, Map::empty(), view(sig, t)), d, k),
{
    lemma_decl_syms(sig, d, dec, k);
    let c = dec.constructors@[k].ctor;
    let name = Sym::Id(str_chars(c), seq![]);
    match repr_of(t) {
        ATerm::App(f, args, _) => {
            lemma_ident_plain(f.0);
            assert(qid_arith(f) is None);
            let vs = view_seq(sig, args@, args@.len() as int, depth(t));
            assert(view(sig, t) == STerm::App(name, vs));
        },
        ATerm::Global(f, _) => {
            lemma_ident_plain(f.0);
            assert(view(sig, t) == STerm::App(name, seq![]));
        },
        _ => {},
    }
}

/// `(or ((_ is C_1) t) ... ((_ is C_n) t))` (the one tester if `n = 1`) is a valid formula:
/// every value of a datatype sort is built by one of its constructors.
proof fn lemma_tester_or(sig: Sig, t: Term, d: Sym, dec: DatatypeDec, ts: Seq<Term>, r: Term)
    requires
        dt_ctx(sig, t, d, dec),
        ts.len() == dec.constructors@.len(),
        forall|k: int| 0 <= k < ts.len() ==> is_tester_of(#[trigger] ts[k], t, dec.constructors@[k].ctor),
        (ts.len() == 1 && r == ts[0]) || (ts.len() != 1 && is_andor(r, ts, false)),
    ensures
        fwf(sig, r),
        valid_formula(sig, view(sig, r)),
{
    let n = ts.len();
    lemma_has_ctor(sig, d);
    assert forall|k: int| 0 <= k < n implies #[trigger] fwf(sig, ts[k]) && forall|I: Interp|
        #![trigger holds(sig.dt, I, view(sig, ts[k]))] holds(sig.dt, I, view(sig, ts[k])) == built_by(
            eval(sig.dt, I, Map::empty(), view(sig, t)),
            d,
            k,
        ) by {
        lemma_tester(sig, t, d, dec, k, ts[k]);
    }
    let vt = view(sig, t);
    // Every value of sort `d` is built by some constructor `c < n`.
    assert forall|I: Interp| wf_interp(sig, I) implies exists|c: int|
        0 <= c < n && #[trigger] holds(sig.dt, I, view(sig, ts[c])) by {
        let e = Map::<Sym, Value>::empty();
        assert(env_sorted(sig.dt, I, e, Map::empty()));
        lemma_eval_has_sort(sig, I, e, Map::empty(), vt, SSort::Datatype(d));
        let v = eval(sig.dt, I, e, vt);
        if let Value::Ctor(d2, c2, _) = v {
            assert(fwf(sig, ts[c2 as int]));
            assert(holds(sig.dt, I, view(sig, ts[c2 as int])));
        }
    }
    if n == 1 {
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))] wf_interp(sig, I) implies holds(
            sig.dt,
            I,
            view(sig, r),
        ) by {
            let c = choose|c: int| 0 <= c < n && #[trigger] holds(sig.dt, I, view(sig, ts[c]));
        }
    } else {
        lemma_view_andor(sig, r, ts, false);
        let vts = view_all(sig, ts);
        lemma_wf_andor(sig, vts, false);
        assert forall|i: int| 0 <= i < vts.len() implies #[trigger] wf_formula(sig, vts[i]) by {
            assert(fwf(sig, ts[i]));
        }
        assert forall|i: int| 0 <= i < ts.len() implies #[trigger] in_fragment(ts[i]) by {
            assert(fwf(sig, ts[i]));
        }
        assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, r))] wf_interp(sig, I) implies holds(
            sig.dt,
            I,
            view(sig, r),
        ) by {
            let c = choose|c: int| 0 <= c < n && #[trigger] holds(sig.dt, I, view(sig, ts[c]));
            lemma_holds_andor(sig.dt, I, vts, false);
            assert(holds(sig.dt, I, vts[c]));
        }
    }
}

/// `(= (sel_j t) a_j)`, for `t = (C_k a_1 ... a_m)` and the `j`-th selector `sel_j` of `C_k`, is
/// a valid formula.
proof fn lemma_selector(
    sig: Sig,
    t: Term,
    d: Sym,
    dec: DatatypeDec,
    k: int,
    args: Seq<Term>,
    j: int,
    s: Term,
    eq: Term,
)
    requires
        dt_ctx(sig, t, d, dec),
        0 <= k < dec.constructors@.len(),
        repr_of(t) matches ATerm::App(f, a, _) && a@ == args && f.0.indices@.len() == 0
            && f.0.symbol == dec.constructors@[k].ctor,
        0 <= j < dec.constructors@[k].args@.len(),
        is_sel_app(s, t, dec.constructors@[k].args@[j].0),
        j < args.len(),
        repr_of(eq) == ATerm::Eq(s, args[j]),
    ensures
        fwf(sig, eq),
        valid_formula(sig, view(sig, eq)),
{
    lemma_decl_syms(sig, d, dec, k);
    let c = dec.constructors@[k];
    let name = Sym::Id(str_chars(c.ctor), seq![]);
    let sel = Sym::Id(str_chars(c.args@[j].0), seq![]);
    let fields = sig.dt.dts[d][k].fields;
    let e = Map::<Sym, Value>::empty();
    // The view of `t`.
    let f = head_qid(repr_of(t));
    lemma_ident_plain(f.0);
    assert(qid_arith(f) is None);
    lemma_view_args(sig, t, args);
    let vargs = view_all(sig, args);
    let vt = view(sig, t);
    assert(vt == STerm::App(name, vargs));
    assert(in_fragment(args[j]));
    // The sort of `a_j` is field `j` of `C_k`.
    lemma_sort_seq_index(sig, Map::empty(), vargs, vargs.len() as int);
    let os = sort_seq(sig, Map::empty(), vargs, vargs.len() as int);
    assert(sorts_are(os, fields));
    assert(os[j] == sort_of(sig, Map::empty(), vargs[j]));
    assert(vargs[j] == view(sig, args[j]));
    assert(sort_of(sig, Map::empty(), view(sig, args[j])) == Some(fields[j]));
    // The view of `(sel_j t)`.
    let g = head_qid(repr_of(s));
    lemma_ident_plain(g.0);
    assert(qid_arith(g) is None);
    assert(children(repr_of(s)) == seq![t]);
    lemma_view_args(sig, s, seq![t]);
    let vs = seq![vt];
    assert(view_all(sig, seq![t]) =~= vs);
    assert(view(sig, s) == STerm::App(sel, vs));
    assert(in_fragment(seq![t][0]));
    lemma_sort_seq_index(sig, Map::empty(), vs, 1);
    let os1 = sort_seq(sig, Map::empty(), vs, 1);
    assert(sorts_are(os1, seq![SSort::Datatype(d)]));
    assert(sort_of(sig, Map::empty(), view(sig, s)) == Some(sel_sort(sig.dt, d, k as nat, j as nat)));
    // The equation.
    lemma_view_eq2(sig, eq, s, args[j]);
    assert(fwf(sig, eq));
    assert forall|I: Interp| #![trigger holds(sig.dt, I, view(sig, eq))] wf_interp(sig, I) implies holds(
        sig.dt,
        I,
        view(sig, eq),
    ) by {
        lemma_eval_seq_index(sig.dt, I, e, vargs, vargs.len() as int);
        lemma_eval_seq_index(sig.dt, I, e, vs, 1);
        let vals = eval_seq(sig.dt, I, e, vargs, vargs.len() as int);
        assert(eval(sig.dt, I, e, vt) == Value::Ctor(d, k as nat, vals));
        assert(vals[j] == eval(sig.dt, I, e, view(sig, args[j])));
        assert(eval(sig.dt, I, e, view(sig, s)) == vals[j]);
    }
}

// ---------------------------------------------------------------------------
// Exec
// ---------------------------------------------------------------------------

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn no_constructor()
    ensures
        false,
{
    panic!("datatype axioms: a constructor application whose constructor is not in its sort's declaration")
}

/// A solver-state change that leaves the cache alone and keeps the declared signature (an
/// allocation, or bookkeeping) keeps `side_post`.
pub(crate) proof fn lemma_frame_post(a: SolverState, b: SolverState, o: ClauseBuf)
    requires
        ss_ok(a),
        o.wf(),
        o.tracks(&ss_cache(a)),
        ss_cache(b) == ss_cache(a),
        ctx_sig(ss_ctx(b)) == ctx_sig(ss_ctx(a)),
        interned(ss_ctx(a)).subset_of(interned(ss_ctx(b))),
    ensures
        side_post(a, b, o, o),
{
    ss_cache(a).lemma_grows_refl();
}

/// The tester `((_ is c) t)`.
pub(crate) fn mk_tester(ss: &mut SolverState, is: &Str, c: &Str, t: &Term, bs: &YSort) -> (r: Term)
    requires
        str_chars(*is) == seq!['i', 's'],
    ensures
        is_tester_of(r, *t, *c),
        ss_cache(*final(ss)) == ss_cache(*old(ss)),
        ctx_frame(ss_ctx(*old(ss)), ss_ctx(*final(ss))),
{
    let (ctx, _cache) = ss_parts(ss);
    let mut indices = Vec::new();
    indices.push(alg::Index::Symbol(str_clone(c)));
    let id = alg::Identifier { symbol: str_clone(is), indices };
    let args = one_term(t);
    proof {
        assert(indices@ =~= seq![alg::Index::Symbol(*c)]);
    }
    mk_app(ctx, alg::QualifiedIdentifier(id, None), args, Some(sort_clone(bs)))
}

/// The vector `[t]`.
pub(crate) fn one_term(t: &Term) -> (r: Vec<Term>)
    ensures
        r@ == seq![*t],
{
    let mut v = Vec::new();
    v.push(term_clone(t));
    proof {
        assert(v@ =~= seq![*t]);
    }
    v
}

/// The symbol `is` and the sort `Bool`, for building testers.
pub(crate) fn tester_parts(ss: &mut SolverState) -> (r: (Str, YSort))
    ensures
        str_chars(r.0) == seq!['i', 's'],
        ss_cache(*final(ss)) == ss_cache(*old(ss)),
        ctx_sig(ss_ctx(*final(ss))) == ctx_sig(ss_ctx(*old(ss))),
        interned(ss_ctx(*old(ss))).subset_of(interned(ss_ctx(*final(ss)))),
{
    let (ctx, _cache) = ss_parts(ss);
    let is = mk_is_symbol(ctx);
    let bs = mk_bool_sort(ctx);
    (is, bs)
}

/// The CNF of a valid axiom `ax`, registering its NNF in the e-graph (`insert_predecessor`) but
/// encoding `ax` itself (`cnf_tseitin` of the term rather than of its NNF; the NNF is then a
/// cache hit).
pub(crate) fn axiom_cnf_raw(ss: &mut SolverState, ax: &Term, from_quantifier: bool, out: &mut ClauseBuf)
    requires
        ss_ok(*old(ss)),
        fwf(ss_cache(*old(ss)).vsig(), *ax),
        valid_formula(ss_cache(*old(ss)).vsig(), view(ss_cache(*old(ss)).vsig(), *ax)),
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
{
    let ghost vsig = ss_cache(*ss).vsig();
    let ghost s0 = *ss;
    let (ctx, cache) = ss_parts(ss);
    let n = nnf(ctx, cache, ax, true);
    proof {
        ss_cache(s0).lemma_grows_refl();
        lemma_tracks_grow(*out, ss_cache(s0), ss_cache(*ss));
    }
    let ghost s1 = *ss;
    ss_insert_predecessor(ss, &n, from_quantifier);
    proof {
        lemma_tracks_grow(*out, ss_cache(s1), ss_cache(*ss));
        ss_cache(s0).lemma_grows_trans(&ss_cache(s1), &ss_cache(*ss));
    }
    let ghost s2 = *ss;
    let (ctx, cache) = ss_parts(ss);
    cnf_valid(ctx, cache, ax, out);
    proof {
        ss_cache(s0).lemma_grows_trans(&ss_cache(s2), &ss_cache(*ss));
    }
}

/// The index of the constructor named `c` in `dec`, if any.
pub(crate) fn find_ctor(dec: &DatatypeDec, c: &Str) -> (r: Option<usize>)
    ensures
        r matches Some(k) ==> k < dec.constructors@.len() && dec.constructors@[k as int].ctor == *c,
{
    let mut k: usize = 0;
    while k < dec.constructors.len()
        invariant
            k <= dec.constructors@.len(),
        decreases dec.constructors@.len() - k,
    {
        if str_eq(c, &dec.constructors[k].ctor) {
            return Some(k);
        }
        k = k + 1;
    }
    None
}

/// The datatype axioms of `t`, of sort `sort` (the sort of its view), into `out`. See the module
/// documentation.
pub fn datatype_axioms(
    ss: &mut SolverState,
    t: &Term,
    sort: &YSort,
    from_quantifier: bool,
    lazy_dt: bool,
    ddsmt: bool,
    out: &mut ClauseBuf,
)
    requires
        ss_ok(*old(ss)),
        wf_sig(ss_cache(*old(ss)).vsig()),
        closed_term(ss_cache(*old(ss)).vsig(), *t),
        sort_of(ss_cache(*old(ss)).vsig(), Map::empty(), view(ss_cache(*old(ss)).vsig(), *t)) == Some(
            sort_view(ss_cache(*old(ss)).vsig(), *sort),
        ),
        lazy_dt,
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
{
    let ghost vsig = ss_cache(*ss).vsig();
    let ghost s0 = *ss;
    let ghost o0 = *out;
    proof {
        lemma_side_post_refl(s0, o0);
    }
    let dec = match ss_datatype_dec(ss, sort) {
        Some(dec) => dec,
        None => {
            proof {
                lemma_frame_post(s0, *ss, o0);
            }
            return ;
        },
    };
    let ghost d = sort_view(vsig, *sort)->Datatype_0;
    proof {
        let csig = ctx_sig(ss_ctx(*ss));
        lemma_sort_view_dt(csig, vsig, *sort);
        assert(dt_ctx(vsig, *t, d, dec));
        lemma_frame_post(s0, *ss, o0);
    }
    if !ss_mark_dt_axioms(ss, t) {
        proof {
            lemma_frame_post(s0, *ss, o0);
        }
        return ;
    }
    ss_note_constructor(ss, t);
    proof {
        lemma_frame_post(s0, *ss, o0);
    }
    let ghost sa = *ss;
    // The tester split, unless `d` is recursive (then it is deferred to the final check).
    if !ss_is_recursive_sort(ss, sort) {
        let n0 = out.len();
        exactly_one_tester(ss, t, &dec, from_quantifier, out, Ghost(d));
        let ghost sb = *ss;
        let ghost ob = *out;
        proof {
            lemma_side_post_trans(s0, sa, sb, o0, o0, ob);
        }
        if out.len() > n0 {
            ss_stat_dt_constructor(ss);
            proof {
                lemma_frame_post(sb, *ss, ob);
                lemma_side_post_trans(s0, sb, *ss, o0, ob, ob);
            }
        }
    }
    let ghost s1 = *ss;
    let ghost o1 = *out;
    assert(side_post(s0, s1, o0, o1));
    // The eager `(=> ((_ is C) t) (= t (C (sel_1 t) ...)))`, only without `--lazy-dt`.
    if !lazy_dt {
        let cs = ss_eager_ctor_selectors(ss, t, sort, &dec, ddsmt, lazy_dt);
        out.extend_unproved(cs);
    }
    // A constructor application `(C_k a_1 ... a_m)`: its tester and its selector equations.
    if let ATerm::App(f, items, _) = term_repr(t) {
        if f.0.indices.len() == 0 && ss_is_constructor(ss, &f.0.symbol) {
            let k = match find_ctor(&dec, &f.0.symbol) {
                Some(k) => k,
                None => {
                    no_constructor();
                    return ;
                },
            };
            let n1 = out.len();
            tester_for_ctor_app(ss, t, &dec, k, from_quantifier, out, Ghost(d));
            let ghost sc = *ss;
            let ghost oc = *out;
            proof {
                lemma_side_post_trans(s0, s1, sc, o0, o1, oc);
            }
            if out.len() > n1 {
                ss_stat_dt_constructor(ss);
                proof {
                    lemma_frame_post(sc, *ss, oc);
                    lemma_side_post_trans(s0, sc, *ss, o0, oc, oc);
                }
            }
            let ghost s2 = *ss;
            let ghost o2 = *out;
            let n2 = out.len();
            selector_ctor(ss, t, items, &dec, k, from_quantifier, out, Ghost(d));
            let ghost sd = *ss;
            let ghost od = *out;
            proof {
                lemma_side_post_trans(s0, s2, sd, o0, o2, od);
            }
            if out.len() > n2 {
                ss_stat_dt_accessor(ss);
                proof {
                    lemma_frame_post(sd, *ss, od);
                    lemma_side_post_trans(s0, sd, *ss, o0, od, od);
                }
            }
        }
    }
}

/// `((_ is C_k) t)` if `t`'s head is `C_k`, then `(or ((_ is C_1) t) ... ((_ is C_n) t))`
/// (`learn_exactly_one_tester_clause`), and the base-case tester literals.
#[allow(unused_variables)]
pub(crate) fn exactly_one_tester(
    ss: &mut SolverState,
    t: &Term,
    dec: &DatatypeDec,
    from_quantifier: bool,
    out: &mut ClauseBuf,
    d: Ghost<Sym>,
)
    requires
        ss_ok(*old(ss)),
        dt_ctx(ss_cache(*old(ss)).vsig(), *t, d@, *dec),
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
        ss_cache(*final(ss)).vsig() == ss_cache(*old(ss)).vsig(),
{
    let ghost vsig = ss_cache(*ss).vsig();
    let ghost s0 = *ss;
    let ghost o0 = *out;
    let (is, bs) = tester_parts(ss);
    proof {
        lemma_frame_post(s0, *ss, o0);
    }
    let mut testers: Vec<Term> = Vec::new();
    let n = dec.constructors.len();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n == dec.constructors@.len(),
            str_chars(is) == seq!['i', 's'],
            ss_cache(*ss).vsig() == vsig,
            dt_ctx(vsig, *t, d@, *dec),
            side_post(s0, *ss, o0, *out),
            testers@.len() == k,
            forall|i: int| 0 <= i < k ==> is_tester_of(#[trigger] testers@[i], *t, dec.constructors@[i].ctor),
        decreases n - k,
    {
        let ghost s1 = *ss;
        let ghost o1 = *out;
        let c = &dec.constructors[k].ctor;
        let tester = mk_tester(ss, &is, c, t, &bs);
        proof {
            lemma_frame_post(s1, *ss, o1);
            lemma_side_post_trans(s0, s1, *ss, o0, o1, o1);
        }
        let head = match term_repr(t) {
            ATerm::App(f, _, _) => f.0.indices.len() == 0 && str_eq(&f.0.symbol, c),
            ATerm::Global(f, _) => f.0.indices.len() == 0 && str_eq(&f.0.symbol, c),
            _ => false,
        };
        if head {
            let ghost s2 = *ss;
            proof {
                lemma_tester(vsig, *t, d@, *dec, k as int, tester);
                lemma_ctor_value(vsig, *t, d@, *dec, k as int);
                assert forall|I: Interp| #![trigger holds(vsig.dt, I, view(vsig, tester))] wf_interp(
                    vsig,
                    I,
                ) implies holds(vsig.dt, I, view(vsig, tester)) by {
                    assert(built_by(eval(vsig.dt, I, Map::empty(), view(vsig, *t)), d@, k as int));
                }
            }
            axiom_cnf(ss, &tester, from_quantifier, out);
            proof {
                lemma_side_post_trans(s0, s2, *ss, o0, o1, *out);
            }
        }
        testers.push(tester);
        k = k + 1;
    }
    let ghost ts = testers@;
    let uids = ss_base_case_uids(ss, dec, &testers);
    let ghost s3 = *ss;
    let ghost o3 = *out;
    let tester_or = if testers.len() == 1 {
        testers.pop().unwrap()
    } else {
        let (ctx, _cache) = ss_parts(ss);
        mk_or(ctx, testers)
    };
    proof {
        lemma_frame_post(s3, *ss, o3);
        lemma_side_post_trans(s0, s3, *ss, o0, o3, o3);
        lemma_tester_or(vsig, *t, d@, *dec, ts, tester_or);
    }
    let ghost s4 = *ss;
    axiom_cnf(ss, &tester_or, from_quantifier, out);
    let ghost s5 = *ss;
    let ghost o5 = *out;
    proof {
        lemma_side_post_trans(s0, s4, s5, o0, o3, o5);
    }
    ss_push_base_case_lits(ss, uids);
    proof {
        lemma_frame_post(s5, *ss, o5);
        lemma_side_post_trans(s0, s5, *ss, o0, o5, o5);
    }
}

/// `((_ is C_k) t)` for `t = (C_k ...)` (`learn_tester_for_ctor_app`).
#[allow(unused_variables)]
fn tester_for_ctor_app(
    ss: &mut SolverState,
    t: &Term,
    dec: &DatatypeDec,
    k: usize,
    from_quantifier: bool,
    out: &mut ClauseBuf,
    d: Ghost<Sym>,
)
    requires
        ss_ok(*old(ss)),
        dt_ctx(ss_cache(*old(ss)).vsig(), *t, d@, *dec),
        k < dec.constructors@.len(),
        ctor_head(*t, dec.constructors@[k as int].ctor),
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
        ss_cache(*final(ss)).vsig() == ss_cache(*old(ss)).vsig(),
{
    let ghost vsig = ss_cache(*ss).vsig();
    let ghost s0 = *ss;
    let ghost o0 = *out;
    let (is, bs) = tester_parts(ss);
    let tester = mk_tester(ss, &is, &dec.constructors[k].ctor, t, &bs);
    let ghost s1 = *ss;
    proof {
        lemma_frame_post(s0, s1, o0);
        lemma_tester(vsig, *t, d@, *dec, k as int, tester);
        lemma_ctor_value(vsig, *t, d@, *dec, k as int);
        assert forall|I: Interp| #![trigger holds(vsig.dt, I, view(vsig, tester))] wf_interp(vsig, I) implies holds(
            vsig.dt,
            I,
            view(vsig, tester),
        ) by {
            assert(built_by(eval(vsig.dt, I, Map::empty(), view(vsig, *t)), d@, k as int));
        }
    }
    axiom_cnf(ss, &tester, from_quantifier, out);
    proof {
        lemma_side_post_trans(s0, s1, *ss, o0, o0, *out);
    }
}

/// `(= (sel_j t) a_j)` for `t = (C_k a_1 ... a_m)` and every selector `sel_j` of `C_k`
/// (`learn_selector_ctor_clause`).
#[allow(unused_variables, clippy::too_many_arguments)]
fn selector_ctor(
    ss: &mut SolverState,
    t: &Term,
    items: &Vec<Term>,
    dec: &DatatypeDec,
    k: usize,
    from_quantifier: bool,
    out: &mut ClauseBuf,
    d: Ghost<Sym>,
)
    requires
        ss_ok(*old(ss)),
        dt_ctx(ss_cache(*old(ss)).vsig(), *t, d@, *dec),
        k < dec.constructors@.len(),
        repr_of(*t) matches ATerm::App(f, a, _) && a == *items && f.0.indices@.len() == 0
            && f.0.symbol == dec.constructors@[k as int].ctor,
        old(out).wf(),
        old(out).tracks(&ss_cache(*old(ss))),
    ensures
        side_post(*old(ss), *final(ss), *old(out), *final(out)),
{
    let ghost vsig = ss_cache(*ss).vsig();
    let ghost s0 = *ss;
    let ghost o0 = *out;
    proof {
        lemma_side_post_refl(s0, o0);
        lemma_decl_syms(vsig, d@, *dec, k as int);
        // The constructor's arity is the number of selectors.
        let f = head_qid(repr_of(*t));
        lemma_ident_plain(f.0);
        assert(qid_arith(f) is None);
        lemma_view_args(vsig, *t, items@);
        let vargs = view_all(vsig, items@);
        assert(view(vsig, *t) == STerm::App(Sym::Id(str_chars(dec.constructors@[k as int].ctor), seq![]), vargs));
        lemma_sort_seq_index(vsig, Map::empty(), vargs, vargs.len() as int);
        let os = sort_seq(vsig, Map::empty(), vargs, vargs.len() as int);
        assert(sorts_are(os, vsig.dt.dts[d@][k as int].fields));
    }
    let args = &dec.constructors[k].args;
    let mut j: usize = 0;
    while j < args.len()
        invariant
            j <= args@.len(),
            args@ == dec.constructors@[k as int].args@,
            args@.len() == items@.len(),
            k < dec.constructors@.len(),
            repr_of(*t) matches ATerm::App(f, a, _) && a == *items && f.0.indices@.len() == 0
                && f.0.symbol == dec.constructors@[k as int].ctor,
            ss_cache(*ss).vsig() == vsig,
            dt_ctx(vsig, *t, d@, *dec),
            side_post(s0, *ss, o0, *out),
        decreases args@.len() - j,
    {
        let ghost s1 = *ss;
        let ghost o1 = *out;
        let sel_term = &items[j];
        let (ctx, _cache) = ss_parts(ss);
        let so = term_sort(ctx, sel_term, Ghost(vsig));
        let q = alg::QualifiedIdentifier(
            alg::Identifier { symbol: str_clone(&args[j].0), indices: Vec::new() },
            None,
        );
        let sel_app = mk_app(ctx, q, one_term(t), Some(so));
        let eq = mk_eq(ctx, sel_app, term_clone(sel_term));
        proof {
            assert(is_sel_app(sel_app, *t, dec.constructors@[k as int].args@[j as int].0));
            lemma_selector(vsig, *t, d@, *dec, k as int, items@, j as int, sel_app, eq);
            lemma_frame_post(s1, *ss, o1);
            lemma_side_post_trans(s0, s1, *ss, o0, o1, o1);
        }
        let ghost s2 = *ss;
        axiom_cnf_raw(ss, &eq, from_quantifier, out);
        proof {
            lemma_side_post_trans(s0, s2, *ss, o0, o1, *out);
        }
        j = j + 1;
    }
}

} // verus!
