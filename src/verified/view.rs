// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The semantic view of yaspar-ir terms. **Not trusted**: these are ordinary,
//! reviewable spec definitions over the trusted `repr_of` (`yaspar_spec.rs`).
//!
//! `view(sig, t)` maps a hash-consed yaspar `Term` to a `sundance_spec::syntax::Term`.
//! * Interpreted `Int` operators are recognised by name (`+`, `-`, `*`, `div`, `mod`, `abs`,
//!   `<=`, `<`, `>=`, `>`), as unindexed `App`s. Every other `App` or `Global` is an
//!   application of the structural symbol `Sym::Id(chars, indices)`; whether that symbol is
//!   uninterpreted or a datatype symbol is decided by the signature, as in the spec.
//! * Locals are `Sym::Local(id)`. Annotations are dropped.
//! * Sorts: `Bool`, `Int`, and otherwise `Datatype(sym)` if `sig` declares a datatype `sym`,
//!   else `Uninterp(sym)`.
//! * Terms outside the fragment (`let`, `match`, constants other than Booleans and numerals,
//!   parametric sorts) map to placeholders. `in_fragment` excludes them, and the input is
//!   assumed to satisfy it (T-F1).

use crate::verified::yaspar_spec::*;
use sundance_spec::semantics::{Interp, holds, wf_interp, wf_sig};
use sundance_spec::skolem::inputs_wf;
use sundance_spec::syntax::Sort as SSort;
use sundance_spec::syntax::Term as STerm;
use sundance_spec::syntax::{ArithOp, IndexV, Sig, Sym};
use sundance_spec::typing::{sort_of, wf_formula};
use vstd::prelude::*;
use yaspar_ir::ast::Sort as YSort;
use yaspar_ir::ast::alg;
use yaspar_ir::ast::{Context, Str, Substitution, Term};

verus! {

// ---------------------------------------------------------------------------
// Symbols and sorts
// ---------------------------------------------------------------------------

pub open spec fn index_view(i: alg::Index<Str>) -> IndexV {
    match i {
        alg::Index::Numeral(n) => IndexV::Num(ubig_val(n)),
        alg::Index::Symbol(s) => IndexV::Sym(str_chars(s)),
        alg::Index::Hexadecimal(bytes, n) => IndexV::Hex(bytes@, n as nat),
    }
}

pub open spec fn ident_sym(id: alg::Identifier<Str>) -> Sym {
    Sym::Id(str_chars(id.symbol), id.indices@.map_values(|i: alg::Index<Str>| index_view(i)))
}

pub open spec fn sort_view(sig: Sig, s: YSort) -> SSort {
    let a = sort_repr_of(s);
    let id = a.0;
    if id.indices@.len() == 0 && str_chars(id.symbol) == seq!['B', 'o', 'o', 'l'] {
        SSort::Bool
    } else if id.indices@.len() == 0 && str_chars(id.symbol) == seq!['I', 'n', 't'] {
        SSort::Int
    } else if sig.dt.dts.contains_key(ident_sym(id)) {
        SSort::Datatype(ident_sym(id))
    } else {
        SSort::Uninterp(ident_sym(id))
    }
}

/// The interpreted `Int` operator named `name`, if any.
pub open spec fn arith_op(name: Seq<char>) -> Option<ArithOp> {
    if name == seq!['+'] {
        Some(ArithOp::Add)
    } else if name == seq!['-'] {
        Some(ArithOp::Sub)
    } else if name == seq!['*'] {
        Some(ArithOp::Mul)
    } else if name == seq!['d', 'i', 'v'] {
        Some(ArithOp::Div)
    } else if name == seq!['m', 'o', 'd'] {
        Some(ArithOp::Mod)
    } else if name == seq!['a', 'b', 's'] {
        Some(ArithOp::Abs)
    } else if name == seq!['<', '='] {
        Some(ArithOp::Le)
    } else if name == seq!['<'] {
        Some(ArithOp::Lt)
    } else if name == seq!['>', '='] {
        Some(ArithOp::Ge)
    } else if name == seq!['>'] {
        Some(ArithOp::Gt)
    } else {
        None
    }
}

/// `f` names an interpreted `Int` operator.
pub open spec fn qid_arith(f: alg::QualifiedIdentifier<Str, YSort>) -> Option<ArithOp> {
    if f.0.indices@.len() == 0 {
        arith_op(str_chars(f.0.symbol))
    } else {
        None
    }
}

pub open spec fn binders_view(sig: Sig, vbs: Seq<alg::VarBinding<Str, YSort>>) -> Seq<(Sym, SSort)> {
    vbs.map_values(|vb: alg::VarBinding<Str, YSort>| (Sym::Local(vb.1 as nat), sort_view(sig, vb.2)))
}

// ---------------------------------------------------------------------------
// Terms
// ---------------------------------------------------------------------------

/// The view of a term. The measure is `depth` (T-Y5); `view_child` and `view_seq` check it
/// explicitly, so the definition needs no axiom, and `axiom_depth` shows the checks always
/// pass.
pub open spec fn view(sig: Sig, t: Term) -> STerm
    decreases depth(t), 1nat, 0nat,
{
    let d = depth(t);
    match repr_of(t) {
        ATerm::Constant(c, _) => match const_view(c) {
            ConstView::Numeral(n) => STerm::IntLit(n as int),
            ConstView::Bool(b) => STerm::BoolLit(b),
            ConstView::Other => STerm::BoolLit(false),  // outside the fragment
        },
        ATerm::Global(f, _) => STerm::App(ident_sym(f.0), seq![]),
        ATerm::Local(l) => STerm::Var(Sym::Local(l.id as nat)),
        ATerm::App(f, args, _) => {
            let vs = view_seq(sig, args@, args@.len() as int, d);
            match qid_arith(f) {
                Some(op) => STerm::Arith(op, vs),
                None => STerm::App(ident_sym(f.0), vs),
            }
        },
        ATerm::Eq(a, b) => STerm::Eq(
            Box::new(view_child(sig, a, d)),
            Box::new(view_child(sig, b, d)),
        ),
        ATerm::Distinct(ts) => STerm::Distinct(view_seq(sig, ts@, ts@.len() as int, d)),
        ATerm::And(ts) => STerm::And(view_seq(sig, ts@, ts@.len() as int, d)),
        ATerm::Or(ts) => STerm::Or(view_seq(sig, ts@, ts@.len() as int, d)),
        ATerm::Xor(ts) => STerm::Xor(view_seq(sig, ts@, ts@.len() as int, d)),
        ATerm::Implies(ts, c) => STerm::Implies(
            view_seq(sig, ts@, ts@.len() as int, d),
            Box::new(view_child(sig, c, d)),
        ),
        ATerm::Not(a) => STerm::Not(Box::new(view_child(sig, a, d))),
        ATerm::Ite(c, a, b) => STerm::Ite(
            Box::new(view_child(sig, c, d)),
            Box::new(view_child(sig, a, d)),
            Box::new(view_child(sig, b, d)),
        ),
        ATerm::Exists(vbs, body) => STerm::Exists(
            binders_view(sig, vbs@),
            Box::new(view_child(sig, body, d)),
        ),
        ATerm::Forall(vbs, body) => STerm::Forall(
            binders_view(sig, vbs@),
            Box::new(view_child(sig, body, d)),
        ),
        ATerm::Annotated(a, _) => view_child(sig, a, d),
        // Outside the fragment.
        ATerm::Let(..) => STerm::BoolLit(false),
        ATerm::Matching(..) => STerm::BoolLit(false),
    }
}

/// `view(t)` for a subterm `t` of a term of depth `d`.
pub open spec fn view_child(sig: Sig, t: Term, d: nat) -> STerm
    decreases d, 0nat, 0nat,
{
    if depth(t) < d {
        view(sig, t)
    } else {
        STerm::BoolLit(false)  // unreachable, by `axiom_depth`
    }
}

/// Views of the first `n` of the subterms `ts` of a term of depth `d` (mirrors `eval_seq`).
pub open spec fn view_seq(sig: Sig, ts: Seq<Term>, n: int, d: nat) -> Seq<STerm>
    decreases d, 0nat, n,
{
    if n <= 0 || n > ts.len() {
        Seq::empty()
    } else {
        view_seq(sig, ts, n - 1, d).push(view_child(sig, ts[n - 1], d))
    }
}

/// The view of a substitution.
pub open spec fn subst_view(sig: Sig, s: Substitution) -> Map<Sym, STerm> {
    Map::new(
        subst_map(s).dom().map(|n: nat| Sym::Local(n)),
        |x: Sym| view(sig, subst_map(s)[x->Local_0]),
    )
}

/// `r` is the result of substituting `s` into `t`, with bound variables renamed by `rho`
/// (the postcondition of `term_subst`, T-Y10).
pub open spec fn subst_result(sig: Sig, t: Term, s: Substitution, r: Term, rho: Map<Sym, Sym>) -> bool {
    let sigma = subst_view(sig, s);
    let vt = view(sig, t);
    &&& sundance_spec::subst::rename_ok(vt, sigma, rho)
    &&& view(sig, r) == sundance_spec::subst::subst(vt, sigma, rho)
}

// ---------------------------------------------------------------------------
// The fragment
// ---------------------------------------------------------------------------

pub open spec fn sort_in_fragment(s: YSort) -> bool {
    sort_repr_of(s).1@.len() == 0
}

/// `t` lies in the verified fragment: no `let`, no `match`, only Boolean and numeral
/// constants, and only non-parametric binder sorts. (`Real`, the other theories, and
/// undeclared symbols are excluded by well-sortedness under `ctx_sig`; parametric datatypes by
/// `wf_sig` of `ctx_sig`, T-Y6.)
pub open spec fn in_fragment(t: Term) -> bool
    decreases depth(t), 1nat, 0nat,
{
    let d = depth(t);
    match repr_of(t) {
        ATerm::Constant(c, _) => !(const_view(c) is Other),
        ATerm::Global(..) => true,
        ATerm::Local(..) => true,
        ATerm::App(_, args, _) => frag_seq(args@, args@.len() as int, d),
        ATerm::Eq(a, b) => frag_child(a, d) && frag_child(b, d),
        ATerm::Distinct(ts) => frag_seq(ts@, ts@.len() as int, d),
        ATerm::And(ts) => frag_seq(ts@, ts@.len() as int, d),
        ATerm::Or(ts) => frag_seq(ts@, ts@.len() as int, d),
        ATerm::Xor(ts) => frag_seq(ts@, ts@.len() as int, d),
        ATerm::Implies(ts, c) => frag_seq(ts@, ts@.len() as int, d) && frag_child(c, d),
        ATerm::Not(a) => frag_child(a, d),
        ATerm::Ite(c, a, b) => frag_child(c, d) && frag_child(a, d) && frag_child(b, d),
        ATerm::Exists(vbs, body) => (forall|i: int|
            0 <= i < vbs@.len() ==> sort_in_fragment(#[trigger] vbs@[i].2)) && frag_child(body, d),
        ATerm::Forall(vbs, body) => (forall|i: int|
            0 <= i < vbs@.len() ==> sort_in_fragment(#[trigger] vbs@[i].2)) && frag_child(body, d),
        ATerm::Annotated(a, _) => frag_child(a, d),
        ATerm::Let(..) => false,
        ATerm::Matching(..) => false,
    }
}

pub open spec fn frag_child(t: Term, d: nat) -> bool
    decreases d, 0nat, 0nat,
{
    depth(t) < d && in_fragment(t)
}

pub open spec fn frag_seq(ts: Seq<Term>, n: int, d: nat) -> bool
    decreases d, 0nat, n,
{
    if n <= 0 || n > ts.len() {
        true
    } else {
        frag_seq(ts, n - 1, d) && frag_child(ts[n - 1], d)
    }
}

// ---------------------------------------------------------------------------
// The input precondition
// ---------------------------------------------------------------------------

/// Every symbol `sig` declares is named by an interned string (any indices). With the
/// `fresh_var` spec (T-Y9), a fresh Skolem name is therefore not in
/// `sig.funs.dom() + sig.dt.funs.dom()`, which is the `S` of `sig_syms_in` / `fresh_for`
///.
pub open spec fn names_interned(sig: Sig, strs: Set<Seq<char>>) -> bool {
    &&& forall|f: Sym| #[trigger]
        sig.funs.contains_key(f) ==> f is Id && strs.contains(f->Id_0)
    &&& forall|f: Sym| #[trigger]
        sig.dt.funs.contains_key(f) ==> f is Id && strs.contains(f->Id_0)
}

/// The views of the input assertions.
pub open spec fn view_all(sig: Sig, fs: Seq<Term>) -> Seq<STerm> {
    fs.map_values(|t: Term| view(sig, t))
}

/// **The trusted input precondition** of the verified entry point. It packages
/// T-F1 (fragment), T-Y6 (`wf_sig` of the declared signature), T-Y7 (well-sorted
/// assertions), and the base case of the Skolem freshness invariant. `main` (unverified)
/// establishes it by parsing, typechecking, `theory_check`, `let_elim` and `gsubst_all`.
/// Stating it as a `requires` (rather than an axiom) keeps the Verus logic consistent: only
/// the unverified caller is trusted to satisfy it.
pub open spec fn input_ok(ctx: Context, fs: Seq<Term>) -> bool {
    let sig = ctx_sig(ctx);
    &&& wf_sig(sig)
    &&& forall|i: int| 0 <= i < fs.len() ==> in_fragment(#[trigger] fs[i])
    &&& inputs_wf(sig, view_all(sig, fs))
    &&& names_interned(sig, interned(ctx))
}

// ---------------------------------------------------------------------------
// The NNF relation
// ---------------------------------------------------------------------------

/// `t` is a closed, well-sorted formula of `sig` in the fragment.
pub open spec fn fwf(sig: Sig, t: Term) -> bool {
    in_fragment(t) && wf_formula(sig, view(sig, t))
}

/// `t` is a closed, well-sorted term of `sig` in the fragment (of any sort).
pub open spec fn closed_term(sig: Sig, t: Term) -> bool {
    in_fragment(t) && sort_of(sig, Map::empty(), view(sig, t)) is Some
}

/// In every well-formed interpretation of `sig`, `psi` has the truth value of `phi` (if `pol`)
/// or of its negation (if `!pol`).
pub open spec fn equiv_pol(sig: Sig, phi: STerm, psi: STerm, pol: bool) -> bool {
    forall|I: Interp| #![trigger holds(sig.dt, I, psi)]
        wf_interp(sig, I) ==> (holds(sig.dt, I, psi) == (holds(sig.dt, I, phi) == pol))
}

/// `r` is a correct NNF of `t` with polarity `pol` (`r` means `t` if `pol`, `(not t)` otherwise),
/// for terms in the verified fragment. This is the invariant of the NNF cache and the
/// postcondition of the verified NNF.
pub open spec fn nnf_rel(sig: Sig, t: Term, r: Term, pol: bool) -> bool {
    fwf(sig, t) ==> fwf(sig, r) && equiv_pol(sig, view(sig, t), view(sig, r), pol)
}

/// `view` unfolds one step: every child of a term has a smaller depth, so the guards in
/// `view_child` and `view_seq` pass.
pub proof fn lemma_view_child(sig: Sig, t: Term, i: int)
    requires
        0 <= i < children(repr_of(t)).len(),
    ensures
        view_child(sig, children(repr_of(t))[i], depth(t)) == view(sig, children(repr_of(t))[i]),
{
    broadcast use axiom_depth;
    assert(depth(children(repr_of(t))[i]) < depth(t));
}

/// Indexing into `view_seq` for the arguments of `t`.
pub proof fn lemma_view_seq_index(sig: Sig, t: Term, ts: Seq<Term>, n: int)
    requires
        ts.len() <= children(repr_of(t)).len(),
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] ts[i] == children(repr_of(t))[i],
        0 <= n <= ts.len(),
    ensures
        view_seq(sig, ts, n, depth(t)).len() == n,
        forall|i: int| #![trigger view_seq(sig, ts, n, depth(t))[i]]
            0 <= i < n ==> view_seq(sig, ts, n, depth(t))[i] == view(sig, ts[i]),
    decreases n,
{
    if n > 0 {
        lemma_view_seq_index(sig, t, ts, n - 1);
        assert(ts[n - 1] == children(repr_of(t))[n - 1]);
        lemma_view_child(sig, t, n - 1);
    }
}

/// Example of using the trust layer: the view of an allocated `(and ts)` is the conjunction
/// of the views of `ts`.
pub proof fn lemma_view_and(sig: Sig, r: Term, ts: Vec<Term>)
    requires
        repr_of(r) == ATerm::And(ts),
    ensures
        view(sig, r) == STerm::And(view_all(sig, ts@)),
{
    assert(children(repr_of(r)) == ts@);
    lemma_view_seq_index(sig, r, ts@, ts@.len() as int);
    assert(view_seq(sig, ts@, ts@.len() as int, depth(r)) =~= view_all(sig, ts@));
}

/// The view of an allocated `(= a b)` (used by `make_eq`).
pub proof fn lemma_view_eq(sig: Sig, r: Term, a: Term, b: Term)
    requires
        repr_of(r) == ATerm::Eq(a, b),
    ensures
        view(sig, r) == STerm::Eq(Box::new(view(sig, a)), Box::new(view(sig, b))),
{
    assert(children(repr_of(r)) == seq![a, b]);
    lemma_view_child(sig, r, 0);
    lemma_view_child(sig, r, 1);
}

/// Skolem freshness bridge: a name that is not interned is fresh for the declared signature, so a
/// `fresh_var` result (T-Y9) can serve as a Skolem symbol in `lemma_skolem_sig`, with
/// `S = sig.funs.dom() + sig.dt.funs.dom()`.
pub proof fn lemma_fresh_name(sig: Sig, strs: Set<Seq<char>>, c: Seq<char>)
    requires
        names_interned(sig, strs),
        !strs.contains(c),
    ensures
        !(sig.funs.dom() + sig.dt.funs.dom()).contains(Sym::Id(c, seq![])),
        sundance_spec::skolem::sig_syms_in(sig, sig.funs.dom() + sig.dt.funs.dom()),
{
}

} // verus!
