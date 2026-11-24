// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The `SolverState` trust layer.
//!
//! Everything here is **trusted**: each item is listed in `VERIFICATION_PLAN.md` (T-S1,
//! T-S2), reviewed and approved by the user (2026-11-12). The term-table items (`ss_terms`,
//! `ss_terms_ref`, and the term-table clauses of `ss_parts` and the hooks) are the 2026-11-12
//! extension of T-S1 / T-S2, pending review. So are the datatype hooks (the declaration of a
//! datatype sort, T-S3, and the datatype bookkeeping hooks under T-S2).
//!
//! `SolverState` is an opaque type to Verus. Verified code reaches its `Context` and `CNFCache`
//! through [`ss_parts`] and its `TermTable` through [`ss_terms_ref`] (T-S1), and calls
//! unverified solver code through *hooks*, one-line `external_body` wrappers whose
//! postcondition says that the cache, the term table and the `Context` only grow (T-S2). That
//! postcondition is the shim argument S3 (`VERIFICATION_PLAN.md`) made explicit: the cache's
//! and the table's fields are private and every `&mut` method of `CNFCache` (other than
//! `extend_sig`, which the hooks do not reach) and of `TermTable` ensures `grows_to`; the
//! `SolverState::terms` field is private to `solver_state.rs`, which assigns it only in
//! `SolverState::new`; the `Context` is only used to allocate terms and intern strings, and
//! declares nothing after typechecking.

use crate::solver_state::SolverState;
use crate::verified::cnf_cache::CNFCache;
use crate::verified::term_table::TermTable;
#[cfg(verus_only)]
use crate::verified::view::{arith_op, sort_view};
#[cfg(verus_only)]
use crate::verified::yaspar_spec::*;
#[cfg(verus_only)]
use sundance_spec::syntax::{DtSig, IndexV, Sym};
use vstd::prelude::*;
use yaspar_ir::ast::Sort as YSort;
use yaspar_ir::ast::{Context, DatatypeDec, Str, Term};

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSolverState(SolverState);

/// TRUSTED (T-S1): the solver's `Context` (`SolverState::context`).
pub uninterp spec fn ss_ctx(ss: SolverState) -> Context;

/// TRUSTED (T-S1): the solver's CNF cache (`SolverState::cnf_cache`).
pub uninterp spec fn ss_cache(ss: SolverState) -> CNFCache;

/// TRUSTED (T-S1): the solver's term table (`SolverState::terms`).
pub uninterp spec fn ss_terms(ss: SolverState) -> TermTable;

/// TRUSTED (T-S1): the two fields, borrowed mutably. The other fields (the term table) are
/// unchanged.
#[verifier::external_body]
#[inline(always)]
pub fn ss_parts(ss: &mut SolverState) -> (r: (&mut Context, &mut CNFCache))
    ensures
        *r.0 == ss_ctx(*old(ss)),
        *r.1 == ss_cache(*old(ss)),
        ss_ctx(*final(ss)) == *final(r.0),
        ss_cache(*final(ss)) == *final(r.1),
        ss_terms(*final(ss)) == ss_terms(*old(ss)),
{
    (&mut ss.context, &mut ss.cnf_cache)
}

/// TRUSTED (T-S1): the cache, borrowed.
#[verifier::external_body]
#[inline(always)]
pub fn ss_cache_ref(ss: &SolverState) -> (r: &CNFCache)
    ensures
        *r == ss_cache(*ss),
{
    &ss.cnf_cache
}

/// TRUSTED (T-S1): the term table, borrowed.
#[verifier::external_body]
#[inline(always)]
pub fn ss_terms_ref(ss: &SolverState) -> (r: &TermTable)
    ensures
        *r == ss_terms(*ss),
{
    ss.terms()
}

/// The term table has only grown (if its invariant held before).
pub open spec fn ss_terms_grow(a: SolverState, b: SolverState) -> bool {
    ss_terms(a).inv() ==> ss_terms(a).grows_to(&ss_terms(b))
}

/// The solver state has only grown: the cache grew (same signatures, more literals), the
/// `Context` declares the same signature, and its interned strings only grew.
pub open spec fn ss_grows(a: SolverState, b: SolverState) -> bool {
    &&& ss_cache(a).grows_to(&ss_cache(b))
    &&& ctx_sig(ss_ctx(b)) == ctx_sig(ss_ctx(a))
    &&& interned(ss_ctx(a)).subset_of(interned(ss_ctx(b)))
}

/// TRUSTED (T-S2): `SolverState::insert_predecessor` (term registration in the e-graph) only
/// grows the solver state and the term table.
#[verifier::external_body]
#[inline(always)]
pub fn ss_insert_predecessor(ss: &mut SolverState, t: &Term, from_quantifier: bool)
    requires
        ss_cache(*old(ss)).inv(),
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_terms_grow(*old(ss), *final(ss)),
{
    ss.insert_predecessor(t, None, None, from_quantifier);
}

/// The solver state changed only outside the cache and the term table: the `Context` declares
/// the same signature, and its interned strings only grew. (Datatype bookkeeping, statistics, and
/// allocation of terms and strings.)
pub open spec fn ss_frame(a: SolverState, b: SolverState) -> bool {
    &&& ss_cache(b) == ss_cache(a)
    &&& ss_terms(b) == ss_terms(a)
    &&& ctx_sig(ss_ctx(b)) == ctx_sig(ss_ctx(a))
    &&& interned(ss_ctx(a)).subset_of(interned(ss_ctx(b)))
}

/// The tester symbol `(_ is C)` of the constructor named `c`.
pub open spec fn tester_sym(c: Seq<char>) -> Sym {
    Sym::Id(seq!['i', 's'], seq![IndexV::Sym(c)])
}

/// The (possibly monomorphized) declaration `dec` lists the constructors of datatype `d` of `dt`,
/// in order, with their names, testers and selector names. No constructor or selector is named
/// like an interpreted `Int` operator.
pub open spec fn dec_matches(dt: DtSig, d: Sym, dec: DatatypeDec) -> bool {
    &&& dt.dts.contains_key(d)
    &&& dec.constructors@.len() == dt.dts[d].len()
    &&& forall|k: int| #![trigger dec.constructors@[k]]
        0 <= k < dec.constructors@.len() ==> {
            let c = dec.constructors@[k];
            let decl = dt.dts[d][k];
            &&& decl.name == Sym::Id(str_chars(c.ctor), seq![])
            &&& decl.tester == tester_sym(str_chars(c.ctor))
            &&& arith_op(str_chars(c.ctor)) is None
            &&& decl.selectors.len() == c.args@.len()
            &&& forall|j: int| #![trigger c.args@[j]]
                0 <= j < c.args@.len() ==> {
                    &&& decl.selectors[j] == Sym::Id(str_chars(c.args@[j].0), seq![])
                    &&& arith_op(str_chars(c.args@[j].0)) is None
                }
        }
}

/// TRUSTED (T-S3): the declaration of the datatype sort `sort` (`datatype_info.datatypes`, keyed
/// by the sort's name, monomorphized to `sort`), or `None` if `sort` is not a datatype. If it is
/// one, `sort` is the view of a declared datatype `d`, and the declaration lists `d`'s
/// constructors as `ctx_sig` does (`dec_matches`). Monomorphization only allocates sorts.
#[verifier::external_body]
#[inline(always)]
pub fn ss_datatype_dec(ss: &mut SolverState, sort: &YSort) -> (r: Option<DatatypeDec>)
    ensures
        ss_frame(*old(ss), *final(ss)),
        r matches Some(dec) ==> {
            let sig = ctx_sig(ss_ctx(*final(ss)));
            &&& sort_view(sig, *sort) is Datatype
            &&& dec_matches(sig.dt, sort_view(sig, *sort)->Datatype_0, dec)
        },
{
    use yaspar_ir::ast::Monomorphization;
    let dec = ss.datatype_info.datatypes.get(sort.sort_name()).cloned()?;
    Some(
        dec.monomorphize(sort, ss)
            .expect("type invariant violation: datatype fails to monomorphize"),
    )
}

/// TRUSTED (T-S2): marks `t`'s datatype axioms as applied (`datatype_axioms_applied`); `false`
/// if they already were.
#[verifier::external_body]
#[inline(always)]
pub fn ss_mark_dt_axioms(ss: &mut SolverState, t: &Term) -> (r: bool)
    ensures
        ss_frame(*old(ss), *final(ss)),
{
    ss.datatype_axioms_applied.insert(t.uid())
}

/// TRUSTED (T-S2): records `t`'s constructor in `term_constructors`, if it has no entry yet
/// (`add_to_term_constructors`; allocates the tester of a constructor application).
#[verifier::external_body]
#[inline(always)]
pub fn ss_note_constructor(ss: &mut SolverState, t: &Term)
    ensures
        ss_frame(*old(ss), *final(ss)),
{
    if !ss.term_constructors.contains_key(&t.uid()) {
        crate::datatypes::axioms::add_to_term_constructors(ss, t);
    }
}

/// `sort` is a recursive datatype (`datatype_info.recursive_sorts`). Read-only, and only a
/// heuristic: it decides which axioms are deferred.
#[verifier::external_body]
#[inline(always)]
pub fn ss_is_recursive_sort(ss: &SolverState, sort: &YSort) -> (r: bool) {
    ss.datatype_info.recursive_sorts.contains(sort.sort_name())
}

/// `f` names a constructor of some datatype (`datatype_info.constructors`). Read-only.
#[verifier::external_body]
#[inline(always)]
pub fn ss_is_constructor(ss: &SolverState, f: &Str) -> (r: bool) {
    ss.datatype_info.constructors.contains_key(f)
}

/// The uids of the testers of `dec`'s base-case constructors, if there is a recursive datatype
/// (for the decision heuristic). Read-only.
#[verifier::external_body]
#[inline(always)]
pub fn ss_base_case_uids(ss: &SolverState, dec: &DatatypeDec, testers: &Vec<Term>) -> (r: Vec<u64>) {
    crate::datatypes::axioms::base_case_uids(ss, dec, testers)
}

/// TRUSTED (T-S2): records the literals of the base-case testers for the decision heuristic
/// (`base_case_tester_lits`).
#[verifier::external_body]
#[inline(always)]
pub fn ss_push_base_case_lits(ss: &mut SolverState, uids: Vec<u64>)
    ensures
        ss_frame(*old(ss), *final(ss)),
{
    crate::datatypes::axioms::push_base_case_lits(ss, uids)
}

/// TRUSTED (T-S2): records the selector applications `sels` of `t` (constructor `c`) at the
/// recursive positions as `t`'s children in `term_constructors`, for the occurs check
/// (`axioms::note_rec_children`).
#[verifier::external_body]
#[inline(always)]
pub fn ss_note_rec_children(ss: &mut SolverState, t: &Term, c: &Str, sels: &Vec<Term>)
    ensures
        ss_frame(*old(ss), *final(ss)),
{
    crate::datatypes::axioms::note_rec_children(ss, t, c, sels)
}

/// TRUSTED (T-S2): statistics (`stat_dt_splits`).
#[verifier::external_body]
#[inline(always)]
pub fn ss_stat_dt_split(ss: &mut SolverState)
    ensures
        ss_frame(*old(ss), *final(ss)),
{
    ss.stat_dt_splits += 1;
}

/// TRUSTED (T-S2): statistics (`stat_dt_constructor_ax`).
#[verifier::external_body]
#[inline(always)]
pub fn ss_stat_dt_constructor(ss: &mut SolverState)
    ensures
        ss_frame(*old(ss), *final(ss)),
{
    ss.stat_dt_constructor_ax += 1;
}

/// TRUSTED (T-S2): statistics (`stat_dt_accessor_ax`).
#[verifier::external_body]
#[inline(always)]
pub fn ss_stat_dt_accessor(ss: &mut SolverState)
    ensures
        ss_frame(*old(ss), *final(ss)),
{
    ss.stat_dt_accessor_ax += 1;
}

/// The eager `(=> (_ is C) t) (= t (C (sel_1 t) ...)))` axioms of every constructor (without
/// `--lazy-dt`). Not trusted: `--lazy-dt` is always on (S11), so verified code calls this only
/// on a path its precondition `lazy_dt` excludes.
#[verifier::external_body]
#[inline(always)]
pub fn ss_eager_ctor_selectors(
    ss: &mut SolverState,
    t: &Term,
    sort: &YSort,
    dec: &DatatypeDec,
    ddsmt: bool,
    lazy_dt: bool,
) -> (r: Vec<Vec<i32>>)
    requires
        false,
{
    crate::datatypes::axioms::learn_ctors_selector_clauses(ss, t, sort, dec, ddsmt, lazy_dt)
}

/// The side constraints as the unverified traversal computes them
/// (`preprocess::check_for_function_bool`). Not trusted: `--ddsmt` is outside the verified
/// configuration, so verified code calls this only on a path its precondition `!ddsmt` excludes.
#[verifier::external_body]
#[inline(always)]
pub fn ss_unverified_side(
    ss: &mut SolverState,
    t: &Term,
    from_quantifier: bool,
    ddsmt: bool,
    lazy_dt: bool,
) -> (r: Vec<Vec<i32>>)
    requires
        false,
{
    crate::preprocess::check_for_function_bool(t, ss, from_quantifier, ddsmt, lazy_dt)
}

/// The `--ddsmt` constraints of a quantifier (`preprocess::ddsmt_quantifier_constraints`). Not
/// trusted: `--ddsmt` is outside the verified configuration, so verified code calls this only
/// on a path its precondition `!ddsmt` excludes.
#[verifier::external_body]
#[inline(always)]
pub fn ss_ddsmt_quantifier(
    ss: &mut SolverState,
    t: &Term,
    from_quantifier: bool,
    lazy_dt: bool,
) -> (r: Vec<Vec<i32>>)
    requires
        false,
{
    crate::preprocess::ddsmt_quantifier_constraints(t, ss, from_quantifier, lazy_dt)
}

} // verus!
