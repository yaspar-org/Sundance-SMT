// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The `SolverState` trust layer.
//!
//! Everything here is **trusted**: each item is listed in `VERIFICATION_PLAN.md` (T-S1,
//! T-S2), reviewed and approved by the user (2026-11-12). The term-table items (`ss_terms`,
//! `ss_terms_ref`, and the term-table clauses of `ss_parts` and the hooks) are the 2026-11-12
//! extension of T-S1 / T-S2, pending review.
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
use crate::verified::yaspar_spec::*;
use vstd::prelude::*;
use yaspar_ir::ast::Sort as YSort;
use yaspar_ir::ast::{Context, Term};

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

/// TRUSTED (T-S2): the datatype axioms of a term of sort `sort` (`find_datatype_axioms`, if
/// `sort` is a datatype) only grow the solver state and the term table. The clauses are not proved.
#[verifier::external_body]
#[inline(always)]
pub fn ss_datatype_axioms(
    ss: &mut SolverState,
    t: &Term,
    sort: &YSort,
    from_quantifier: bool,
    lazy_dt: bool,
    ddsmt: bool,
) -> (r: Vec<Vec<i32>>)
    requires
        ss_cache(*old(ss)).inv(),
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_terms_grow(*old(ss), *final(ss)),
{
    if ss.datatype_info.is_datatype(sort.sort_name()) {
        crate::datatypes::axioms::find_datatype_axioms(
            t,
            sort,
            ss,
            from_quantifier,
            lazy_dt,
            ddsmt,
        )
    } else {
        vec![]
    }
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
