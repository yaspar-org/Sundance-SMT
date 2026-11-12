// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The CaDiCaL trust layer (P1.4).
//!
//! Everything here is **trusted** (T-C1 in `VERIFICATION_PLAN.md` §2.1). CaDiCaL receives
//! clauses in two ways:
//! * directly, through `clause6` before `solve()` (the input CNF and the datatype side
//!   constraints). The ghost `added(s)` records them;
//! * as external clauses, which CaDiCaL pulls from the connected propagator during `solve()`.
//!   The propagator's [`ClauseQueue`] records them (`delivered()`), and that record is
//!   verified.
//!
//! The trusted contract is [`unsat_certificate`]: if the last `solve()` returned
//! `UNSATISFIABLE`, then `added(s)` plus the delivered external clauses are propositionally
//! unsatisfiable.
//!
//! No other channel adds clauses. Sundance's `cb_propagate` always returns `0`, so CaDiCaL
//! never asks for reason clauses. The proof tracer and the terminator only observe or stop
//! the search. Learned or forgotten clauses are consequences of the received ones.
//!
//! The wrappers are `#[inline(always)]` one-liners, so they have no run-time cost.

use crate::verified::clause_queue::*;
use cadical_sys::{CaDiCal, Status};
#[cfg(verus_only)]
use sundance_spec::clauses::*;
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCaDiCal(CaDiCal);

#[verifier::external_type_specification]
pub struct ExStatus(Status);

/// TRUSTED (T-C1): the clauses given to CaDiCaL directly (`clause6`).
pub uninterp spec fn added(s: CaDiCal) -> Seq<Clause>;

/// TRUSTED (T-C1): a new solver has received no clauses.
#[verifier::external_body]
#[inline(always)]
pub fn new() -> (r: CaDiCal)
    ensures
        added(r) == Seq::<Clause>::empty(),
{
    CaDiCal::new()
}

/// TRUSTED (T-C1): `clause6` adds the clause. CaDiCaL rejects `0` and `INT_MIN` literals.
#[verifier::external_body]
#[inline(always)]
pub fn add_clause(s: &mut CaDiCal, c: &[i32])
    requires
        lits_ok(c@),
    ensures
        added(*final(s)) == added(*old(s)).push(clause_of(c@)),
{
    s.clause6(c)
}

/// TRUSTED (T-C1): `solve()` gives no clauses directly (external clauses come through the
/// queue).
#[verifier::external_body]
#[inline(always)]
pub fn solve(s: &mut CaDiCal) -> (r: Status)
    ensures
        added(*final(s)) == added(*old(s)),
{
    s.solve()
}

/// TRUSTED (T-C1): CaDiCaL is sound. Returns whether the last `solve()` returned
/// `UNSATISFIABLE` (CaDiCaL's `status()`); if it did, the clauses CaDiCaL received are
/// propositionally unsatisfiable.
///
/// The caller must pass the queue of the propagator connected to `s`. Sundance connects
/// exactly one propagator per CaDiCaL instance, and only `cdcl_decision_procedure` calls
/// this (P1.8).
#[verifier::external_body]
#[inline(always)]
pub fn unsat_certificate(s: &CaDiCal, q: &ClauseQueue) -> (r: bool)
    ensures
        r ==> prop_unsat(added(*s) + q.delivered()),
{
    let _ = q;
    s.status() == Status::UNSATISFIABLE
}

/// What the trust layer gives the top level (used in P1.8, verified): an `UNSATISFIABLE`
/// answer makes the clauses Sundance added or queued propositionally unsatisfiable. The ghost
/// database then follows by weakening (`lemma_prop_unsat_weaken`), since it includes them.
#[inline(always)]
pub fn cadical_unsat(s: &CaDiCal, q: &ClauseQueue) -> (r: bool)
    requires
        q.wf(),
    ensures
        r ==> prop_unsat(added(*s) + q.queued()),
{
    let r = unsat_certificate(s, q);
    proof {
        if r {
            q.lemma_unsat_transfer(added(*s));
        }
    }
    r
}

} // verus!
