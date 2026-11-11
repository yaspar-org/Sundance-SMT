// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The top-level specification of Sundance.
//!
//! The solver may always answer `unknown` (timeouts, incompleteness, the
//! quantifier `sat` downgrade). Panics are allowed but are tracked as a
//! separate goal. What must never happen is a wrong `sat` or `unsat`.
//!
//! Inputs: `sig0` and `F` are the spec views of the signature and of the
//! assertions after yaspar-ir parsing, typechecking, let-elimination and
//! `define-fun` inlining. All of these are trusted.

use crate::clauses::*;
use crate::semantics::*;
use crate::skolem::*;
use crate::soundness::*;
use crate::syntax::*;
use vstd::prelude::*;

verus! {

pub enum SolveResult {
    Sat,
    Unsat,
    Unknown,
}

/// Phase 1 goal: `unsat` answers are correct.
pub open spec fn unsat_sound(sig0: Sig, F: Seq<Term>, r: SolveResult) -> bool {
    r is Unsat ==> !satisfiable(sig0, F)
}

/// Full goal: `sat` answers are also correct (phase 2; needs a model witness).
pub open spec fn result_sound(sig0: Sig, F: Seq<Term>, r: SolveResult) -> bool {
    &&& unsat_sound(sig0, F, r)
    &&& (r is Sat ==> satisfiable(sig0, F))
}

/// Ghost state the solver carries alongside its exec state: the current
/// signature (`sig0` + Skolem symbols), the literal map (mirrors
/// `CNFCache.var_map_reverse`), and every clause given to CaDiCaL so far.
pub ghost struct SolverGhost {
    pub sig: Sig,
    pub lits: LitMap,
    pub db: Seq<Clause>,
}

/// The invariant every exec function that touches the clause database must
/// maintain. It is erased at compile time, so it costs nothing at run time.
pub open spec fn solver_inv(sig0: Sig, F: Seq<Term>, g: SolverGhost) -> bool {
    &&& db_sound(sig0, F, g.sig, g.lits, g.db)
    &&& ghost_wf(sig0, F, g.sig, g.lits)
}

/// The final step of `cdcl_decision_procedure`: CaDiCaL answers UNSAT, which
/// by its trusted contract means `prop_unsat(g.db)`.
pub proof fn theorem_top_level_unsat(sig0: Sig, F: Seq<Term>, g: SolverGhost)
    requires
        solver_inv(sig0, F, g),
        prop_unsat(g.db),
    ensures
        unsat_sound(sig0, F, SolveResult::Unsat),
{
    theorem_cdcl_t_unsat_sound(sig0, F, g.sig, g.lits, g.db);
}

} // verus!
