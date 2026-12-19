// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified driver of the Sunstone backend.
//!
//! [`solve_sunstone`] runs Sunstone's verified API: it creates the solver, connects the proof
//! tracer and the terminator, gives it the buffered input clauses ([`Glue::add_buffered_sunstone`],
//! so `solver.clauses() == glue.base()`), connects the verified [`Shell`] that owns the glue and
//! the callback code, observes the initial variables, solves, and takes the shell back. Its
//! `unsat` comes with the top-level theorem for the glue's input: the shell's type invariant gives
//! the returned glue's invariant and `returned_clauses(external_clauses_added()) == base ++
//! delivered`, Sunstone's `solve` ensures that the solver's clauses are exactly what the shell
//! returned, and its `Unsat` state means that no assignment satisfies them
//! (`lemma_bridge`, `Glue::lemma_unsat_delivered`).
//!
//! TRUSTED (T-SS1): Sunstone and `ipasir-spec`, at the pinned commit, verify with Verus, so the
//! specs of Sunstone's API that this driver relies on hold; so do Sunstone's own trusted items
//! (listed in the register, `VERIFICATION_PLAN.md`).
//!
//! The unverified pieces are hooks that claim nothing: building the callback code, recording each
//! input clause with the proof tracer, the variables to observe at the start, and debug output.
//! None of them gets `&mut` access to the glue, the shell or the solver. The caller builds the
//! solver and connects its proof tracer and terminator (S19).

use crate::cadical_propagator::{CustomExternalPropagator, PropagatorSetup};
use crate::solver_state::SolverState;
#[allow(unused_imports)]
use crate::verified::clause_queue::*;
use crate::verified::glue::Glue;
#[cfg(verus_only)]
use crate::verified::sunstone_shell::{initial_added, live_ok};
use crate::verified::sunstone_shell::{LitMirror, Live, Shell};
#[allow(unused_imports)]
use crate::verified::solver_state_spec::*;
#[allow(unused_imports)]
use crate::verified::yaspar_spec::*;
#[allow(unused_imports)]
use ipasir_spec::satisfiability::{Assignment as SAssignment, Clause as SClause};
#[allow(unused_imports)]
use ipasir_spec::satisfiability::*;
#[allow(unused_imports)]
use sundance_spec::clauses::*;
#[allow(unused_imports)]
use sundance_spec::clauses::{Assignment, Clause};
#[allow(unused_imports)]
use sundance_spec::top::SolveResult as Answer;
#[cfg(verus_only)]
use sundance_spec::top::unsat_sound;
#[allow(unused_imports)]
use sunstone::incremental::*;
#[allow(unused_imports)]
use sunstone::ExternalPropagator;
use sunstone::{SolveResult, Solver};
use vstd::prelude::*;
use yaspar_ir::ast::Term;

verus! {

/// Sunstone's answer, as the driver reports it.
pub enum Verdict {
    Sat,
    /// The verified `unsat`: the input is unsatisfiable.
    Unsat,
    /// `unsat` after an unverified clause was delivered (an arithmetic backend outside the
    /// verified configuration). Outside the verified claim.
    UnsatUnverified,
    Unknown,
}

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPropagatorSetup(PropagatorSetup);

// =================================================================================================
// Hooks into the unverified code. They claim nothing.
// =================================================================================================

/// The callback code, over the solver state.
#[verifier::external_body]
fn make_theory<'a>(ss: &'a mut SolverState, setup: PropagatorSetup) -> CustomExternalPropagator<'a> {
    CustomExternalPropagator::new(ss, setup)
}

/// Record buffered clause `c` with the proof tracer before the solver gets it: an original
/// clause of the input CNF, or a side constraint (`side`).
#[verifier::external_body]
fn record_buffered(setup: &PropagatorSetup, c: &Vec<i32>, side: bool, j: usize) {
    setup.record_buffered(c, side, j)
}

/// Debug output at the start of the search.
#[verifier::external_body]
fn report_start(n: usize) {
    crate::cadical_propagator::report_sunstone_start(n)
}

/// The variables to observe at the start (positive), registered with the proof tracer.
#[verifier::external_body]
fn initial_vars<'a>(th: &mut CustomExternalPropagator<'a>) -> Vec<i32> {
    th.sunstone_initial_vars()
}

// =================================================================================================
// The bridge from Sunstone's verdict to Sundance's
// =================================================================================================

/// Sunstone's verdict on a formula (no assumptions) in Sundance's terms.
pub proof fn lemma_bridge(f: Seq<Clause>)
    requires
        forall|a: SAssignment| !formula_satisfied(a, f),
    ensures
        prop_unsat(f),
{
    assert forall|a: Assignment| !cnf_sat(a, f) by {
        if cnf_sat(a, f) {
            let a2: SAssignment = |i: int| i >= 0 && a(i as nat);
            assert forall|j: int| 0 <= j < f.len() implies clause_satisfied(a2, #[trigger] f[j]) by {
                assert(clause_sat(a, f[j]));
                let i = choose|i: int| #![trigger f[j][i]] 0 <= i < f[j].len() && lit_true(a, f[j][i]);
                assert(lit_satisfied(a2, f[j][i]));
            }
            assert(formula_satisfied(a2, f));
        }
    }
}

// =================================================================================================
// The driver
// =================================================================================================

/// The same terms, by uid (T-Y4).
fn same_terms(a: &Vec<Term>, b: &Vec<Term>) -> (r: bool)
    ensures
        r ==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if term_uid(&a[i]) != term_uid(&b[i]) {
            return false;
        }
        proof {
            axiom_uid_injective(a@[i as int], b@[i as int]);
        }
        i = i + 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// A copy of the assertions (T-Y4: a cloned handle is the same handle).
fn clone_terms(ts: &Vec<Term>) -> (r: Vec<Term>)
    ensures
        r@ == ts@,
{
    let mut r: Vec<Term> = Vec::new();
    let mut i: usize = 0;
    while i < ts.len()
        invariant
            i <= ts@.len(),
            r@ =~= ts@.subrange(0, i as int),
        decreases ts@.len() - i,
    {
        r.push(term_clone(&ts[i]));
        i = i + 1;
    }
    r
}

/// Give every buffered clause of one buffer to the solver (before `solve()`), each recorded
/// with the proof tracer first.
fn add_all_buffered<'s, 'a>(
    glue: &mut Glue,
    solver: &mut Solver<'s, Shell<'a>>,
    ss: &SolverState,
    setup: &PropagatorSetup,
    side: bool,
)
    requires
        old(glue).inv(),
        old(glue).tracks(&ss_cache(*ss)),
        old(glue).sig() == old(glue).sig0(),
        old(solver).solver_invariant(),
        !old(solver).control().external_propagator_connected,
        old(solver).assumptions().len() == 0,
        old(solver).clauses() == old(glue).base(),
    ensures
        final(glue).inv(),
        final(glue).tracks(&ss_cache(*ss)),
        final(glue).sig() == final(glue).sig0(),
        final(glue).same_top(*old(glue)),
        final(glue).queue() == old(glue).queue(),
        final(solver).solver_invariant(),
        !final(solver).control().external_propagator_connected,
        final(solver).assumptions().len() == 0,
        final(solver).clauses() == final(glue).base(),
{
    let n = glue.buffered_len(side);
    let mut j: usize = 0;
    while j < n
        invariant
            j <= n,
            n == (if side { glue.side_buf().view().len() } else { glue.input_buf().view().len() }),
            glue.inv(),
            glue.tracks(&ss_cache(*ss)),
            glue.sig() == glue.sig0(),
            glue.same_top(*old(glue)),
            glue.queue() == old(glue).queue(),
            solver.solver_invariant(),
            !solver.control().external_propagator_connected,
            solver.assumptions().len() == 0,
            solver.clauses() == glue.base(),
        decreases n - j,
    {
        record_buffered(setup, glue.buffered(side, j), side, j);
        glue.add_buffered_sunstone(solver, ss_cache_ref(ss), side, j);
        j = j + 1;
    }
}

/// Run Sunstone on `glue`'s buffered clauses, with the callback code built from `ss` and
/// `setup` behind the verified shell. Returns the verdict and the callback code (for the
/// statistics and the post-processing), which is lost only if the shell gave up (`Unknown`).
///
/// `Unsat` comes with the top-level theorem for the glue's input (`sig0 = input_sig()`, T-Y4).
/// `allow_unverified`: deliver the arithmetic conflicts of a backend outside the verified
/// configuration (else they poison the shell). After one is delivered, `unsat` is reported as
/// `UnsatUnverified`.
///
/// The precondition `glue.tracks(ss_cache(ss))` is what `main` establishes for the CaDiCaL
/// driver too (S3): the glue was built over this solver state's cache, and nothing but the cache's
/// own methods changed the cache since.
///
/// `solver` comes from `cdcl.rs`, where `Solver::new(&[])` built it and its proof tracer and
/// terminator were connected (S19). That happens there because Verus rejects a `dyn` of a trait
/// from another crate, and both `connect_*` methods take one.
pub fn solve_sunstone<'s, 'a>(
    solver: Solver<'s, Shell<'a>>,
    glue: Glue,
    ss: &'a mut SolverState,
    setup: PropagatorSetup,
    allow_unverified: bool,
) -> (r: (Verdict, Option<CustomExternalPropagator<'a>>))
    requires
        solver.solver_invariant(),
        !solver.control().external_propagator_connected,
        solver.assumptions().len() == 0,
        solver.clauses() == glue.base(),
        glue.inv(),
        glue.tracks(&ss_cache(*old(ss))),
        glue.sig() == glue.sig0(),
        glue.base() == Seq::<Clause>::empty(),
        glue.queue().idle(),
        glue.queue().delivered() == Seq::<Clause>::empty(),
        glue.queue().emitted() == Seq::<int>::empty(),
    ensures
        r.0 is Unsat ==> unsat_sound(glue.sig0(), glue.inputs(), Answer::Unsat),
{
    let ghost g_in = glue;
    let mut glue = glue;
    let mut solver = solver;
    report_start(glue.buffered_len(false));
    // The input CNF, then its side constraints.
    add_all_buffered(&mut glue, &mut solver, ss, &setup, false);
    add_all_buffered(&mut glue, &mut solver, ss, &setup, true);
    glue.sync(ss_cache_ref(ss));
    let lm = LitMirror::from_cache(ss_cache_ref(ss));
    let inputs = clone_terms(glue.assertions());
    let ghost b0 = glue.base();
    let mut th = make_theory(ss, setup);
    let vars = initial_vars(&mut th);
    let shell = Shell::new(glue, th, lm, allow_unverified);
    let ghost added0 = initial_added(b0);
    solver.connect_external_propagator(shell);
    let mut k: usize = 0;
    while k < vars.len()
        invariant
            solver.solver_invariant(),
            solver.control().external_propagator_connected,
            solver.synced(),
            solver.assumptions().len() == 0,
            solver.clauses() == b0,
            (solver.propagator() matches Some(q) && q.external_clauses_added() == added0),
        decreases vars.len() - k,
    {
        let v = vars[k];
        if v > 0 {
            solver.add_observed_var(v);
        }
        k = k + 1;
    }
    proof {
        solver.lemma_connected();
    }
    let ghost s_pre = solver;
    let res = solver.solve();
    proof {
        solver.lemma_connected();
    }
    let ghost unsat = res is Unsat;
    proof {
        if unsat {
            assert forall|a: SAssignment| !formula_satisfied(a, solver.clauses()) by {
                if formula_satisfied(a, solver.clauses()) {
                    let l = choose|l: i32| #[trigger] solver.is_failed(l) && !lit_satisfied(a, l as int);
                    assert(s_pre.assumptions().contains(l));
                }
            }
        }
    }
    let ghost cl = solver.clauses();
    let ghost pf = solver.propagator()->Some_0;
    let q = match solver.disconnect_external_propagator() {
        Some(q) => q,
        None => {
            return (Verdict::Unknown, None);
        },
    };
    let ghost a1 = q.external_clauses_added();
    let l = match q.into_live() {
        Some(l) => l,
        None => {
            return (Verdict::Unknown, None);
        },
    };
    let Live { glue: g, theory, poisoned, tainted, .. } = l;
    // The glue that came back is about the same input.
    if !same_terms(g.assertions(), &inputs) {
        return (Verdict::Unknown, Some(theory));
    }
    proof {
        if !tainted {
            // The glue's invariant, from the shell's type invariant. `sig0` is `input_sig()` in
            // both glues (their invariants), and the inputs are the views of the same assertions.
            g.lemma_sig0();
            g_in.lemma_sig0();
            assert(g.inputs() == g_in.inputs());
            // Sunstone's guarantees about the propagator: what it had added before `solve` is a
            // prefix of what it has added now, and the solver's clauses are the old clauses plus
            // what was returned since.
            assert(a1 == pf.external_clauses_added());
            assert(added_grew(s_pre.propagator(), Some(pf)));
            assert(added0.is_prefix_of(a1));
            let r0 = returned_clauses(added0);
            let r1 = returned_clauses(a1);
            assert(r0 =~= b0);
            assert(r1 == g.base() + g.queue().delivered());
            crate::verified::sunstone_shell::lemma_returned_append(added0, a1.skip(added0.len() as int));
            assert(a1 =~= added0 + a1.skip(added0.len() as int));
            assert(returned_since(s_pre.propagator(), Some(pf)) =~= r1.skip(r0.len() as int));
            assert(r1 =~= r0 + r1.skip(r0.len() as int));
            assert(cl =~= r1);
            if unsat {
                lemma_bridge(cl);
                g.lemma_unsat_delivered();
            }
        }
    }
    let verdict = match res {
        SolveResult::Unsat => {
            if tainted {
                Verdict::UnsatUnverified
            } else {
                Verdict::Unsat
            }
        },
        SolveResult::Sat => {
            if poisoned {
                Verdict::Unknown
            } else {
                Verdict::Sat
            }
        },
        SolveResult::Unknown => Verdict::Unknown,
    };
    (verdict, Some(theory))
}



} // verus!
