// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The state of the incremental arithmetic backend (verified): [`LiraIncrementalState`], a
//! persistent `LIRASolver` kept in sync with the SAT trail (see `incremental_solver/lira.rs` for
//! how it maps onto the simplex).
//!
//! **What is verified.** Every conflict the backend reports is a [`Refutation`] whose claims are
//! those of the backend's [`Forms`] (`ref_ok`):
//! * every literal it cites, with its relation, is a relation the forms built for that literal's
//!   constraint (`links_has`), so it holds whenever the constraint does (`Forms::lemma_link_val`);
//! * the permanent relations it relies on are the forms' quotient rows' (`Forms::lemma_perms_val`);
//! * no slack of its definitions is a free, quotient or opaque variable (`slacks_fixed`): each one
//!   is allocated as a slack, or is the seed row's (id `1`, never allocated).
//!
//! The invariant (`LiraIncrementalState::inv`) says the same of the basis: of every literal
//! reason it holds (`Basis::lit_rels`), of its permanent relations and of its definitions. It
//! holds because the only bounds with a claim go in through `Basis::assert_rel`, here, with a
//! relation the forms built: a pushed constraint's (`Forms::relation`, then `prepare`), or a
//! quotient row's (`QuotRow::bound_rels`). The only definitions come from `LRASolver::add_relation`
//! here, with a slack from `Forms::fresh_slack` or a quotient row's. The search does not change any
//! of it (`lira_solve`, `lra_partial_solve`, T-A2).
//!
//! The bookkeeping that carries no claim (which literals are active, the model variables, the
//! slack cache, the partial-check counter) is an opaque [`Book`] behind wrappers that promise
//! nothing; a cached slack is checked against the basis's definition before it is used
//! (`Basis::def_matches`).

use crate::arithmetic::incremental_solver::{ArithConstraint, ArithExpr, VarId};
use crate::arithmetic::lia::bounds::Bounds;
use crate::arithmetic::lia::config::SolverConfig;
use crate::arithmetic::lia::linear_system::{Constraint, Mon, Rel};
use crate::arithmetic::lia::lira_solver::LIRASolver;
use crate::arithmetic::lia::qdelta::QDelta;
use crate::arithmetic::lia::solver_result::{SolverError, SolverResult};
use crate::arithmetic::lia::tableau::TableauKind;
use crate::arithmetic::lia::types::Rational;
use crate::arithmetic::lia::variables::{Owner, Var, VarInfo, VarType};
use crate::debug_println;
use crate::utils::{DeterministicHashMap, DeterministicHashSet};
#[cfg(verus_only)]
use crate::verified::basis::Def;
use crate::verified::basis::{
    Basis, NormRel, Prepared, Refutation, copy_terms, prepare, solver_error,
};
use crate::verified::dashu_spec::*;
#[cfg(verus_only)]
use crate::verified::lira_forms::o_grows;
use crate::verified::lira_forms::{Forms, QuotRow};
#[cfg(verus_only)]
use crate::verified::lira_forms::{rows_ok, slack_alloc};
use crate::verified::lira_solver_spec::*;
#[cfg(verus_only)]
use crate::verified::lira_vars::Origin;
#[cfg(verus_only)]
use crate::verified::translation::{con_view, opt_view};
use dashu::integer::IBig;
use dashu::rational::RBig;
#[cfg(verus_only)]
use sundance_spec::rel::RelV;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The claims
// ---------------------------------------------------------------------------

/// `x`, a literal and a relation, is a relation the forms built for that literal's constraint.
pub open spec fn links_has(f: Forms, x: (i32, RelV<Var>)) -> bool {
    exists|k: int| #![trigger f.links()[k]] 0 <= k < f.links().len() && f.links()[k].0 == x.0 && f.links()[k].2 == x.1
}

/// Every slack of `defs` is allocated as a slack, or is one of the ids the allocator never
/// allocates (the seed row's). Unlike `slacks_ok`, this survives allocation.
pub open spec fn slacks_fixed(defs: Seq<Def>, o: Map<usize, Origin>) -> bool {
    forall|k: int|
        0 <= k < defs.len() ==> if o.contains_key((#[trigger] defs[k]).0.id) {
            o[defs[k].0.id] is Slack
        } else {
            defs[k].0.id < 2
        }
}

/// **The claims of a conflict are the forms'**: its cited literals' relations, its permanent
/// relations and its definitions' slacks.
pub open spec fn ref_ok(f: Forms, c: Refutation) -> bool {
    &&& forall|k: int| 0 <= k < c.cites_s().len() ==> links_has(f, #[trigger] c.cites_s()[k])
    &&& c.perms_s().subset_of(f.perms())
    &&& slacks_fixed(c.defs_s(), f.origins())
}

/// The forms `f1` extend `f0`: more relations built, more permanent relations, more variables.
pub open spec fn forms_extend(f0: Forms, f1: Forms) -> bool {
    &&& f0.links().is_prefix_of(f1.links())
    &&& f0.perms().subset_of(f1.perms())
    &&& o_grows(f0.origins(), f1.origins())
}

proof fn lemma_links_has_grow(f0: Forms, f1: Forms, x: (i32, RelV<Var>))
    requires
        links_has(f0, x),
        f0.links().is_prefix_of(f1.links()),
    ensures
        links_has(f1, x),
{
    let k = choose|k: int| #![trigger f0.links()[k]] 0 <= k < f0.links().len() && f0.links()[k].0 == x.0 && f0.links()[k].2 == x.1;
    assert(f1.links()[k] == f0.links()[k]);
}

proof fn lemma_slacks_fixed_grow(defs: Seq<Def>, f0: Forms, f1: Forms)
    requires
        slacks_fixed(defs, f0.origins()),
        o_grows(f0.origins(), f1.origins()),
        f1.inv(),
    ensures
        slacks_fixed(defs, f1.origins()),
{
    f1.lemma_reserved();
    assert forall|k: int| 0 <= k < defs.len() implies if f1.origins().contains_key((#[trigger] defs[k]).0.id) {
        f1.origins()[defs[k].0.id] is Slack
    } else {
        defs[k].0.id < 2
    } by {
        let id = defs[k].0.id;
        if f0.origins().contains_key(id) {
            assert(f1.origins().contains_key(id) && f1.origins()[id] == f0.origins()[id]);
        } else if f1.origins().contains_key(id) {
            assert(id >= 2);
        }
    }
}

proof fn lemma_ref_ok_grow(f0: Forms, f1: Forms, c: Refutation)
    requires
        ref_ok(f0, c),
        forms_extend(f0, f1),
        f1.inv(),
    ensures
        ref_ok(f1, c),
{
    assert forall|k: int| 0 <= k < c.cites_s().len() implies links_has(f1, #[trigger] c.cites_s()[k]) by {
        lemma_links_has_grow(f0, f1, c.cites_s()[k]);
    }
    lemma_slacks_fixed_grow(c.defs_s(), f0, f1);
}

/// `slacks_fixed` keeps holding when a definition with an allocated slack is added.
proof fn lemma_slacks_fixed_push(defs: Seq<Def>, d: Def, o: Map<usize, Origin>)
    requires
        slacks_fixed(defs, o),
        slack_alloc(o, d.0),
    ensures
        slacks_fixed(defs.push(d), o),
{
    assert forall|k: int| 0 <= k < defs.push(d).len() implies if o.contains_key((#[trigger] defs.push(d)[k]).0.id) {
        o[defs.push(d)[k].0.id] is Slack
    } else {
        defs.push(d)[k].0.id < 2
    } by {
        if k < defs.len() {
            assert(defs.push(d)[k] == defs[k]);
        }
    }
}

// ---------------------------------------------------------------------------
// The bookkeeping (opaque)
// ---------------------------------------------------------------------------

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBook(Book);

#[verifier::external_body]
fn book_new() -> Book {
    Book::new()
}

/// Whether `lit`'s constraint is asserted (`active_lits`).
#[verifier::external_body]
fn book_is_active(b: &Book, lit: i32) -> bool {
    b.active_lits.contains(&lit)
}

/// `lit`'s constraint is asserted, at the current decision level.
#[verifier::external_body]
fn book_push_lit(b: &mut Book, lit: i32) {
    b.active_lits.insert(lit);
    b.lits_by_level.last_mut().expect("lira-inc: no decision level").push(lit);
}

#[verifier::external_body]
fn book_new_level(b: &mut Book) {
    b.lits_by_level.push(Vec::new());
}

/// Forget the literals pushed above `level`.
#[verifier::external_body]
fn book_backtrack(b: &mut Book, level: usize) {
    for lit in b.lits_by_level.drain(level + 1..).flatten() {
        b.active_lits.remove(&lit);
    }
}

#[verifier::external_body]
fn book_mark_model(b: &mut Book, v: VarId) {
    b.model_vars.insert(v);
}

/// One more constraint pushed since the last check.
#[verifier::external_body]
fn book_note_push(b: &mut Book) {
    b.pending_partial += 1;
}

#[verifier::external_body]
fn book_reset_partial(b: &mut Book) {
    b.pending_partial = 0;
}

/// Whether enough constraints were pushed since the last check for a partial check to run (and
/// if so, the count starts again).
#[verifier::external_body]
fn book_partial_due(b: &mut Book) -> bool {
    if b.pending_partial < PARTIAL_CHECK_ASSERTION_BATCH {
        return false;
    }
    b.pending_partial = 0;
    true
}

/// The cached definition index of the form `terms`, if any.
#[verifier::external_body]
fn slack_get(b: &Book, terms: &[Mon<RBig>]) -> Option<usize> {
    b.slacks.get(&slack_key(terms)).copied()
}

#[verifier::external_body]
fn slack_insert(b: &mut Book, terms: &[Mon<RBig>], k: usize) {
    b.slacks.insert(slack_key(terms), k);
}

/// Debug output: a conflict found while pushing.
#[verifier::external_body]
fn log_pending(c: &Refutation) {
    debug_println!(21, 0, "[lira-inc] pending conflict {:?}", c.clause());
}

/// Debug output: a constraint pushed.
#[verifier::external_body]
fn log_pushed(lit: i32, var: Var, level: usize) {
    debug_println!(21, 0, "[lira-inc] pushed constraint lit={} on {:?} at level {}", lit, var, level);
}

#[verifier::external_body]
fn log_level(level: usize) {
    debug_println!(21, 0, "[lira-inc] new decision level {}", level);
}

#[verifier::external_body]
fn log_backtrack(level: usize) {
    debug_println!(21, 0, "[lira-inc] backtrack to level {}", level);
}

/// A crossing cannot happen on a permanent slack: it is dedicated to its row, carries only its
/// bounds, and they are consistent.
#[verifier::external_body]
fn check_no_crossing(c: &Option<Refutation>) {
    debug_assert!(c.is_none(), "bound crossed on permanent slack");
}

/// The definitional rows alone are never contradictory.
#[verifier::external_body]
fn check_nonempty(clause: &Vec<i32>) {
    assert!(!clause.is_empty(), "lira-inc: empty unsat core (definitional rows alone are contradictory)");
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn seed_failed(e: SolverError) -> (r: Basis)
    ensures
        false,
{
    panic!("failed to build seed LRA solver: {}", e.0)
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn reassert_failed(e: SolverError)
    ensures
        false,
{
    panic!("lira-inc: re-asserting bound failed: {}", e.0)
}

/// `v` in reverse order.
fn reversed<T>(v: Vec<T>) -> (r: Vec<T>)
    ensures
        r@.len() == v@.len(),
        forall|i: int| 0 <= i < v@.len() ==> #[trigger] r@[i] == v@[v@.len() - 1 - i],
{
    let mut v = v;
    let ghost v0 = v@;
    let mut r: Vec<T> = Vec::new();
    while v.len() > 0
        invariant
            v@.len() + r@.len() == v0.len(),
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i] == v0[i],
            forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] == v0[v0.len() - 1 - i],
        decreases v@.len(),
    {
        match v.pop() {
            Some(x) => r.push(x),
            None => {},
        }
    }
    r
}

// ---------------------------------------------------------------------------
// The state
// ---------------------------------------------------------------------------

/// A permanent (definitional) quotient row `slack = Σ terms` (built by [`Forms`]), the `form`-th
/// definition of the basis, with the bounds `lower ≤ slack ≤ upper`.
pub struct PermanentRow {
    row: QuotRow,
    form: usize,
}

/// Both relations of every row are permanent relations of `perms`.
spec fn perm_rows_ok(rows: Seq<PermanentRow>, perms: Set<RelV<Var>>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> perms.contains((#[trigger] rows[i]).row.lower_s()) && perms.contains(rows[i].row.upper_s())
}

/// The outcome of a full check.
pub enum LiraCheck {
    /// A model (the `sat` path).
    Sat(Model),
    /// A resource limit was hit.
    Unknown,
    /// A conflict.
    Unsat(Refutation),
}

/// The outcome of a partial check (the rational relaxation of the current trail).
pub enum LiraPartial {
    /// The check did not run.
    Unchanged,
    Sat,
    Unsat(Refutation),
}

/// Incremental LIRA backend: a persistent [`LIRASolver`] driven by push/pop of constraints keyed
/// by SAT literal. See the module docs of `incremental_solver/lira.rs` for the mapping onto the
/// incremental solver.
pub struct LiraIncrementalState {
    /// The persistent underlying solver.
    solver: LIRASolver,
    /// The affine form of each [`VarId`] over internal [`Var`]s, the allocator of the internal
    /// vars (free vars, quotients, opaque `div`/`mod` vars and slacks share its ids), and the
    /// quotient and opaque `div`/`mod` caches (verified, `verified/lira_forms.rs`).
    forms: Forms,
    /// A conflict found while pushing (a bound crossing the opposite one, or a constraint
    /// infeasible on its own), with the decision level it was found at. Reported by the next
    /// check; cleared by backtracking below that level.
    pending_conflict: Option<(Refutation, usize)>,
    /// `permanent_by_level[l]`: permanent rows whose bounds' trail entries live at level `l`;
    /// re-asserted at the surviving level when a backtrack relaxes them.
    permanent_by_level: Vec<Vec<PermanentRow>>,
    /// Current SAT decision level.
    sat_level: usize,
    /// `lra_tokens[l]` is the LRA solver's backtracking level captured at the `l → l+1`
    /// decision-level boundary; replayed by `notify_backtrack`.
    lra_tokens: Vec<usize>,
    /// The active literals by level, the model variables, the slack cache and the partial-check
    /// counter.
    book: Book,
}

impl LiraIncrementalState {
    /// The backend's forms.
    pub closed spec fn forms_s(&self) -> Forms {
        self.forms
    }

    /// The simplex basis.
    pub closed spec fn basis_s(&self) -> Basis {
        lira_basis(self.solver)
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.forms.inv()
        &&& self.basis_s().inv()
        &&& forall|x: (i32, RelV<Var>)| #[trigger] self.basis_s().lit_rels().contains(x) ==> links_has(self.forms, x)
        &&& self.basis_s().perms().subset_of(self.forms.perms())
        &&& slacks_fixed(self.basis_s().defs(), self.forms.origins())
        &&& self.pending_conflict matches Some(p) ==> ref_ok(self.forms, p.0)
        &&& self.permanent_by_level@.len() == self.sat_level + 1
        &&& self.lra_tokens@.len() == self.sat_level
        &&& forall|l: int| 0 <= l < self.permanent_by_level@.len() ==> perm_rows_ok(#[trigger] self.permanent_by_level@[l]@, self.forms.perms())
    }

    /// The forms are well formed.
    pub proof fn lemma_forms_inv(&self)
        requires
            self.inv(),
        ensures
            self.forms_s().inv(),
    {
    }

    /// The parts of the invariant about the solver, the pending conflict and the permanent rows
    /// survive the forms growing.
    proof fn lemma_inv_forms(a: Self, b: Self)
        requires
            a.inv(),
            b.forms.inv(),
            forms_extend(a.forms, b.forms),
            b.solver == a.solver,
            b.pending_conflict == a.pending_conflict,
            b.permanent_by_level == a.permanent_by_level,
            b.sat_level == a.sat_level,
            b.lra_tokens == a.lra_tokens,
        ensures
            b.inv(),
    {
        assert forall|x: (i32, RelV<Var>)| #[trigger] b.basis_s().lit_rels().contains(x) implies links_has(b.forms, x) by {
            lemma_links_has_grow(a.forms, b.forms, x);
        }
        lemma_slacks_fixed_grow(a.basis_s().defs(), a.forms, b.forms);
        if let Some(p) = b.pending_conflict {
            lemma_ref_ok_grow(a.forms, b.forms, p.0);
        }
        assert forall|l: int| 0 <= l < b.permanent_by_level@.len() implies perm_rows_ok(#[trigger] b.permanent_by_level@[l]@, b.forms.perms()) by {
            assert(perm_rows_ok(a.permanent_by_level@[l]@, a.forms.perms()));
        }
    }

    /// A fresh incremental solver, using `config` for the underlying [`LIRASolver`].
    ///
    /// The solver is seeded with a single inert dummy relation `s = d` over two unbounded
    /// variables (ids `1` and `0`), so the sparse tableau exists (a 0×0 tableau cannot be
    /// constructed) and every real relation is added via `add_relation`. The dummy slack and
    /// variable are unbounded, appear only in the dummy row, are never mapped to a `VarId`, and
    /// so never affect feasibility or the reported model.
    pub fn with_config(config: SolverConfig) -> (r: Self)
        ensures
            r.inv(),
            r.forms_s().vdefs().len() == 0,
            r.forms_s().links().len() == 0,
    {
        let dummy_nonbasic = Var { id: 0, typ: VarType::Int };
        let dummy_slack = Var { id: 1, typ: VarType::Int };
        let mut basic: Vec<VarInfo<QDelta>> = Vec::new();
        basic.push(VarInfo { var: dummy_slack, val: QDelta::zero_value(), bounds: Bounds { lower: None, upper: None }, owner: Owner::Basic(0) });
        let mut non_basic: Vec<VarInfo<QDelta>> = Vec::new();
        non_basic.push(
            VarInfo { var: dummy_nonbasic, val: QDelta::zero_value(), bounds: Bounds { lower: None, upper: None }, owner: Owner::NonBasic(0) },
        );
        let mut row: Vec<RBig> = Vec::new();
        row.push(rbig_one());
        let mut equations: Vec<Vec<RBig>> = Vec::new();
        equations.push(row);
        let ghost bi = basic@;
        let basis = match Basis::from_eqs(TableauKind::Sparse, basic, non_basic, &equations) {
            Ok(b) => b,
            Err(e) => seed_failed(e),
        };
        let solver = lira_new(basis, config);
        let mut permanent_by_level: Vec<Vec<PermanentRow>> = Vec::new();
        permanent_by_level.push(Vec::new());
        let r = LiraIncrementalState {
            solver,
            forms: Forms::new(),  // internal ids 0 and 1 are the dummy seed's
            pending_conflict: None,
            permanent_by_level,
            sat_level: 0,
            lra_tokens: Vec::new(),
            book: book_new(),
        };
        proof {
            let d = r.basis_s().defs();
            assert forall|k: int| 0 <= k < d.len() implies if r.forms.origins().contains_key((#[trigger] d[k]).0.id) {
                r.forms.origins()[d[k].0.id] is Slack
            } else {
                d[k].0.id < 2
            } by {
                assert(d[k].0 == bi[k].var);
            }
            assert forall|l: int| 0 <= l < r.permanent_by_level@.len() implies perm_rows_ok(#[trigger] r.permanent_by_level@[l]@, r.forms.perms()) by {
                assert(r.permanent_by_level@[l]@.len() == 0);
            }
        }
        r
    }

    /// Assert one permanent bound, the relation `n` of the row of the `form`-th definition, on
    /// its slack, with a permanent reason.
    fn assert_perm(&mut self, slack: Var, form: usize, n: &NormRel) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
            old(self).forms.perms().contains(n.raw_s()),
        ensures
            final(self).inv(),
            final(self).forms == old(self).forms,
            final(self).sat_level == old(self).sat_level,
            final(self).permanent_by_level == old(self).permanent_by_level,
            final(self).pending_conflict == old(self).pending_conflict,
    {
        let idx = match lra_index(&self.solver, slack) {
            Some(i) => i,
            None => {
                return Err(solver_error("lira-inc: a permanent slack has no record"));
            },
        };
        let level = lra_level(&self.solver);
        let crossed = lira_basis_mut(&mut self.solver).assert_rel(idx, Some(form), n, None, level)?;
        check_no_crossing(&crossed);
        Ok(())
    }

    /// Assert the permanent bounds of `perm` at the current decision level, each with a
    /// permanent reason: its relation, `lower ≤ Σ terms` or `Σ terms ≤ upper`, over the row's own
    /// slack, built by verified code (`QuotRow::bound_rels`) and recorded by [`Forms`] as a
    /// permanent relation.
    fn assert_permanent_bounds(&mut self, perm: &PermanentRow) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
            old(self).forms.perms().contains(perm.row.lower_s()),
            old(self).forms.perms().contains(perm.row.upper_s()),
        ensures
            final(self).inv(),
            final(self).forms == old(self).forms,
            final(self).sat_level == old(self).sat_level,
            final(self).permanent_by_level == old(self).permanent_by_level,
            final(self).pending_conflict == old(self).pending_conflict,
    {
        let slack = perm.row.slack();
        let (lower, upper) = perm.row.bound_rels();
        self.assert_perm(slack, perm.form, &lower)?;
        self.assert_perm(slack, perm.form, &upper)?;
        Ok(())
    }

    /// Record `perm` at the current decision level.
    fn keep_permanent(&mut self, perm: PermanentRow)
        requires
            old(self).inv(),
            old(self).forms.perms().contains(perm.row.lower_s()),
            old(self).forms.perms().contains(perm.row.upper_s()),
        ensures
            final(self).inv(),
            final(self).forms == old(self).forms,
            final(self).sat_level == old(self).sat_level,
            final(self).pending_conflict == old(self).pending_conflict,
    {
        let ghost p0 = self.permanent_by_level@;
        let mut cur = match self.permanent_by_level.pop() {
            Some(c) => c,
            None => Vec::new(),
        };
        let ghost c0 = cur@;
        cur.push(perm);
        self.permanent_by_level.push(cur);
        proof {
            let p = self.forms.perms();
            let n = p0.len() - 1;
            assert(self.permanent_by_level@ =~= p0.subrange(0, n).push(cur));
            assert(c0 == p0[n]@);
            assert forall|l: int| 0 <= l < self.permanent_by_level@.len() implies perm_rows_ok(#[trigger] self.permanent_by_level@[l]@, p) by {
                if l < n {
                    assert(self.permanent_by_level@[l] == p0[l]);
                    assert(perm_rows_ok(p0[l]@, p));
                } else {
                    assert(perm_rows_ok(p0[n]@, p));
                    assert forall|i: int| 0 <= i < cur@.len() implies p.contains((#[trigger] cur@[i]).row.lower_s()) && p.contains(cur@[i].row.upper_s()) by {
                        if i < c0.len() {
                            assert(cur@[i] == c0[i]);
                        }
                    }
                }
            }
        }
    }

    /// Add the rows of new quotients (built by [`Forms`]), in order: each a dedicated slack row
    /// `slack = Σ terms` with permanent bounds `lower ≤ slack ≤ upper`, which cite no literal and
    /// are re-asserted after any backtrack that relaxes them.
    fn add_quot_rows(&mut self, rows: Vec<QuotRow>) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
            rows_ok(rows@, old(self).forms.perms(), old(self).forms.origins()),
        ensures
            final(self).inv(),
            final(self).forms == old(self).forms,
            final(self).sat_level == old(self).sat_level,
            final(self).pending_conflict == old(self).pending_conflict,
    {
        let ghost f = self.forms;
        let mut rest = reversed(rows);
        proof {
            assert forall|i: int| 0 <= i < rest@.len() implies f.perms().contains((#[trigger] rest@[i]).lower_s()) && f.perms().contains(
                rest@[i].upper_s(),
            ) && slack_alloc(f.origins(), rest@[i].slack_s()) by {
                assert(rest@[i] == rows@[rows@.len() - 1 - i]);
            }
        }
        while rest.len() > 0
            invariant
                f == old(self).forms,
                self.inv(),
                self.forms == f,
                self.sat_level == old(self).sat_level,
                self.pending_conflict == old(self).pending_conflict,
                rows_ok(rest@, f.perms(), f.origins()),
            decreases rest@.len(),
        {
            let ghost r0 = rest@;
            let row = match rest.pop() {
                Some(row) => row,
                None => {
                    return Ok(());
                },
            };
            proof {
                assert(row == r0[r0.len() - 1]);
                assert forall|i: int| 0 <= i < rest@.len() implies f.perms().contains((#[trigger] rest@[i]).lower_s()) && f.perms().contains(
                    rest@[i].upper_s(),
                ) && slack_alloc(f.origins(), rest@[i].slack_s()) by {
                    assert(rest@[i] == r0[i]);
                }
            }
            let form = lira_basis_ref(&self.solver).num_forms();
            // `add_relation` only reads the relation's terms; the bounds are asserted separately.
            let rel = Rel { constraint_type: Constraint::Eq, terms: copy_terms(row.terms()), constant: rbig_zero() };
            let ghost b0 = self.basis_s();
            let ghost d = (row.slack_s(), mons_view_of(rel));
            let res = lra_add_relation(&mut self.solver, rel, row.slack());
            proof {
                if res is Ok {
                    lemma_slacks_fixed_push(b0.defs(), d, f.origins());
                }
            }
            res?;
            let perm = PermanentRow { row, form };
            self.assert_permanent_bounds(&perm)?;
            self.keep_permanent(perm);
        }
        Ok(())
    }

    /// The var to bound for a normalized linear form: the variable itself for `1·x`, otherwise
    /// the form's cached slack (adding its row on first use), with the index of its definition.
    fn bounded_var(&mut self, terms: &Vec<Mon<RBig>>) -> (r: SolverResult<(Var, Option<usize>)>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).forms.links() == old(self).forms.links(),
            final(self).forms.vdefs() == old(self).forms.vdefs(),
            forms_extend(old(self).forms, final(self).forms),
            final(self).sat_level == old(self).sat_level,
            final(self).pending_conflict == old(self).pending_conflict,
    {
        // Normalized coefficients are coprime with a positive leading term, so a single term has
        // coefficient 1. Any other single term gets a slack like a longer form: bounding `x`
        // itself would be wrong.
        if terms.len() == 1 && rbig_eq(&terms[0].coeff, &rbig_one()) {
            let v = terms[0].var;
            lra_ensure_var(&mut self.solver, v)?;
            return Ok((v, None));
        }
        // A cached slack is reused only if its definition is this form (verified check,
        // `Basis::def_matches`).
        if let Some(k) = slack_get(&self.book, terms.as_slice()) {
            if let Some(slack) = lira_basis_ref(&self.solver).def_matches(k, terms.as_slice()) {
                return Ok((slack, Some(k)));
            }
        }
        let ghost s0 = *self;
        let slack = self.forms.fresh_slack();
        proof {
            Self::lemma_inv_forms(s0, *self);
        }
        let slack = slack?;
        let k = lira_basis_ref(&self.solver).num_forms();
        let rel = Rel { constraint_type: Constraint::Eq, terms: copy_terms(terms), constant: rbig_zero() };
        let ghost b0 = self.basis_s();
        let ghost d = (slack, mons_view_of(rel));
        let res = lra_add_relation(&mut self.solver, rel, slack);
        proof {
            if res is Ok {
                lemma_slacks_fixed_push(b0.defs(), d, self.forms.origins());
            }
        }
        res?;
        slack_insert(&mut self.book, terms.as_slice(), k);
        Ok((slack, Some(k)))
    }

    /// Record a conflict found while pushing, unless one is already pending.
    fn set_pending_conflict(&mut self, conflict: Refutation)
        requires
            old(self).inv(),
            ref_ok(old(self).forms, conflict),
        ensures
            final(self).inv(),
            final(self).forms == old(self).forms,
    {
        log_pending(&conflict);
        if self.pending_conflict.is_none() {
            self.pending_conflict = Some((conflict, self.sat_level));
        }
    }

    /// Register a `VarId` with the definition `def` (`None`: a free variable); see
    /// `IncrementalArithSolver::register_var`. Errors if `def` refers to an unregistered `VarId`.
    /// Verified (`Forms::register`): the form has the value of the `VarId`. New quotients' rows
    /// are added after it, in order.
    pub fn register_var(&mut self, def: Option<ArithExpr>, report_in_model: bool) -> (r: SolverResult<VarId>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).forms_s().links() == old(self).forms_s().links(),
            r matches Ok(v) ==> v as int == old(self).forms_s().vdefs().len() && final(self).forms_s().vdefs() == old(
                self,
            ).forms_s().vdefs().push(opt_view(def)),
    {
        let ghost s0 = *self;
        let mut rows: Vec<QuotRow> = Vec::new();
        proof {
            self.forms.lemma_lens();
        }
        let var_id = self.forms.register(def, &mut rows);
        proof {
            Self::lemma_inv_forms(s0, *self);
        }
        let var_id = var_id?;
        self.add_quot_rows(rows)?;
        if report_in_model {
            book_mark_model(&mut self.book, var_id);
        }
        Ok(var_id)
    }

    /// Push the constraint `c` tracked by SAT literal `lit`; see
    /// `IncrementalArithSolver::push_constraint`. Errors if either side refers to an
    /// unregistered `VarId`. A literal already active is skipped.
    pub fn push_constraint(&mut self, c: &ArithConstraint, lit: i32) -> (r: SolverResult<()>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).forms_s().vdefs() == old(self).forms_s().vdefs(),
            // At most one relation is built, for `lit` and `c`.
            old(self).forms_s().links().is_prefix_of(final(self).forms_s().links()),
            final(self).forms_s().links().len() <= old(self).forms_s().links().len() + 1,
            final(self).forms_s().links().len() == old(self).forms_s().links().len() + 1 ==> {
                &&& final(self).forms_s().links().last().0 == lit
                &&& final(self).forms_s().links().last().1 == con_view(*c)
            },
    {
        if book_is_active(&self.book, lit) {
            return Ok(());
        }
        // Verified (`Forms::relation`): `lhs ⋈ rhs` becomes the relation
        // `(lhs − rhs).terms ⋈ −(lhs − rhs).constant` over internal vars, which holds whenever the
        // constraint does. New quotients' rows are added first, in order.
        let ghost s0 = *self;
        let mut rows: Vec<QuotRow> = Vec::new();
        let raw = self.forms.relation(c, lit, &mut rows);
        proof {
            Self::lemma_inv_forms(s0, *self);
        }
        let raw = raw?;
        let ghost f1 = self.forms;
        let ghost link = (lit, con_view(*c), crate::verified::linear_rel::rel_view(raw));
        proof {
            assert(f1.links() == s0.forms.links().push(link));
            assert(f1.links()[f1.links().len() - 1] == link);
        }
        self.add_quot_rows(rows)?;
        book_push_lit(&mut self.book, lit);
        // With a conflict pending, nothing below matters: the next check reports it, and the
        // backtrack that clears it also pops this (later-pushed) literal.
        if self.pending_conflict.is_some() {
            return Ok(());
        }
        // Verified (`prepare`): a constraint with no variables left is decided by its constant;
        // otherwise it is normalized and tightened to the integer grid (all internal vars are
        // integers), and its QDelta bound(s) derived (with the δ adjustment for anything left
        // strict). A constraint with no integer solution (e.g. `2x + 2y = 1`) is a conflict on its
        // own: the rational relaxation is feasible and branch-and-bound could diverge.
        let n = match prepare(raw, lit)? {
            Prepared::Holds => {
                return Ok(());
            },
            Prepared::Conflict(conflict) => {
                proof {
                    assert(conflict.cites_s()[0] == (link.0, link.2));
                    assert(links_has(self.forms, conflict.cites_s()[0]));
                    assert forall|k: int| 0 <= k < conflict.cites_s().len() implies links_has(self.forms, #[trigger] conflict.cites_s()[k]) by {
                        assert(k == 0);
                    }
                }
                self.set_pending_conflict(conflict);
                return Ok(());
            },
            Prepared::Bounds(n) => n,
        };
        let (var, form) = self.bounded_var(n.terms())?;
        proof {
            assert(self.forms.links() == f1.links());
            assert(links_has(self.forms, (link.0, link.2)));
        }
        // Verified (`Basis::assert_rel`): each bound goes in with `lit` as its reason, unless it
        // is no tighter than the current one (whose reason stays responsible); a bound crossing
        // the opposite one is not asserted, and its conflict is returned instead.
        let idx = match lra_index(&self.solver, var) {
            Some(i) => i,
            None => {
                return Err(solver_error("lira-inc: the bounded variable has no record"));
            },
        };
        let level = lra_level(&self.solver);
        let ghost b0 = self.basis_s();
        let crossed = lira_basis_mut(&mut self.solver).assert_rel(idx, form, &n, Some(lit), level);
        proof {
            let b1 = self.basis_s();
            assert forall|x: (i32, RelV<Var>)| #[trigger] b1.lit_rels().contains(x) implies links_has(self.forms, x) by {
                if x != (lit, n.raw_s()) {
                    assert(b0.lit_rels().contains(x));
                }
            }
            assert(b1.perms() == b0.perms());
        }
        if let Some(conflict) = crossed? {
            proof {
                assert forall|k: int| 0 <= k < conflict.cites_s().len() implies links_has(self.forms, #[trigger] conflict.cites_s()[k]) by {
                    assert(self.basis_s().lit_rels().contains(conflict.cites_s()[k]));
                }
            }
            self.set_pending_conflict(conflict);
            return Ok(());
        }
        book_note_push(&mut self.book);
        log_pushed(lit, var, self.sat_level);
        Ok(())
    }

    /// Mark an already-registered `VarId` for model reporting.
    pub fn mark_model_var(&mut self, var: VarId)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).forms_s() == old(self).forms_s(),
    {
        book_mark_model(&mut self.book, var);
    }

    /// The SAT solver advanced a decision level.
    pub fn notify_new_decision_level(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).forms_s() == old(self).forms_s(),
    {
        let token = lra_new_level(&mut self.solver);
        self.lra_tokens.push(token);
        self.sat_level = self.lra_tokens.len();
        book_new_level(&mut self.book);
        let ghost p0 = self.permanent_by_level@;
        self.permanent_by_level.push(Vec::new());
        proof {
            let p = self.forms.perms();
            assert forall|l: int| 0 <= l < self.permanent_by_level@.len() implies perm_rows_ok(#[trigger] self.permanent_by_level@[l]@, p) by {
                if l < p0.len() {
                    assert(self.permanent_by_level@[l] == p0[l]);
                } else {
                    assert(self.permanent_by_level@[l]@.len() == 0);
                }
            }
        }
        log_level(self.sat_level);
    }

    /// The SAT solver backtracked to `level`: undo everything pushed above it. The bounds
    /// asserted above it are relaxed, each together with its reason (verified,
    /// `Basis::relax_above`); the permanent bounds among them are re-asserted at `level`.
    pub fn notify_backtrack(&mut self, level: usize)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).forms_s() == old(self).forms_s(),
    {
        if level >= self.sat_level {
            return;
        }
        // `lra_tokens[level]` is the LRA solver's level captured at the `level → level+1`
        // boundary; relaxing above it relaxes all bounds asserted at levels > `level`.
        let token = self.lra_tokens[level];
        if token < lra_level(&self.solver) {
            lira_basis_mut(&mut self.solver).relax_above(token);
        }
        // Any `Unsat` state refers to bounds that may just have been relaxed.
        lra_clear_unsat(&mut self.solver);
        self.lra_tokens.truncate(level);
        let clear = match &self.pending_conflict {
            Some(p) => p.1 > level,
            None => false,
        };
        if clear {
            self.pending_conflict = None;
        }
        book_backtrack(&mut self.book, level);
        let ghost p0 = self.permanent_by_level@;
        let ghost f = self.forms;
        let relaxed = self.permanent_by_level.split_off(level + 1);
        self.sat_level = level;
        proof {
            assert(self.permanent_by_level@ == p0.subrange(0, level + 1));
            assert(relaxed@ == p0.subrange(level + 1, p0.len() as int));
            assert forall|l: int| 0 <= l < self.permanent_by_level@.len() implies perm_rows_ok(#[trigger] self.permanent_by_level@[l]@, f.perms()) by {
                assert(self.permanent_by_level@[l] == p0[l]);
            }
        }
        // Permanent (definitional) bounds asserted above `level` were just relaxed; re-assert
        // them at the surviving level, in the order they were added.
        let mut levels = reversed(relaxed);
        proof {
            assert forall|l: int| 0 <= l < levels@.len() implies perm_rows_ok(#[trigger] levels@[l]@, f.perms()) by {
                assert(levels@[l] == relaxed@[relaxed@.len() - 1 - l]);
                assert(relaxed@[relaxed@.len() - 1 - l] == p0[level + 1 + relaxed@.len() - 1 - l]);
            }
        }
        while levels.len() > 0
            invariant
                f == old(self).forms,
                self.inv(),
                self.forms == f,
                self.sat_level == level,
                forall|l: int| 0 <= l < levels@.len() ==> perm_rows_ok(#[trigger] levels@[l]@, f.perms()),
            decreases levels@.len(),
        {
            let ghost l0 = levels@;
            let lv = match levels.pop() {
                Some(lv) => lv,
                None => Vec::new(),
            };
            proof {
                assert(perm_rows_ok(l0[l0.len() - 1]@, f.perms()));
                assert forall|l: int| 0 <= l < levels@.len() implies perm_rows_ok(#[trigger] levels@[l]@, f.perms()) by {
                    assert(levels@[l] == l0[l]);
                }
            }
            let mut rows = reversed(lv);
            proof {
                assert forall|i: int| 0 <= i < rows@.len() implies f.perms().contains((#[trigger] rows@[i]).row.lower_s()) && f.perms().contains(
                    rows@[i].row.upper_s(),
                ) by {
                    assert(rows@[i] == lv@[lv@.len() - 1 - i]);
                }
            }
            while rows.len() > 0
                invariant
                    f == old(self).forms,
                    self.inv(),
                    self.forms == f,
                    self.sat_level == level,
                    perm_rows_ok(rows@, f.perms()),
                decreases rows@.len(),
            {
                let ghost r0 = rows@;
                let row = match rows.pop() {
                    Some(row) => row,
                    None => {
                        break ;
                    },
                };
                proof {
                    assert(row == r0[r0.len() - 1]);
                    assert forall|i: int| 0 <= i < rows@.len() implies f.perms().contains((#[trigger] rows@[i]).row.lower_s()) && f.perms().contains(
                        rows@[i].row.upper_s(),
                    ) by {
                        assert(rows@[i] == r0[i]);
                    }
                }
                match self.assert_permanent_bounds(&row) {
                    Ok(()) => {},
                    Err(e) => reassert_failed(e),
                }
                self.keep_permanent(row);
            }
        }
        log_backtrack(level);
    }

    /// The conflict pending from a push, if any (a copy: it stays pending until a backtrack
    /// clears it).
    fn pending(&self) -> (r: Option<Refutation>)
        requires
            self.inv(),
        ensures
            r matches Some(c) ==> ref_ok(self.forms_s(), c),
    {
        match &self.pending_conflict {
            Some(p) => Some(p.0.copy()),
            None => None,
        }
    }

    /// The conflict of the solver's last conflict: the literals of the reasons of both bounds
    /// of every variable it cites (a superset of the Farkas explanation, hence still a conflict),
    /// sorted. Built by verified code (`Basis::explain`). Both checks take their conflict from
    /// here (or from [`Self::pending`]): the partial check's conflict is the rational
    /// relaxation's, the full check's that or branch-and-bound's, and both are integer conflicts
    /// of the bounds.
    fn explain_conflict(&self) -> (r: SolverResult<Refutation>)
        requires
            self.inv(),
        ensures
            r matches Ok(c) ==> ref_ok(self.forms_s(), c),
    {
        let b = lira_basis_ref(&self.solver);
        let refs = match b.last_conflict() {
            Some(refs) => refs,
            None => {
                return Err(solver_error("explain: no conflict"));
            },
        };
        let mut hints: Vec<usize> = Vec::new();
        let mut i: usize = 0;
        while i < refs.len()
            invariant
                i <= refs@.len(),
            decreases refs@.len() - i,
        {
            match lra_index(&self.solver, refs[i].var) {
                Some(h) => hints.push(h),
                None => {
                    return Err(solver_error("explain: unknown variable"));
                },
            }
            i = i + 1;
        }
        let c = b.explain(&hints)?;
        proof {
            assert forall|k: int| 0 <= k < c.cites_s().len() implies links_has(self.forms, #[trigger] c.cites_s()[k]) by {
                assert(b.lit_rels().contains(c.cites_s()[k]));
            }
        }
        check_nonempty(c.clause());
        Ok(c)
    }

    /// Check all currently-pushed constraints; see `IncrementalArithSolver::check`.
    pub fn check(&mut self) -> (r: SolverResult<LiraCheck>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).forms_s() == old(self).forms_s(),
            r matches Ok(LiraCheck::Unsat(c)) ==> ref_ok(final(self).forms_s(), c),
    {
        book_reset_partial(&mut self.book);
        if let Some(c) = self.pending() {
            return Ok(LiraCheck::Unsat(c));
        }
        match lira_solve(&mut self.solver)? {
            SolveOutcome::Feasible(m) => Ok(LiraCheck::Sat(m)),
            SolveOutcome::Infeasible => Ok(LiraCheck::Unsat(self.explain_conflict()?)),
            // Branch-and-bound hit its resource limits (`max_branch_depth` /
            // `max_lra_solve_calls`).
            SolveOutcome::Unknown => Ok(LiraCheck::Unknown),
        }
    }

    /// Check the rational relaxation only; see `IncrementalArithSolver::check_partial_trail`.
    /// It runs only after a batch of pushes. The conflict is explained like the full check's
    /// (`Self::explain_conflict`). The solve runs at the root of the branch-and-bound search (a
    /// full check closes every search it opens), which is where the basis keeps an infeasible
    /// relaxation's conflict for the explanation; an open search is an error.
    pub fn check_partial(&mut self) -> (r: SolverResult<LiraPartial>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).forms_s() == old(self).forms_s(),
            r matches Ok(LiraPartial::Unsat(c)) ==> ref_ok(final(self).forms_s(), c),
    {
        if let Some(c) = self.pending() {
            return Ok(LiraPartial::Unsat(c));
        }
        if !book_partial_due(&mut self.book) {
            return Ok(LiraPartial::Unchanged);
        }
        match lra_partial_solve(&mut self.solver)? {
            SolveOutcome::Feasible(_) => Ok(LiraPartial::Sat),
            SolveOutcome::Infeasible => Ok(LiraPartial::Unsat(self.explain_conflict()?)),
            SolveOutcome::Unknown => Ok(LiraPartial::Unchanged),
        }
    }
}

/// The terms of a relation, as relation terms.
pub open spec fn mons_view_of(r: Rel<RBig>) -> Seq<(Var, sundance_spec::rat::Rat)> {
    crate::verified::linear_rel::mons_view(r.terms@)
}

} // verus!

/// Min new constraints before `check_partial_trail` actually runs simplex.
pub(crate) const PARTIAL_CHECK_ASSERTION_BATCH: usize = 32;

/// The backend's bookkeeping, which carries no claim.
#[derive(Debug)]
pub struct Book {
    /// `VarId`s to include in the model buckets on `check` SAT.
    model_vars: DeterministicHashSet<VarId>,
    /// Normalized multi-variable linear form `Σ aᵢ xᵢ` → the index of its slack's definition in
    /// the basis (`Basis::def_matches`).
    slacks: DeterministicHashMap<Vec<(Var, Rational)>, usize>,
    /// Literals whose constraint is currently asserted (re-pushes are no-ops).
    active_lits: DeterministicHashSet<i32>,
    /// `lits_by_level[l]`: literals pushed at decision level `l`.
    lits_by_level: Vec<Vec<i32>>,
    /// Constraints pushed since the last (partial or full) check.
    pending_partial: usize,
}

impl Book {
    fn new() -> Self {
        Self {
            model_vars: DeterministicHashSet::default(),
            slacks: DeterministicHashMap::new(),
            active_lits: DeterministicHashSet::default(),
            lits_by_level: vec![Vec::new()],
            pending_partial: 0,
        }
    }
}

fn slack_key(terms: &[Mon<RBig>]) -> Vec<(Var, Rational)> {
    terms
        .iter()
        .map(|m| (m.var(), m.coeff_ref().clone()))
        .collect()
}

impl std::fmt::Debug for PermanentRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PermanentRow")
            .field("row", &self.row)
            .field("form", &self.form)
            .finish()
    }
}

impl std::fmt::Debug for LiraIncrementalState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LiraIncrementalState")
            .field("solver", &self.solver)
            .field("forms", &self.forms)
            .field(
                "pending_conflict",
                &self.pending_conflict.as_ref().map(|(c, l)| (c.clause(), l)),
            )
            .field("permanent_by_level", &self.permanent_by_level)
            .field("sat_level", &self.sat_level)
            .field("lra_tokens", &self.lra_tokens)
            .field("book", &self.book)
            .finish()
    }
}

// Unverified: the model (`sat`) path, which carries no claim, and the unit tests' access.
impl LiraIncrementalState {
    /// The model buckets over the model variables: each `VarId`'s value under `model`
    /// (variables the model does not mention, such as unconstrained ones, default to `0`).
    pub fn model_buckets(
        &self,
        model: &Model,
    ) -> DeterministicHashMap<IBig, DeterministicHashSet<VarId>> {
        let mut buckets: DeterministicHashMap<IBig, DeterministicHashSet<VarId>> =
            DeterministicHashMap::new();
        for var_id in &self.book.model_vars {
            let v = self
                .forms
                .form(*var_id)
                .eval(|v| model.0.get(v).cloned().unwrap_or(Rational::ZERO));
            buckets
                .entry(v.to_int().value().clone())
                .or_default()
                .insert(*var_id);
        }
        debug_println!(21, 0, "[lira-inc] SAT buckets={:?}", buckets);
        buckets
    }

    /// See `IncrementalArithSolver::is_exact`.
    pub fn is_exact(&self) -> bool {
        self.forms.is_exact()
    }

    #[cfg(test)]
    pub(crate) fn test_set_pending_partial(&mut self, n: usize) {
        self.book.pending_partial = n;
    }

    #[cfg(test)]
    pub(crate) fn test_num_slacks(&self) -> usize {
        self.book.slacks.len()
    }

    #[cfg(test)]
    pub(crate) fn test_solver(&self) -> &LIRASolver {
        &self.solver
    }

    #[cfg(test)]
    pub(crate) fn test_solver_mut(&mut self) -> &mut LIRASolver {
        &mut self.solver
    }
}
