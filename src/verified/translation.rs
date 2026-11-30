// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The verified translation from terms to the arithmetic solver's linear constraints.
//!
//! [`ArithTranslator`] owns the incremental arithmetic backend and feeds it from the SAT trail:
//! it registers a backend variable (`VarId`) for each `Int` term it meets, with the term's
//! linear definition, and pushes the constraint of each arithmetic literal and the equality of
//! each e-graph merge. What is verified is the meaning of what it pushes, as ghost state kept
//! next to the exec maps:
//! * `vterms`: the term each `VarId` stands for, so an interpretation gives each `VarId` a value
//!   (`ArithTranslator::val`);
//! * `defs`: the definition each `VarId` was registered with. It **holds in every
//!   interpretation** (`def_ok`): [`extract`] reads a term as a linear form (`+`, `-`, `*` by a
//!   constant, numerals; `div` / `mod` as such; any other term as itself) and proves that the
//!   form has the term's value.
//! * `cons`: every constraint pushed, with its literal. It **holds in every interpretation in
//!   which the literal is true** (`con_ok`): an atom `(<= a b)`, `(< a b)`, `(>= a b)`,
//!   `(> a b)`, possibly negated, becomes `Leq` / `Lt` with the right sides and polarity
//!   (`ArithTranslator::extract_constraint`), and a merge of `a` and `b` is pushed with the
//!   literal of `(= a b)` (`make_eq`, [`ArithTranslator::push_merges`]).
//!
//! So a set of pushed literals whose constraints have no common integer solution together with
//! the definitions is refuted by a valid clause (`ArithTranslator::lemma_refutation`).
//!
//! **The backend's conflicts.** In the default configuration the backend is the verified
//! incremental LIRA backend ([`Backend::Lira`], `verified/lira_state.rs`), which the translator
//! drives directly, in lockstep (`lira_ok`, part of the invariant): its forms were registered with
//! exactly the translator's definitions, and every relation they built is for one of the
//! translator's constraints, with its literal. A conflict it reports is a `Refutation` whose
//! claims are its forms' (`ref_ok`), and `ArithTranslator::lemma_conflict_valid` proves its clause
//! valid; the checks return it as a one-clause proved buffer (`check_backend`, `check_partial`),
//! which the propagator queues with `Glue::push_proved`. Another backend ([`Backend::Other`], the
//! Z3 incremental one, outside the verified configuration) is opaque: its wrappers promise
//! nothing, the translator checks that `register_var` returns the next `VarId`, and its conflicts
//! are not verified. The model path (`check`'s `Sat` result, outside `verus!` below) carries no
//! claim for `unsat` and is not verified.
//!
//! The coefficient maps of [`extract`] are [`CoeffMap`]s, sorted vectors with the order of the
//! derived `Ord` of [`Coefficient`], so they hold and enumerate the same entries as the
//! `BTreeMap` they replace, and the translator registers variables in the same order.

use crate::arithmetic::incremental_solver::{
    ArithCheckResult, ArithConstraint, ArithExpr, IncrementalArithSolver, PartialCheckResult, VarId,
};
use crate::arithmetic::lia::config::SolverConfig;
use crate::arithmetic::lia::solver_result::SolverError;
use crate::arithmetic::lia::stats::Stats as LiaStats;
#[cfg(verus_only)]
use crate::arithmetic::lia::variables::Var;
use crate::arithmetic::lp::{ArithResult, Coefficient};
use crate::egraphs::EgraphTrait;
use crate::solver_state::SolverState;
use crate::utils::{DeterministicHashMap, DeterministicHashSet};
use crate::verified::basis::Refutation;
#[cfg(verus_only)]
use crate::verified::basis::{
    Def, defs_int, defs_ord, is_cited, neg, only_cited, perms_hold, refutes,
};
use crate::verified::clause_buf::{ClauseBuf, clone_clause};
#[cfg(verus_only)]
use crate::verified::clause_queue::clause_of;
use crate::verified::dashu_spec::*;
#[cfg(verus_only)]
use crate::verified::lira_forms::{Forms, Link, lemma_wdefs_prefix, slacks_ok, wdefs_hold};
use crate::verified::lira_solver_spec::Model;
use crate::verified::lira_state::{LiraCheck, LiraIncrementalState, LiraPartial};
#[cfg(verus_only)]
use crate::verified::lira_state::{links_has, ref_ok, slacks_fixed};
#[cfg(verus_only)]
use crate::verified::lira_vars::{lemma_lira_val, lira_val};
use crate::verified::solver_state_spec::*;
use crate::verified::term_lits::*;
use crate::verified::term_table::TermTable;
#[cfg(verus_only)]
use crate::verified::view::*;
use crate::verified::yaspar_spec::*;
use dashu::integer::IBig;
use std::cmp::Ordering;
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::denote::*;
use sundance_spec::lin::*;
#[cfg(verus_only)]
use sundance_spec::rel::{RelV, rel_holds};
#[cfg(verus_only)]
use sundance_spec::semantics::*;
use sundance_spec::syntax::ArithOp;
use sundance_spec::syntax::Sig;
#[cfg(verus_only)]
use sundance_spec::syntax::Term as STerm;
#[cfg(verus_only)]
use sundance_spec::syntax::sig_extends;
#[cfg(verus_only)]
use sundance_spec::typing::lemma_eval_seq_index;
use vstd::prelude::*;
#[cfg(verus_only)]
use yaspar_ir::ast::QualifiedIdentifier;
use yaspar_ir::ast::Term;

verus! {

broadcast use {
    crate::verified::collections_spec::group_collections_axioms,
    vstd::std_specs::btree::group_btree_axioms,
    axiom_uid_injective,
};

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

/// `ArithExpr` (`incremental_solver/mod.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExArithExpr(ArithExpr);

/// `ArithConstraint` (`incremental_solver/mod.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExArithConstraint(ArithConstraint);

/// `Coefficient` (`lp.rs`): transparent.
#[verifier::external_type_specification]
pub struct ExCoefficient(Coefficient);

/// A backend other than the incremental LIRA one (the Z3 incremental backend): opaque. The
/// wrappers that call it promise nothing. It is outside the verified configuration.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExOtherBackend(OtherBackend);

/// `ArithCheckResult` (`incremental_solver/mod.rs`): opaque, the model path.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExArithCheckResult(ArithCheckResult);

/// `PartialCheckResult` (`incremental_solver/mod.rs`): opaque.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPartialCheckResult(PartialCheckResult);

/// The arithmetic backend the translator drives: the verified incremental LIRA backend (the
/// default configuration), or another one.
#[allow(clippy::large_enum_variant)]  // one per solve, and the large variant is the default
pub enum Backend {
    Lira(LiraIncrementalState),
    Other(OtherBackend),
}

/// The outcome of a check of the backend.
pub enum TheoryCheck {
    /// A conflict, as a buffer with one clause, proved valid (the LIRA backend).
    Conflict(ClauseBuf),
    /// Anything else: a model, a resource limit, or (another backend's) an unverified conflict.
    Result(ArithCheckResult),
}

/// The outcome of a partial check of the backend.
pub enum PartialCheck {
    /// A conflict, as a buffer with one clause, proved valid (the LIRA backend).
    Conflict(ClauseBuf),
    /// Anything else (another backend's conflict is unverified).
    Result(PartialCheckResult),
}

// ---------------------------------------------------------------------------
// Values
// ---------------------------------------------------------------------------

/// The view of the terms of an `ArithExpr`.
pub open spec fn terms_view(ts: Seq<(VarId, IBig)>) -> Seq<(nat, int)> {
    ts.map_values(|p: (VarId, IBig)| (p.0 as nat, ibig_val(p.1)))
}

/// The view of the `div` or `mod` entries of an `ArithExpr`.
pub open spec fn dm_view(ds: Seq<(VarId, VarId, IBig)>) -> Seq<(nat, nat, int)> {
    ds.map_values(|p: (VarId, VarId, IBig)| (p.0 as nat, p.1 as nat, ibig_val(p.2)))
}

pub open spec fn expr_view(e: ArithExpr) -> Lin {
    Lin {
        terms: terms_view(e.terms@),
        constant: ibig_val(e.constant),
        divs: dm_view(e.divs@),
        mods: dm_view(e.mods@),
    }
}

pub open spec fn con_view(c: ArithConstraint) -> Con {
    match c {
        ArithConstraint::Leq(l, r) => Con::Le(expr_view(l), expr_view(r)),
        ArithConstraint::Lt(l, r) => Con::Lt(expr_view(l), expr_view(r)),
        ArithConstraint::Eq(l, r) => Con::Eq(expr_view(l), expr_view(r)),
    }
}

/// The integer value of `t` in `I`: the value of its view, or `0` if that is not an integer.
pub open spec fn tval(vsig: Sig, I: Interp, t: Term) -> int {
    as_int(eval(vsig.dt, I, Map::empty(), view(vsig, t)))
}

/// The value of the term each e-graph id stands for (in table `tt`).
pub open spec fn id_vals(vsig: Sig, tt: TermTable, I: Interp) -> spec_fn(u32) -> int {
    |e: u32| tval(vsig, I, tt.eterm(e).unwrap())
}

/// The value of a key of a coefficient map, given the values `ev` of the e-graph ids.
pub open spec fn kval(I: Interp, ev: spec_fn(u32) -> int, k: Coefficient) -> int {
    match k {
        Coefficient::Term(e) => ev(e),
        Coefficient::Constant => 1,
        Coefficient::Div(a, b) => smt_div(I, ev(a), ev(b)),
        Coefficient::Mod(a, b) => smt_mod(I, ev(a), ev(b)),
    }
}

/// The e-graph ids of key `k` stand for terms.
pub open spec fn key_ok(tt: TermTable, k: Coefficient) -> bool {
    match k {
        Coefficient::Term(e) => tt.eterm(e) is Some,
        Coefficient::Constant => true,
        Coefficient::Div(a, b) => tt.eterm(a) is Some && tt.eterm(b) is Some,
        Coefficient::Mod(a, b) => tt.eterm(a) is Some && tt.eterm(b) is Some,
    }
}

pub open spec fn eterm_val(I: Interp, ev: spec_fn(u32) -> int, x: (Coefficient, IBig)) -> int {
    ibig_val(x.1) * kval(I, ev, x.0)
}

/// `Σ cᵢ·kᵢ` over the first `n` entries.
pub open spec fn esum(I: Interp, ev: spec_fn(u32) -> int, s: Seq<(Coefficient, IBig)>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        esum(I, ev, s, n - 1) + eterm_val(I, ev, s[n - 1])
    }
}

proof fn lemma_esum_insert(I: Interp, ev: spec_fn(u32) -> int, s: Seq<(Coefficient, IBig)>, p: int, x: (Coefficient, IBig), n: int)
    requires
        0 <= p <= s.len(),
        0 <= n <= s.len(),
    ensures
        n < p ==> esum(I, ev, s.insert(p, x), n) == esum(I, ev, s, n),
        n >= p ==> esum(I, ev, s.insert(p, x), n + 1) == esum(I, ev, s, n) + eterm_val(I, ev, x),
    decreases n,
{
    let t = s.insert(p, x);
    if n > 0 {
        lemma_esum_insert(I, ev, s, p, x, n - 1);
    }
    if n >= p {
        if n == p {
            if n > 0 {
                lemma_esum_insert(I, ev, s, p, x, n - 1);
                assert(esum(I, ev, t, n) == esum(I, ev, s, n));
            }
            assert(t[n] == x);
        } else {
            assert(t[n] == s[n - 1]);
        }
    } else if n > 0 {
        assert(t[n - 1] == s[n - 1]);
    }
}

proof fn lemma_esum_update(I: Interp, ev: spec_fn(u32) -> int, s: Seq<(Coefficient, IBig)>, p: int, x: (Coefficient, IBig), n: int)
    requires
        0 <= p < s.len(),
        0 <= n <= s.len(),
    ensures
        n <= p ==> esum(I, ev, s.update(p, x), n) == esum(I, ev, s, n),
        n > p ==> esum(I, ev, s.update(p, x), n) == esum(I, ev, s, n) - eterm_val(I, ev, s[p])
            + eterm_val(I, ev, x),
    decreases n,
{
    if n > 0 {
        lemma_esum_update(I, ev, s, p, x, n - 1);
    }
}

// ---------------------------------------------------------------------------
// Coefficient maps
// ---------------------------------------------------------------------------

/// The position of a key in the derived order of `Coefficient`: variants in declaration
/// order, then fields.
pub open spec fn key_rank(k: Coefficient) -> (int, int, int) {
    match k {
        Coefficient::Term(e) => (0, e as int, 0),
        Coefficient::Constant => (1, 0, 0),
        Coefficient::Div(a, b) => (2, a as int, b as int),
        Coefficient::Mod(a, b) => (3, a as int, b as int),
    }
}

pub open spec fn key_lt(a: Coefficient, b: Coefficient) -> bool {
    let (a0, a1, a2) = key_rank(a);
    let (b0, b1, b2) = key_rank(b);
    a0 < b0 || (a0 == b0 && (a1 < b1 || (a1 == b1 && a2 < b2)))
}

pub open spec fn sorted_keys(s: Seq<(Coefficient, IBig)>) -> bool {
    forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> key_lt(s[i].0, s[j].0)
}

proof fn lemma_key_rank_injective(a: Coefficient, b: Coefficient)
    ensures
        key_rank(a) == key_rank(b) ==> a == b,
{
}

fn key_tag(k: &Coefficient) -> (r: u8)
    ensures
        r as int == key_rank(*k).0,
{
    match k {
        Coefficient::Term(_) => 0,
        Coefficient::Constant => 1,
        Coefficient::Div(..) => 2,
        Coefficient::Mod(..) => 3,
    }
}

fn key_fields(k: &Coefficient) -> (r: (u32, u32))
    ensures
        r.0 as int == key_rank(*k).1,
        r.1 as int == key_rank(*k).2,
{
    match k {
        Coefficient::Term(e) => (*e, 0),
        Coefficient::Constant => (0, 0),
        Coefficient::Div(a, b) => (*a, *b),
        Coefficient::Mod(a, b) => (*a, *b),
    }
}

/// `a.cmp(b)` for the derived `Ord` of `Coefficient`.
fn key_cmp(a: &Coefficient, b: &Coefficient) -> (r: Ordering)
    ensures
        (r == Ordering::Less) == key_lt(*a, *b),
        (r == Ordering::Equal) == (*a == *b),
        (r == Ordering::Greater) == key_lt(*b, *a),
{
    proof {
        lemma_key_rank_injective(*a, *b);
    }
    let ta = key_tag(a);
    let tb = key_tag(b);
    if ta < tb {
        return Ordering::Less;
    }
    if ta > tb {
        return Ordering::Greater;
    }
    let (a1, a2) = key_fields(a);
    let (b1, b2) = key_fields(b);
    if a1 < b1 || (a1 == b1 && a2 < b2) {
        Ordering::Less
    } else if a1 == b1 && a2 == b2 {
        Ordering::Equal
    } else {
        Ordering::Greater
    }
}

/// A map from coefficient keys to integers, as a vector sorted by key (strictly).
pub struct CoeffMap {
    entries: Vec<(Coefficient, IBig)>,
}

impl View for CoeffMap {
    type V = Seq<(Coefficient, IBig)>;

    closed spec fn view(&self) -> Seq<(Coefficient, IBig)> {
        self.entries@
    }
}

impl CoeffMap {
    pub open spec fn wf(&self) -> bool {
        sorted_keys(self@)
    }

    /// The value of the map (`Σ cᵢ·kᵢ`), given the values `ev` of the e-graph ids.
    pub open spec fn mval(&self, I: Interp, ev: spec_fn(u32) -> int) -> int {
        esum(I, ev, self@, self@.len() as int)
    }

    pub open spec fn keys_ok(&self, tt: TermTable) -> bool {
        forall|i: int| 0 <= i < self@.len() ==> #[trigger] key_ok(tt, self@[i].0)
    }

    /// `{Constant: c}`.
    fn constant(c: IBig) -> (r: CoeffMap)
        ensures
            r.wf(),
            r@ == seq![(Coefficient::Constant, c)],
            forall|tt: TermTable| #[trigger] r.keys_ok(tt),
            forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] r.mval(I, ev) == ibig_val(c),
    {
        let mut entries = Vec::new();
        entries.push((Coefficient::Constant, c));
        let r = CoeffMap { entries };
        proof {
            assert(r@ == seq![(Coefficient::Constant, c)]);
            assert forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] r.mval(I, ev) == ibig_val(c) by {
                assert(esum(I, ev, r@, 0) == 0);
            }
        }
        r
    }

    /// `{Term(e): 1, Constant: 0}`: the term with e-graph id `e`, as itself.
    fn opaque(e: u32) -> (r: CoeffMap)
        ensures
            r.wf(),
            forall|tt: TermTable| tt.eterm(e) is Some ==> #[trigger] r.keys_ok(tt),
            forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] r.mval(I, ev) == ev(e),
    {
        let mut entries = Vec::new();
        entries.push((Coefficient::Term(e), ibig_one()));
        entries.push((Coefficient::Constant, ibig_zero()));
        let r = CoeffMap { entries };
        proof {
            assert forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] r.mval(I, ev) == ev(e) by {
                assert(esum(I, ev, r@, 0) == 0);
                assert(esum(I, ev, r@, 1) == ev(e));
            }
        }
        r
    }

    /// `{Constant: 0, Div(a, b): 1}` (or `Mod`): `(div a b)` (or `(mod a b)`), for e-graph ids.
    fn divmod(is_mod: bool, a: u32, b: u32) -> (r: CoeffMap)
        ensures
            r.wf(),
            forall|tt: TermTable| tt.eterm(a) is Some && tt.eterm(b) is Some ==> #[trigger] r.keys_ok(tt),
            forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] r.mval(I, ev) == divmod(
                I,
                is_mod,
                ev(a),
                ev(b),
            ),
    {
        let mut entries = Vec::new();
        entries.push((Coefficient::Constant, ibig_zero()));
        if is_mod {
            entries.push((Coefficient::Mod(a, b), ibig_one()));
        } else {
            entries.push((Coefficient::Div(a, b), ibig_one()));
        }
        let r = CoeffMap { entries };
        proof {
            assert forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] r.mval(I, ev) == divmod(
                I,
                is_mod,
                ev(a),
                ev(b),
            ) by {
                assert(esum(I, ev, r@, 0) == 0);
                assert(esum(I, ev, r@, 1) == 0);
            }
        }
        r
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        self.entries.len()
    }

    fn key(&self, i: usize) -> (r: Coefficient)
        requires
            i < self@.len(),
        ensures
            r == self@[i as int].0,
    {
        self.entries[i].0
    }

    fn coef(&self, i: usize) -> (r: &IBig)
        requires
            i < self@.len(),
        ensures
            *r == self@[i as int].1,
    {
        &self.entries[i].1
    }

    /// The first position whose key is not below `k`, and whether its key is `k`.
    fn find(&self, k: &Coefficient) -> (r: (bool, usize))
        requires
            self.wf(),
        ensures
            r.1 <= self@.len(),
            forall|j: int| 0 <= j < r.1 ==> key_lt(#[trigger] self@[j].0, *k),
            r.0 ==> r.1 < self@.len() && self@[r.1 as int].0 == *k,
            !r.0 ==> forall|j: int| r.1 <= j < self@.len() ==> key_lt(*k, #[trigger] self@[j].0),
            !r.0 ==> forall|j: int| 0 <= j < self@.len() ==> #[trigger] self@[j].0 != *k,
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                i <= self@.len(),
                self.wf(),
                forall|j: int| 0 <= j < i ==> key_lt(#[trigger] self@[j].0, *k),
            decreases self@.len() - i,
        {
            match key_cmp(&self.entries[i].0, k) {
                Ordering::Less => {},
                Ordering::Equal => {
                    return (true, i);
                },
                Ordering::Greater => {
                    proof {
                        assert forall|j: int| i <= j < self@.len() implies key_lt(*k, #[trigger] self@[j].0) by {
                            if j > i {
                                assert(key_lt(self@[i as int].0, self@[j].0));
                            }
                        }
                    }
                    return (false, i);
                },
            }
            i = i + 1;
        }
        (false, i)
    }

    /// The position of key `k`, if it is a key.
    fn find_key(&self, k: &Coefficient) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            r matches Some(i) ==> i < self@.len() && self@[i as int].0 == *k,
            r is None ==> forall|j: int| 0 <= j < self@.len() ==> #[trigger] self@[j].0 != *k,
    {
        let (found, i) = self.find(k);
        if found {
            Some(i)
        } else {
            None
        }
    }

    /// `self[k] += c` (`entry(k).or_insert(0) += c`).
    fn add(&mut self, k: Coefficient, c: IBig, Ghost(tt): Ghost<TermTable>)
        requires
            old(self).wf(),
            old(self).keys_ok(tt),
            key_ok(tt, k),
        ensures
            final(self).wf(),
            final(self).keys_ok(tt),
            forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] final(self).mval(I, ev) == old(self).mval(I, ev)
                + ibig_val(c) * kval(I, ev, k),
    {
        let ghost s = self@;
        let (found, p) = self.find(&k);
        if found {
            let sum = ibig_add(&self.entries[p].1, &c);
            let ghost x = (k, sum);
            self.entries[p] = (k, sum);
            proof {
                assert(self@ == s.update(p as int, x));
                assert forall|i: int, j: int| #![trigger self@[i], self@[j]] 0 <= i < j < self@.len() implies key_lt(self@[i].0, self@[j].0) by {
                    assert(key_lt(s[i].0, s[j].0));
                }
                assert forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] self.mval(I, ev) == esum(I, ev, s, s.len() as int)
                    + ibig_val(c) * kval(I, ev, k) by {
                    lemma_esum_update(I, ev, s, p as int, x, s.len() as int);
                    assert(eterm_val(I, ev, x) - eterm_val(I, ev, s[p as int]) == ibig_val(c) * kval(I, ev, k)) by (nonlinear_arith)
                        requires
                            eterm_val(I, ev, x) == ibig_val(sum) * kval(I, ev, k),
                            eterm_val(I, ev, s[p as int]) == ibig_val(s[p as int].1) * kval(I, ev, k),
                            ibig_val(sum) == ibig_val(s[p as int].1) + ibig_val(c),
                    ;
                }
                assert forall|i: int| 0 <= i < self@.len() implies #[trigger] key_ok(tt, self@[i].0) by {
                    assert(key_ok(tt, s[i].0));
                }
            }
        } else {
            let ghost x = (k, c);
            self.entries.insert(p, (k, c));
            proof {
                assert(self@ == s.insert(p as int, x));
                assert forall|i: int, j: int| #![trigger self@[i], self@[j]] 0 <= i < j < self@.len() implies key_lt(self@[i].0, self@[j].0) by {
                    if i < p && j < p {
                        assert(key_lt(s[i].0, s[j].0));
                    } else if i < p && j == p {
                        assert(key_lt(s[i].0, k));
                    } else if i < p {
                        assert(key_lt(s[i].0, s[j - 1].0));
                    } else if i == p {
                        assert(key_lt(k, s[j - 1].0));
                    } else {
                        assert(key_lt(s[i - 1].0, s[j - 1].0));
                    }
                }
                assert forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] self.mval(I, ev) == esum(I, ev, s, s.len() as int)
                    + ibig_val(c) * kval(I, ev, k) by {
                    lemma_esum_insert(I, ev, s, p as int, x, s.len() as int);
                }
                assert forall|i: int| 0 <= i < self@.len() implies #[trigger] key_ok(tt, self@[i].0) by {
                    if i < p {
                        assert(key_ok(tt, s[i].0));
                    } else if i > p {
                        assert(key_ok(tt, s[i - 1].0));
                    }
                }
            }
        }
    }

    /// Every coefficient multiplied by `k` (the same keys).
    fn scaled(&self, k: &IBig) -> (r: CoeffMap)
        requires
            self.wf(),
        ensures
            r.wf(),
            forall|tt: TermTable| #[trigger] self.keys_ok(tt) ==> r.keys_ok(tt),
            forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] r.mval(I, ev) == ibig_val(*k) * self.mval(I, ev),
    {
        let mut entries: Vec<(Coefficient, IBig)> = Vec::new();
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                i <= self@.len(),
                entries@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] entries@[j]).0 == self@[j].0,
                forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] esum(I, ev, entries@, i as int) == ibig_val(*k)
                    * esum(I, ev, self@, i as int),
            decreases self@.len() - i,
        {
            let c = ibig_mul(k, &self.entries[i].1);
            let ghost e0 = entries@;
            entries.push((self.entries[i].0, c));
            proof {
                assert forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] esum(I, ev, entries@, i + 1) == ibig_val(*k)
                    * esum(I, ev, self@, i + 1) by {
                    lemma_esum_prefix(I, ev, e0, entries@, i as int);
                    assert(entries@[i as int] == (self@[i as int].0, c));
                    assert(esum(I, ev, entries@, i + 1) == esum(I, ev, entries@, i as int) + eterm_val(I, ev, entries@[i as int]));
                    assert(esum(I, ev, self@, i + 1) == esum(I, ev, self@, i as int) + eterm_val(I, ev, self@[i as int]));
                    let kv = kval(I, ev, self@[i as int].0);
                    assert(ibig_val(c) * kv == ibig_val(*k) * (ibig_val(self@[i as int].1) * kv)) by (nonlinear_arith)
                        requires ibig_val(c) == ibig_val(*k) * ibig_val(self@[i as int].1);
                    assert(ibig_val(*k) * esum(I, ev, self@, i as int) + ibig_val(*k) * (ibig_val(self@[i as int].1) * kv)
                        == ibig_val(*k) * (esum(I, ev, self@, i as int) + ibig_val(self@[i as int].1) * kv)) by (nonlinear_arith);
                }
            }
            i = i + 1;
        }
        let r = CoeffMap { entries };
        proof {
            assert(r@ == entries@);
            assert forall|a: int, b: int| #![trigger r@[a], r@[b]] 0 <= a < b < r@.len() implies key_lt(r@[a].0, r@[b].0) by {
                assert(key_lt(self@[a].0, self@[b].0));
            }
            assert forall|tt: TermTable| #[trigger] self.keys_ok(tt) implies r.keys_ok(tt) by {
                assert forall|j: int| 0 <= j < r@.len() implies #[trigger] key_ok(tt, r@[j].0) by {
                    assert(key_ok(tt, self@[j].0));
                }
            }
        }
        r
    }
}

/// `esum` of a prefix only reads the prefix.
proof fn lemma_esum_prefix(I: Interp, ev: spec_fn(u32) -> int, s: Seq<(Coefficient, IBig)>, t: Seq<(Coefficient, IBig)>, n: int)
    requires
        0 <= n <= s.len(),
        n <= t.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] s[j] == t[j],
    ensures
        esum(I, ev, t, n) == esum(I, ev, s, n),
    decreases n,
{
    if n > 0 {
        lemma_esum_prefix(I, ev, s, t, n - 1);
    }
}

/// `expr += sub` (or `expr -= sub`), entry by entry.
fn accumulate(expr: &mut CoeffMap, sub: &CoeffMap, negate: bool, Ghost(tt): Ghost<TermTable>)
    requires
        old(expr).wf(),
        old(expr).keys_ok(tt),
        sub.wf(),
        sub.keys_ok(tt),
    ensures
        final(expr).wf(),
        final(expr).keys_ok(tt),
        forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] final(expr).mval(I, ev) == old(expr).mval(I, ev)
            + (if negate { -sub.mval(I, ev) } else { sub.mval(I, ev) }),
{
    let ghost e0 = *expr;
    let mut i: usize = 0;
    while i < sub.len()
        invariant
            i <= sub@.len(),
            sub.wf(),
            sub.keys_ok(tt),
            expr.wf(),
            expr.keys_ok(tt),
            forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] expr.mval(I, ev) == e0.mval(I, ev)
                + (if negate { -esum(I, ev, sub@, i as int) } else { esum(I, ev, sub@, i as int) }),
        decreases sub@.len() - i,
    {
        let k = sub.key(i);
        let c = if negate {
            ibig_neg(sub.coef(i))
        } else {
            ibig_clone(sub.coef(i))
        };
        let ghost e1 = *expr;
        proof {
            assert(key_ok(tt, sub@[i as int].0));
        }
        expr.add(k, c, Ghost(tt));
        proof {
            assert forall|I: Interp, ev: spec_fn(u32) -> int| #[trigger] expr.mval(I, ev) == e0.mval(I, ev)
                + (if negate { -esum(I, ev, sub@, i + 1) } else { esum(I, ev, sub@, i + 1) }) by {
                assert(e1.mval(I, ev) == e0.mval(I, ev) + (if negate { -esum(I, ev, sub@, i as int) } else { esum(I, ev, sub@, i as int) }));
                if negate {
                    assert(ibig_val(c) * kval(I, ev, k) == -(ibig_val(sub@[i as int].1) * kval(I, ev, k))) by (nonlinear_arith)
                        requires ibig_val(c) == -ibig_val(sub@[i as int].1);
                }
            }
        }
        i = i + 1;
    }
}

// ---------------------------------------------------------------------------
// Reading a term as a linear form
// ---------------------------------------------------------------------------

/// The values of the arguments of an arithmetic application.
pub open spec fn arg_vals(vsig: Sig, I: Interp, args: Seq<Term>) -> Seq<Value> {
    eval_seq(vsig.dt, I, Map::empty(), view_all(vsig, args), args.len() as int)
}

/// The value of an application of an interpreted operator.
proof fn lemma_arith_val(vsig: Sig, I: Interp, t: Term, f: QualifiedIdentifier, args: Vec<Term>, op: ArithOp)
    requires
        repr_of(t) matches ATerm::App(g, v, _) && g == f && v == args,
        qid_arith(f) == Some(op),
    ensures
        eval(vsig.dt, I, Map::empty(), view(vsig, t)) == eval_arith(I, op, arg_vals(vsig, I, args@)),
        arg_vals(vsig, I, args@).len() == args@.len(),
        forall|i: int| 0 <= i < args@.len() ==> as_int(#[trigger] arg_vals(vsig, I, args@)[i]) == tval(vsig, I, args@[i]),
{
    crate::verified::side::lemma_view_arith_app(vsig, t, f, args@, op);
    lemma_eval_seq_index(vsig.dt, I, Map::empty(), view_all(vsig, args@), args@.len() as int);
}

/// A uid's term stands for itself: the term with the uid of `a` is `a`.
proof fn lemma_term_of_uid(tt: TermTable, a: Term)
    requires
        tt.inv(),
        tt.term_at(uid_of(a)) is Some,
    ensures
        tt.term_at(uid_of(a)) == Some(a),
{
    tt.lemma_term_uid(uid_of(a));
}

/// The e-graph id of the term with uid `u` stands for that term.
proof fn lemma_id_of(tt: TermTable, u: u64, e: u32)
    requires
        tt.inv(),
        tt.ids().contains_key(u),
        tt.ids()[u] == e,
    ensures
        tt.eterm(e) == tt.term_at(u),
        tt.term_at(u) is Some,
        uid_of(tt.term_at(u).unwrap()) == u,
{
    tt.lemma_eterm(u);
}

/// The linear form of the term with uid `u` (formerly `extract_lazy_expression`), or `None` if it is
/// not arithmetic (a `-` without arguments, a `*`, `div` or `mod` of the wrong arity, or such
/// a term below a `+`, `-` or `*`). `+`, `-` and `*` by a constant are expanded, numerals are
/// constants, `div` / `mod` are `Div` / `Mod` keys of their arguments' e-graph ids, and any other
/// term (an uninterpreted application, a non-linear product, ...) is a `Term` key of its own
/// e-graph id. Its value is the term's value, in every interpretation.
#[verifier::exec_allows_no_decreases_clause]
pub fn extract(tt: &TermTable, u: u64, Ghost(vsig): Ghost<Sig>) -> (r: Option<CoeffMap>)
    requires
        tt.inv(),
    ensures
        tt.term_at(u) is Some,
        r matches Some(m) ==> {
            &&& m.wf()
            &&& m.keys_ok(*tt)
            &&& forall|I: Interp| #[trigger] m.mval(I, id_vals(vsig, *tt, I)) == tval(vsig, I, tt.term_at(u).unwrap())
        },
{
    let t = tt.get_term(u);
    let ghost gt = t;
    match term_repr(&t) {
        ATerm::Constant(c, _) => {
            let m = match const_numeral(c) {
                Some(n) => CoeffMap::constant(ibig_from_ubig(n)),
                None => CoeffMap::constant(ibig_zero()),
            };
            proof {
                assert forall|I: Interp| #[trigger] m.mval(I, id_vals(vsig, *tt, I)) == tval(vsig, I, gt) by {
                    assert(view(vsig, gt) == match const_view(*c) {
                        ConstView::Numeral(n) => STerm::IntLit(n as int),
                        ConstView::Bool(b) => STerm::BoolLit(b),
                        ConstView::Other => STerm::BoolLit(false),
                    });
                }
            }
            Some(m)
        },
        ATerm::App(f, args, _) => {
            let ghost ga = *args;
            proof {
                assert(repr_of(gt) matches ATerm::App(g, v, _) && g == *f && v == ga);
            }
            match qid_arith_op(f) {
                Some(ArithOp::Add) => {
                    let mut expr = CoeffMap::constant(ibig_zero());
                    let mut i: usize = 0;
                    while i < args.len()
                        invariant
                            tt.inv(),
                            tt.term_at(u) == Some(gt),
                            i <= ga@.len(),
                            *args == ga,
                            repr_of(gt) matches ATerm::App(g, v, _) && g == *f && v == ga,
                            qid_arith(*f) == Some(ArithOp::Add),
                            expr.wf(),
                            expr.keys_ok(*tt),
                            forall|I: Interp| #[trigger] expr.mval(I, id_vals(vsig, *tt, I)) == sum_n(
                                arg_vals(vsig, I, ga@),
                                i as int,
                            ),
                    {
                        let sub = extract(tt, term_uid(&args[i]), Ghost(vsig))?;
                        let ghost e0 = expr;
                        accumulate(&mut expr, &sub, false, Ghost(*tt));
                        proof {
                            lemma_term_of_uid(*tt, ga@[i as int]);
                            assert forall|I: Interp| #[trigger] expr.mval(I, id_vals(vsig, *tt, I)) == sum_n(
                                arg_vals(vsig, I, ga@),
                                i + 1,
                            ) by {
                                lemma_arith_val(vsig, I, gt, *f, ga, ArithOp::Add);
                                assert(e0.mval(I, id_vals(vsig, *tt, I)) == sum_n(arg_vals(vsig, I, ga@), i as int));
                            }
                        }
                        i = i + 1;
                    }
                    proof {
                        assert forall|I: Interp| #[trigger] expr.mval(I, id_vals(vsig, *tt, I)) == tval(vsig, I, gt) by {
                            lemma_arith_val(vsig, I, gt, *f, ga, ArithOp::Add);
                        }
                    }
                    Some(expr)
                },
                Some(ArithOp::Sub) => {
                    if args.len() == 0 {
                        return None;
                    }
                    let mut expr = CoeffMap::constant(ibig_zero());
                    let first = extract(tt, term_uid(&args[0]), Ghost(vsig))?;
                    let ghost e0 = expr;
                    accumulate(&mut expr, &first, args.len() == 1, Ghost(*tt));
                    proof {
                        lemma_term_of_uid(*tt, ga@[0]);
                    }
                    if args.len() == 1 {
                        proof {
                            assert forall|I: Interp| #[trigger] expr.mval(I, id_vals(vsig, *tt, I)) == tval(vsig, I, gt) by {
                                lemma_arith_val(vsig, I, gt, *f, ga, ArithOp::Sub);
                                assert(e0.mval(I, id_vals(vsig, *tt, I)) == 0);
                            }
                        }
                        return Some(expr);
                    }
                    proof {
                        assert forall|I: Interp| #[trigger] expr.mval(I, id_vals(vsig, *tt, I)) == sub_n(
                            arg_vals(vsig, I, ga@),
                            1,
                        ) by {
                            lemma_arith_val(vsig, I, gt, *f, ga, ArithOp::Sub);
                            assert(e0.mval(I, id_vals(vsig, *tt, I)) == 0);
                        }
                    }
                    let mut i: usize = 1;
                    while i < args.len()
                        invariant
                            tt.inv(),
                            tt.term_at(u) == Some(gt),
                            1 <= i <= ga@.len(),
                            *args == ga,
                            repr_of(gt) matches ATerm::App(g, v, _) && g == *f && v == ga,
                            qid_arith(*f) == Some(ArithOp::Sub),
                            expr.wf(),
                            expr.keys_ok(*tt),
                            forall|I: Interp| #[trigger] expr.mval(I, id_vals(vsig, *tt, I)) == sub_n(
                                arg_vals(vsig, I, ga@),
                                i as int,
                            ),
                    {
                        let sub = extract(tt, term_uid(&args[i]), Ghost(vsig))?;
                        let ghost e1 = expr;
                        accumulate(&mut expr, &sub, true, Ghost(*tt));
                        proof {
                            lemma_term_of_uid(*tt, ga@[i as int]);
                            assert forall|I: Interp| #[trigger] expr.mval(I, id_vals(vsig, *tt, I)) == sub_n(
                                arg_vals(vsig, I, ga@),
                                i + 1,
                            ) by {
                                lemma_arith_val(vsig, I, gt, *f, ga, ArithOp::Sub);
                                assert(e1.mval(I, id_vals(vsig, *tt, I)) == sub_n(arg_vals(vsig, I, ga@), i as int));
                            }
                        }
                        i = i + 1;
                    }
                    proof {
                        assert forall|I: Interp| #[trigger] expr.mval(I, id_vals(vsig, *tt, I)) == tval(vsig, I, gt) by {
                            lemma_arith_val(vsig, I, gt, *f, ga, ArithOp::Sub);
                        }
                    }
                    Some(expr)
                },
                Some(ArithOp::Mul) => {
                    if args.len() != 2 {
                        return None;
                    }
                    let left = extract(tt, term_uid(&args[0]), Ghost(vsig))?;
                    let right = extract(tt, term_uid(&args[1]), Ghost(vsig))?;
                    proof {
                        lemma_term_of_uid(*tt, ga@[0]);
                        lemma_term_of_uid(*tt, ga@[1]);
                    }
                    // A product with a constant side is linear.
                    let lc = if left.len() == 1 {
                        left.find_key(&Coefficient::Constant)
                    } else {
                        None
                    };
                    let rc = if lc.is_none() && right.len() == 1 {
                        right.find_key(&Coefficient::Constant)
                    } else {
                        None
                    };
                    let (cst, other) = match (lc, rc) {
                        (Some(i), _) => (left.coef(i), &right),
                        (None, Some(i)) => (right.coef(i), &left),
                        _ => {
                            let e = to_egraph_id(tt, u);
                            let m = CoeffMap::opaque(e);
                            proof {
                                lemma_id_of(*tt, u, e);
                            }
                            return Some(m);
                        },
                    };
                    let m = other.scaled(cst);
                    proof {
                        assert forall|I: Interp| #[trigger] m.mval(I, id_vals(vsig, *tt, I)) == tval(vsig, I, gt) by {
                            let ev = id_vals(vsig, *tt, I);
                            lemma_arith_val(vsig, I, gt, *f, ga, ArithOp::Mul);
                            let vs = arg_vals(vsig, I, ga@);
                            assert(prod_n(vs, 0) == 1);
                            assert(prod_n(vs, 1) == 1 * as_int(vs[0]));
                            assert(prod_n(vs, 2) == prod_n(vs, 1) * as_int(vs[1]));
                            if lc is Some {
                                assert(left@.len() == 1);
                                assert(esum(I, ev, left@, 0) == 0);
                                assert(left.mval(I, ev) == ibig_val(*cst));
                            } else {
                                assert(right@.len() == 1);
                                assert(esum(I, ev, right@, 0) == 0);
                                assert(right.mval(I, ev) == ibig_val(*cst));
                                assert(as_int(vs[0]) * ibig_val(*cst) == ibig_val(*cst) * as_int(vs[0])) by (nonlinear_arith);
                            }
                        }
                    }
                    Some(m)
                },
                Some(ArithOp::Div) | Some(ArithOp::Mod) => {
                    if args.len() != 2 {
                        return None;
                    }
                    let is_mod = matches!(qid_arith_op(f), Some(ArithOp::Mod));
                    let a = to_egraph_id(tt, term_uid(&args[0]));
                    let b = to_egraph_id(tt, term_uid(&args[1]));
                    let m = CoeffMap::divmod(is_mod, a, b);
                    proof {
                        lemma_id_of(*tt, uid_of(ga@[0]), a);
                        lemma_id_of(*tt, uid_of(ga@[1]), b);
                        lemma_term_of_uid(*tt, ga@[0]);
                        lemma_term_of_uid(*tt, ga@[1]);
                        let op = if is_mod { ArithOp::Mod } else { ArithOp::Div };
                        assert forall|I: Interp| #[trigger] m.mval(I, id_vals(vsig, *tt, I)) == tval(vsig, I, gt) by {
                            lemma_arith_val(vsig, I, gt, *f, ga, op);
                            let vs = arg_vals(vsig, I, ga@);
                            assert(divmod_n(I, is_mod, vs, 1) == as_int(vs[0]));
                        }
                    }
                    Some(m)
                },
                _ => {
                    let e = to_egraph_id(tt, u);
                    let m = CoeffMap::opaque(e);
                    proof {
                        lemma_id_of(*tt, u, e);
                    }
                    Some(m)
                },
            }
        },
        _ => {
            let e = to_egraph_id(tt, u);
            let m = CoeffMap::opaque(e);
            proof {
                lemma_id_of(*tt, u, e);
            }
            Some(m)
        },
    }
}

// ---------------------------------------------------------------------------
// The backend
// ---------------------------------------------------------------------------

/// `b` holds one clause, proved valid (no hypotheses), for the solver state `ss`'s cache.
pub open spec fn conflict_buf_ok(b: ClauseBuf, ss: SolverState) -> bool {
    &&& b.wf()
    &&& b.hyps() == Seq::<STerm>::empty()
    &&& b.sig() == ss_cache(ss).sig()
    &&& lits_extend(b.lits(), ss_cache(ss).lits())
    &&& b.view().len() == 1
    &&& b.proved()[0]
}

/// `x`, a relation the LIRA backend built (literal, constraint, relation), is one of the
/// translator's constraints `cons`, with its literal.
pub open spec fn has_con(cons: Seq<(Con, int)>, x: Link) -> bool {
    exists|i: int| #![trigger cons[i]] 0 <= i < cons.len() && cons[i] == (x.1, x.0 as int)
}

/// **The LIRA backend is the translator's.** Its forms were registered with the translator's
/// definitions, in order, and every relation they built is for one of the translator's
/// constraints, with its literal.
pub open spec fn lira_ok(b: Backend, defs: Seq<Option<Lin>>, cons: Seq<(Con, int)>) -> bool {
    b matches Backend::Lira(l) ==> {
        &&& l.inv()
        &&& l.forms_s().vdefs() == defs
        &&& forall|k: int| 0 <= k < l.forms_s().links().len() ==> has_con(cons, #[trigger] l.forms_s().links()[k])
    }
}

/// The backend is the same kind, and a LIRA backend kept its forms (and its invariant).
pub open spec fn backend_kept(b0: Backend, b1: Backend) -> bool {
    &&& (b1 is Lira) == (b0 is Lira)
    &&& b0 matches Backend::Lira(l0) ==> l0.inv() ==> b1->Lira_0.inv() && b1->Lira_0.forms_s() == l0.forms_s()
}

/// A LIRA backend built at most one relation, for literal `lit` and constraint `cv`.
pub open spec fn backend_pushed(b0: Backend, b1: Backend, lit: i32, cv: Con) -> bool {
    &&& (b1 is Lira) == (b0 is Lira)
    &&& b0 matches Backend::Lira(l0) ==> l0.inv() ==> {
        let l1 = b1->Lira_0;
        &&& l1.inv()
        &&& l1.forms_s().vdefs() == l0.forms_s().vdefs()
        &&& l0.forms_s().links().is_prefix_of(l1.forms_s().links())
        &&& l1.forms_s().links().len() <= l0.forms_s().links().len() + 1
        &&& l1.forms_s().links().len() == l0.forms_s().links().len() + 1 ==> l1.forms_s().links().last().0 == lit
            && l1.forms_s().links().last().1 == cv
    }
}

proof fn lemma_has_con_grow(cons: Seq<(Con, int)>, cons2: Seq<(Con, int)>, x: Link)
    requires
        has_con(cons, x),
        cons.is_prefix_of(cons2),
    ensures
        has_con(cons2, x),
{
    let i = choose|i: int| #![trigger cons[i]] 0 <= i < cons.len() && cons[i] == (x.1, x.0 as int);
    assert(cons2[i] == cons[i]);
}

proof fn lemma_lira_ok_kept(b0: Backend, b1: Backend, defs: Seq<Option<Lin>>, cons: Seq<(Con, int)>)
    requires
        lira_ok(b0, defs, cons),
        backend_kept(b0, b1),
    ensures
        lira_ok(b1, defs, cons),
{
}

/// A constraint pushed to the backend, then recorded by the translator.
proof fn lemma_lira_ok_pushed(b0: Backend, b1: Backend, defs: Seq<Option<Lin>>, cons: Seq<(Con, int)>, lit: i32, cv: Con)
    requires
        lira_ok(b0, defs, cons),
        backend_pushed(b0, b1, lit, cv),
    ensures
        lira_ok(b1, defs, cons.push((cv, lit as int))),
{
    if let Backend::Lira(l0) = b0 {
        let l1 = b1->Lira_0;
        let c2 = cons.push((cv, lit as int));
        let n0 = l0.forms_s().links().len();
        assert(cons.is_prefix_of(c2));
        assert forall|k: int| 0 <= k < l1.forms_s().links().len() implies has_con(c2, #[trigger] l1.forms_s().links()[k]) by {
            if k < n0 {
                assert(l1.forms_s().links()[k] == l0.forms_s().links()[k]);
                lemma_has_con_grow(cons, c2, l0.forms_s().links()[k]);
            } else {
                assert(c2[cons.len() as int] == (cv, lit as int));
            }
        }
    }
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn backend_failed<T>(e: SolverError) -> (r: T)
    ensures
        false,
{
    panic!("lira-inc: {}", e.0)
}

/// The expression `1·v`.
fn var_expr(v: VarId) -> (e: ArithExpr)
    ensures
        expr_view(e) == lin_var(v as nat),
{
    let mut terms: Vec<(VarId, IBig)> = Vec::new();
    terms.push((v, ibig_one()));
    let e = ArithExpr { terms, constant: ibig_zero(), divs: Vec::new(), mods: Vec::new() };
    proof {
        assert(terms_view(e.terms@) =~= seq![(v as nat, 1int)]);
        assert(dm_view(e.divs@) =~= Seq::<(nat, nat, int)>::empty());
        assert(dm_view(e.mods@) =~= Seq::<(nat, nat, int)>::empty());
    }
    e
}

/// Register a variable with the backend. For the LIRA backend, it is registered with the
/// definition `def`, as the next `VarId`; another backend promises nothing (the translator
/// checks that it returned the next `VarId`).
fn backend_register_var(b: &mut Backend, def: Option<ArithExpr>, report_in_model: bool) -> (v: VarId)
    requires
        *old(b) matches Backend::Lira(l) ==> l.inv(),
    ensures
        (*final(b) is Lira) == (*old(b) is Lira),
        *old(b) matches Backend::Lira(l0) ==> l0.inv() ==> {
            let l1 = (*final(b))->Lira_0;
            &&& l1.inv()
            &&& l1.forms_s().links() == l0.forms_s().links()
            &&& v as int == l0.forms_s().vdefs().len()
            &&& l1.forms_s().vdefs() == l0.forms_s().vdefs().push(opt_view(def))
        },
{
    match b {
        Backend::Lira(l) => match l.register_var(def, report_in_model) {
            Ok(v) => v,
            Err(e) => backend_failed(e),
        },
        Backend::Other(o) => other_register_var(o, def, report_in_model),
    }
}

fn backend_mark_model_var(b: &mut Backend, v: VarId)
    requires
        *old(b) matches Backend::Lira(l) ==> l.inv(),
    ensures
        backend_kept(*old(b), *final(b)),
{
    match b {
        Backend::Lira(l) => l.mark_model_var(v),
        Backend::Other(o) => other_mark_model_var(o, v),
    }
}

fn backend_push_constraint(b: &mut Backend, c: ArithConstraint, lit: i32)
    requires
        *old(b) matches Backend::Lira(l) ==> l.inv(),
    ensures
        backend_pushed(*old(b), *final(b), lit, con_view(c)),
{
    match b {
        Backend::Lira(l) => match l.push_constraint(&c, lit) {
            Ok(()) => {},
            Err(e) => backend_failed(e),
        },
        Backend::Other(o) => other_push_constraint(o, c, lit),
    }
}

fn backend_push_equality(b: &mut Backend, x: VarId, y: VarId, lit: i32)
    requires
        *old(b) matches Backend::Lira(l) ==> l.inv(),
    ensures
        backend_pushed(*old(b), *final(b), lit, Con::Eq(lin_var(x as nat), lin_var(y as nat))),
{
    match b {
        Backend::Lira(l) => {
            let c = ArithConstraint::Eq(var_expr(x), var_expr(y));
            match l.push_constraint(&c, lit) {
                Ok(()) => {},
                Err(e) => backend_failed(e),
            }
        },
        Backend::Other(o) => other_push_equality(o, x, y, lit),
    }
}

fn backend_new_level(b: &mut Backend)
    requires
        *old(b) matches Backend::Lira(l) ==> l.inv(),
    ensures
        backend_kept(*old(b), *final(b)),
{
    match b {
        Backend::Lira(l) => l.notify_new_decision_level(),
        Backend::Other(o) => other_new_level(o),
    }
}

fn backend_backtrack(b: &mut Backend, level: usize)
    requires
        *old(b) matches Backend::Lira(l) ==> l.inv(),
    ensures
        backend_kept(*old(b), *final(b)),
{
    match b {
        Backend::Lira(l) => l.notify_backtrack(level),
        Backend::Other(o) => other_backtrack(o, level),
    }
}

#[verifier::external_body]
#[inline(always)]
fn other_register_var(b: &mut OtherBackend, def: Option<ArithExpr>, report_in_model: bool) -> VarId {
    b.0.register_var(def, report_in_model)
}

#[verifier::external_body]
#[inline(always)]
fn other_mark_model_var(b: &mut OtherBackend, v: VarId) {
    b.0.mark_model_var(v)
}

#[verifier::external_body]
#[inline(always)]
fn other_push_constraint(b: &mut OtherBackend, c: ArithConstraint, lit: i32) {
    b.0.push_constraint(c, lit)
}

#[verifier::external_body]
#[inline(always)]
fn other_push_equality(b: &mut OtherBackend, x: VarId, y: VarId, lit: i32) {
    b.0.push_equality(x, y, lit)
}

#[verifier::external_body]
#[inline(always)]
fn other_new_level(b: &mut OtherBackend) {
    b.0.notify_new_decision_level()
}

#[verifier::external_body]
#[inline(always)]
fn other_backtrack(b: &mut OtherBackend, level: usize) {
    b.0.notify_backtrack(level)
}

#[verifier::external_body]
#[inline(always)]
fn other_check(b: &mut OtherBackend) -> ArithCheckResult {
    b.0.check()
}

#[verifier::external_body]
#[inline(always)]
fn other_check_partial(b: &mut OtherBackend) -> PartialCheckResult {
    b.0.check_partial_trail()
}

/// The LIRA backend's model, as buckets of `VarId`s by value (the model path).
#[verifier::external_body]
#[inline(always)]
fn lira_sat(l: &LiraIncrementalState, m: &Model) -> ArithCheckResult {
    ArithCheckResult::Sat(l.model_buckets(m))
}

#[verifier::external_body]
#[inline(always)]
fn arith_unknown() -> ArithCheckResult {
    ArithCheckResult::Unknown
}

#[verifier::external_body]
#[inline(always)]
fn partial_unchanged() -> PartialCheckResult {
    PartialCheckResult::Unchanged
}

#[verifier::external_body]
#[inline(always)]
fn partial_sat() -> PartialCheckResult {
    PartialCheckResult::Sat
}

#[verifier::external_body]
fn log_conflict(c: &Refutation) {
    crate::debug_println!(21, 0, "[lira-inc] UNSAT core={:?}", c.clause());
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn bad_var_id(v: VarId, expected: usize)
    ensures
        false,
{
    panic!("arithmetic backend returned VarId {} for the next VarId {}", v, expected)
}

/// TRUSTED (T-P1): `panic!` does not return.
#[verifier::external_body]
fn lit_not_found(lit: i32) -> (r: (u64, bool))
    ensures
        false,
{
    panic!("Term {} not found in cnf_cache", lit)
}

// ---------------------------------------------------------------------------
// The translator
// ---------------------------------------------------------------------------

/// `a` is a prefix of `b`.
pub open spec fn prefix<T>(a: Seq<T>, b: Seq<T>) -> bool {
    a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i]
}

/// The view of the parts of an `ArithExpr` being built.
pub open spec fn parts(ts: Seq<(VarId, IBig)>, c: IBig, ds: Seq<(VarId, VarId, IBig)>, ms: Seq<(VarId, VarId, IBig)>) -> Lin {
    Lin { terms: terms_view(ts), constant: ibig_val(c), divs: dm_view(ds), mods: dm_view(ms) }
}

pub open spec fn opt_view(d: Option<ArithExpr>) -> Option<Lin> {
    match d {
        Some(e) => Some(expr_view(e)),
        None => None,
    }
}

/// The map has two entries, the constant `0` and `1·Term(e)`: the term of `e` as itself.
fn is_self_ref(m: &CoeffMap, e: u32) -> bool
    requires
        m.wf(),
{
    if m.len() != 2 {
        return false;
    }
    let zero = match m.find_key(&Coefficient::Constant) {
        Some(i) => ibig_eq(m.coef(i), &ibig_zero()),
        None => false,
    };
    if !zero {
        return false;
    }
    match m.find_key(&Coefficient::Term(e)) {
        Some(i) => ibig_eq(m.coef(i), &ibig_one()),
        None => false,
    }
}

/// Bridges the propagator's e-graph/term world and the arithmetic backend.
pub struct ArithTranslator {
    backend: Backend,
    /// egraph_id -> VarId.
    egraph_to_var: DeterministicHashMap<u32, VarId>,
    /// VarId -> Some(solver_uid) for translating check results back.
    var_to_solver_uid: Vec<Option<u64>>,
    /// Abs-lits known to be non-arithmetic.
    non_arithmetic_lits: DeterministicHashSet<i32>,
    /// Abs-lits already returned by `drain_merges`. Never cleared: SAT lits
    /// persist across backtracks, so each only needs registering once.
    seen_merge_lits: DeterministicHashSet<i32>,
    /// The term each `VarId` stands for.
    vterms: Ghost<Seq<Term>>,
    /// The definition each `VarId` was registered with (`None`: a free variable).
    defs: Ghost<Seq<Option<Lin>>>,
    /// Every constraint pushed, with its literal, in order.
    cons: Ghost<Seq<(Con, int)>>,
    /// The signature terms are viewed in (its datatype part never changes).
    vsig: Ghost<Sig>,
    /// The signature, the literal map and the term table, as of the last call.
    sig: Ghost<Sig>,
    lits: Ghost<LitMap>,
    tt: Ghost<TermTable>,
}

impl ArithTranslator {
    pub closed spec fn vterms(&self) -> Seq<Term> {
        self.vterms@
    }

    pub closed spec fn defs(&self) -> Seq<Option<Lin>> {
        self.defs@
    }

    pub closed spec fn cons(&self) -> Seq<(Con, int)> {
        self.cons@
    }

    pub closed spec fn vsig(&self) -> Sig {
        self.vsig@
    }

    pub closed spec fn sig(&self) -> Sig {
        self.sig@
    }

    pub closed spec fn lits(&self) -> LitMap {
        self.lits@
    }

    pub closed spec fn tt(&self) -> TermTable {
        self.tt@
    }

    /// The number of `VarId`s.
    pub open spec fn len(&self) -> nat {
        self.vterms().len()
    }

    /// The value of each `VarId` in `I`: the value of the term it stands for.
    pub open spec fn val(&self, I: Interp) -> spec_fn(nat) -> int {
        |v: nat| tval(self.vsig(), I, self.vterms()[v as int])
    }

    /// The definition of `VarId` `v` holds in every interpretation.
    pub open spec fn def_ok(&self, v: int) -> bool {
        self.defs()[v] matches Some(d) ==> {
            &&& lin_below(d, v as nat)
            &&& forall|I: Interp| #[trigger] lin_val(I, d, self.val(I)) == self.val(I)(v as nat)
        }
    }

    /// The `i`-th pushed constraint holds in every interpretation in which its literal is true.
    pub open spec fn con_ok(&self, i: int) -> bool {
        let c = self.cons()[i].0;
        let l = self.cons()[i].1;
        &&& l != 0
        &&& self.lits().contains_key(var_of(l))
        &&& con_below(c, self.len())
        &&& forall|I: Interp| #![trigger induced(self.sig().dt, I, self.lits())]
            wf_interp(self.sig(), I) && lit_true(induced(self.sig().dt, I, self.lits()), l) ==> con_holds(
                I,
                c,
                self.val(I),
            )
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.defs@.len() == self.vterms@.len()
        &&& self.var_to_solver_uid@.len() == self.vterms@.len()
        &&& forall|v: int| 0 <= v < self.vterms@.len() ==> #[trigger] self.var_to_solver_uid@[v] == Some(
            uid_of(self.vterms@[v]),
        )
        &&& forall|e: u32| #[trigger] self.egraph_to_var@.contains_key(e) ==> {
            &&& (self.egraph_to_var@[e] as int) < self.vterms@.len()
            &&& self.tt@.eterm(e) == Some(self.vterms@[self.egraph_to_var@[e] as int])
        }
        &&& forall|v: int| 0 <= v < self.vterms@.len() ==> #[trigger] self.def_ok(v)
        &&& forall|i: int| 0 <= i < self.cons@.len() ==> #[trigger] self.con_ok(i)
        &&& self.tt@.inv()
        &&& self.vsig@.dt == self.sig@.dt
        &&& lira_ok(self.backend, self.defs@, self.cons@)
    }

    /// The backend.
    pub closed spec fn backend_s(&self) -> Backend {
        self.backend
    }

    /// The solver state has only grown since the last call: the cache and the term table are
    /// the solver's (S3).
    pub open spec fn tracks(&self, ss: SolverState) -> bool {
        &&& ss_cache(ss).inv()
        &&& ss_terms(ss).inv()
        &&& sig_extends(self.sig(), ss_cache(ss).sig())
        &&& lits_extend(self.lits(), ss_cache(ss).lits())
        &&& self.tt().grows_to(&ss_terms(ss))
    }

    /// The snapshot is the solver state `ss`.
    pub open spec fn current(&self, ss: SolverState) -> bool {
        &&& ss_cache(ss).inv()
        &&& ss_terms(ss).inv()
        &&& self.sig() == ss_cache(ss).sig()
        &&& self.lits() == ss_cache(ss).lits()
        &&& self.tt() == ss_terms(ss)
    }

    /// The ghost records only grew.
    pub open spec fn extends(&self, other: Self) -> bool {
        &&& prefix(self.vterms(), other.vterms())
        &&& prefix(self.defs(), other.defs())
        &&& prefix(self.cons(), other.cons())
        &&& other.vsig() == self.vsig()
    }

    pub open spec fn same_snap(&self, other: Self) -> bool {
        &&& other.sig() == self.sig()
        &&& other.lits() == self.lits()
        &&& other.tt() == self.tt()
    }

    /// Registration only adds `VarId`s.
    pub open spec fn regs(&self, other: Self) -> bool {
        &&& self.extends(other)
        &&& self.same_snap(other)
        &&& other.cons() == self.cons()
    }

    /// The values of the old `VarId`s do not change as `VarId`s are added.
    proof fn lemma_val_prefix(a: Self, b: Self, I: Interp)
        requires
            prefix(a.vterms(), b.vterms()),
            a.vsig() == b.vsig(),
        ensures
            forall|x: nat| x < a.len() ==> #[trigger] a.val(I)(x) == b.val(I)(x),
    {
        assert forall|x: nat| x < a.len() implies #[trigger] a.val(I)(x) == b.val(I)(x) by {
            assert(a.vterms()[x as int] == b.vterms()[x as int]);
        }
    }

    proof fn lemma_def_ok_grow(a: Self, b: Self, v: int)
        requires
            0 <= v < a.len(),
            a.defs().len() == a.len(),
            a.def_ok(v),
            a.extends(b),
        ensures
            b.def_ok(v),
    {
        assert(a.defs()[v] == b.defs()[v]);
        if let Some(d) = a.defs()[v] {
            lemma_lin_below_mono(d, v as nat, a.len());
            assert forall|I: Interp| #[trigger] lin_val(I, d, b.val(I)) == b.val(I)(v as nat) by {
                Self::lemma_val_prefix(a, b, I);
                lemma_lin_val_agree(I, d, a.val(I), b.val(I), a.len());
                assert(lin_val(I, d, a.val(I)) == a.val(I)(v as nat));
            }
        }
    }

    proof fn lemma_con_ok_grow(a: Self, b: Self, i: int)
        requires
            0 <= i < a.cons().len(),
            a.con_ok(i),
            a.extends(b),
            a.same_snap(b),
        ensures
            b.con_ok(i),
    {
        let c = a.cons()[i].0;
        assert(b.cons()[i] == a.cons()[i]);
        lemma_con_below_mono(c, a.len(), b.len());
        assert forall|I: Interp| #![trigger induced(b.sig().dt, I, b.lits())]
            wf_interp(b.sig(), I) && lit_true(induced(b.sig().dt, I, b.lits()), a.cons()[i].1) implies con_holds(
            I,
            c,
            b.val(I),
        ) by {
            Self::lemma_val_prefix(a, b, I);
            lemma_con_holds_agree(I, c, a.val(I), b.val(I), a.len());
            assert(induced(a.sig().dt, I, a.lits()) == induced(b.sig().dt, I, b.lits()));
        }
    }

    /// The invariant survives adding `VarId`s and constraints, if the new entries are good.
    proof fn lemma_inv_grow(a: Self, b: Self)
        requires
            a.inv(),
            a.extends(b),
            a.same_snap(b),
            b.defs@.len() == b.vterms@.len(),
            b.var_to_solver_uid@.len() == b.vterms@.len(),
            forall|v: int| 0 <= v < b.vterms@.len() ==> #[trigger] b.var_to_solver_uid@[v] == Some(
                uid_of(b.vterms@[v]),
            ),
            forall|e: u32| #[trigger] b.egraph_to_var@.contains_key(e) ==> {
                &&& (b.egraph_to_var@[e] as int) < b.vterms@.len()
                &&& b.tt@.eterm(e) == Some(b.vterms@[b.egraph_to_var@[e] as int])
            },
            forall|v: int| a.len() <= v < b.len() ==> #[trigger] b.def_ok(v),
            forall|i: int| a.cons().len() <= i < b.cons().len() ==> #[trigger] b.con_ok(i),
            lira_ok(b.backend, b.defs@, b.cons@),
        ensures
            b.inv(),
    {
        assert forall|v: int| 0 <= v < b.vterms@.len() implies #[trigger] b.def_ok(v) by {
            if v < a.len() {
                assert(a.def_ok(v));
                Self::lemma_def_ok_grow(a, b, v);
            }
        }
        assert forall|i: int| 0 <= i < b.cons@.len() implies #[trigger] b.con_ok(i) by {
            if i < a.cons().len() {
                assert(a.con_ok(i));
                Self::lemma_con_ok_grow(a, b, i);
            }
        }
    }

    /// The invariant does not read the backend or the literal caches.
    proof fn lemma_inv_frame(a: Self, b: Self)
        requires
            a.inv(),
            b.vterms == a.vterms,
            b.defs == a.defs,
            b.cons == a.cons,
            b.vsig == a.vsig,
            b.sig == a.sig,
            b.lits == a.lits,
            b.tt == a.tt,
            b.egraph_to_var == a.egraph_to_var,
            b.var_to_solver_uid == a.var_to_solver_uid,
            backend_kept(a.backend, b.backend),
        ensures
            b.inv(),
    {
        lemma_lira_ok_kept(a.backend, b.backend, a.defs@, a.cons@);
        Self::lemma_inv_grow(a, b);
    }

    /// A translator for `backend`, with no `VarId`s yet.
    pub fn new(backend: Backend, ss: &SolverState) -> (r: Self)
        requires
            ss_cache(*ss).inv(),
            ss_terms(*ss).inv(),
            backend matches Backend::Lira(l) ==> l.inv() && l.forms_s().vdefs().len() == 0 && l.forms_s().links().len() == 0,
        ensures
            r.inv(),
            r.current(*ss),
            r.backend_s() == backend,
    {
        let _ = ss;
        proof {
            ss_cache(*ss).lemma_vsig_extends();
            if backend is Lira {
                assert(backend->Lira_0.forms_s().vdefs() =~= Seq::<Option<Lin>>::empty());
            }
        }
        ArithTranslator {
            backend,
            egraph_to_var: DeterministicHashMap::new(),
            var_to_solver_uid: Vec::new(),
            non_arithmetic_lits: DeterministicHashSet::new(),
            seen_merge_lits: DeterministicHashSet::new(),
            vterms: Ghost(Seq::empty()),
            defs: Ghost(Seq::empty()),
            cons: Ghost(Seq::empty()),
            vsig: Ghost(ss_cache(*ss).vsig()),
            sig: Ghost(ss_cache(*ss).sig()),
            lits: Ghost(ss_cache(*ss).lits()),
            tt: Ghost(ss_terms(*ss)),
        }
    }

    /// A translator driving a new incremental LIRA backend with `config` (the default
    /// configuration).
    pub fn with_lira(config: SolverConfig, ss: &SolverState) -> (r: Self)
        requires
            ss_cache(*ss).inv(),
            ss_terms(*ss).inv(),
        ensures
            r.inv(),
            r.current(*ss),
            r.backend_s() is Lira,
    {
        let l = LiraIncrementalState::with_config(config);
        proof {
            assert(l.forms_s().vdefs() =~= Seq::<Option<Lin>>::empty());
        }
        Self::new(Backend::Lira(l), ss)
    }

    /// Move the snapshot to the current solver state (ghost only).
    #[inline(always)]
    fn refresh(&mut self, ss: &SolverState)
        requires
            old(self).inv(),
            old(self).tracks(*ss),
        ensures
            final(self).inv(),
            final(self).current(*ss),
            old(self).extends(*final(self)),
            final(self).cons() == old(self).cons(),
            final(self).len() == old(self).len(),
    {
        let _ = ss;
        let ghost a = *self;
        self.sig = Ghost(ss_cache(*ss).sig());
        self.lits = Ghost(ss_cache(*ss).lits());
        self.tt = Ghost(ss_terms(*ss));
        proof {
            let b = *self;
            assert forall|e: u32| #[trigger] b.egraph_to_var@.contains_key(e) implies {
                &&& (b.egraph_to_var@[e] as int) < b.vterms@.len()
                &&& b.tt@.eterm(e) == Some(b.vterms@[b.egraph_to_var@[e] as int])
            } by {
                assert(a.egraph_to_var@.contains_key(e));
                a.tt@.lemma_eterm_stable(&b.tt@, e);
            }
            assert forall|v: int| 0 <= v < b.vterms@.len() implies #[trigger] b.def_ok(v) by {
                assert(a.def_ok(v));
                Self::lemma_def_ok_grow(a, b, v);
            }
            assert forall|i: int| 0 <= i < b.cons@.len() implies #[trigger] b.con_ok(i) by {
                assert(a.con_ok(i));
                let l = a.cons()[i].1;
                assert(b.lits().contains_key(var_of(l)));
                assert forall|I: Interp| #![trigger induced(b.sig().dt, I, b.lits())]
                    wf_interp(b.sig(), I) && lit_true(induced(b.sig().dt, I, b.lits()), l) implies con_holds(
                    I,
                    a.cons()[i].0,
                    b.val(I),
                ) by {
                    lemma_wf_interp_mono(a.sig(), b.sig(), I);
                    assert(induced(a.sig().dt, I, a.lits())(var_of(l)) == induced(b.sig().dt, I, b.lits())(var_of(l)));
                    Self::lemma_val_prefix(a, b, I);
                    lemma_con_holds_agree(I, a.cons()[i].0, a.val(I), b.val(I), a.len());
                }
            }
        }
    }

    /// The `VarId` of e-graph id `e`, registering it (and, first, the `VarId`s of its
    /// definition) if it has none (formerly `register_var_impl`).
    #[verifier::exec_allows_no_decreases_clause]
    fn register(&mut self, e: u32, tt: &TermTable, report_in_model: bool) -> (v: VarId)
        requires
            old(self).inv(),
            old(self).tt() == *tt,
        ensures
            final(self).inv(),
            old(self).regs(*final(self)),
            (v as int) < final(self).len(),
            tt.eterm(e) == Some(final(self).vterms()[v as int]),
    {
        if let Some(v) = self.egraph_to_var.get(&e) {
            return *v;
        }
        let uid = to_solver_uid(tt, e);
        proof {
            lemma_id_of(*tt, uid, e);
        }
        let def = self.build_def(e, uid, tt);
        let ghost a = *self;
        let ghost dv = opt_view(def);
        let ghost term = tt.term_at(uid).unwrap();
        let v = backend_register_var(&mut self.backend, def, report_in_model);
        if v as usize != self.var_to_solver_uid.len() {
            bad_var_id(v, self.var_to_solver_uid.len());
        }
        self.egraph_to_var.insert(e, v);
        self.var_to_solver_uid.push(Some(uid));
        self.vterms = Ghost(self.vterms@.push(term));
        self.defs = Ghost(self.defs@.push(dv));
        proof {
            let b = *self;
            assert(b.vterms()[v as int] == term);
            assert forall|x: int| 0 <= x < b.vterms@.len() implies #[trigger] b.var_to_solver_uid@[x] == Some(
                uid_of(b.vterms@[x]),
            ) by {
                if x < a.len() {
                    assert(a.var_to_solver_uid@[x] == Some(uid_of(a.vterms@[x])));
                }
            }
            assert forall|e2: u32| #[trigger] b.egraph_to_var@.contains_key(e2) implies {
                &&& (b.egraph_to_var@[e2] as int) < b.vterms@.len()
                &&& b.tt@.eterm(e2) == Some(b.vterms@[b.egraph_to_var@[e2] as int])
            } by {
                if e2 != e {
                    assert(a.egraph_to_var@.contains_key(e2));
                }
            }
            if let Some(d) = dv {
                assert forall|I: Interp| #[trigger] lin_val(I, d, b.val(I)) == b.val(I)(v as nat) by {
                    Self::lemma_val_prefix(a, b, I);
                    lemma_lin_val_agree(I, d, a.val(I), b.val(I), a.len());
                }
            }
            assert(b.def_ok(v as int));
            Self::lemma_inv_grow(a, b);
        }
        v
    }

    /// The definition of e-graph id `e` (uid `uid`): its linear form, or `None` if it is not
    /// arithmetic or is its own linear form (formerly `build_var_definition`).
    #[verifier::exec_allows_no_decreases_clause]
    fn build_def(&mut self, e: u32, uid: u64, tt: &TermTable) -> (r: Option<ArithExpr>)
        requires
            old(self).inv(),
            old(self).tt() == *tt,
        ensures
            final(self).inv(),
            old(self).regs(*final(self)),
            r matches Some(d) ==> {
                &&& lin_below(expr_view(d), final(self).len())
                &&& forall|I: Interp| #[trigger] lin_val(I, expr_view(d), final(self).val(I)) == tval(
                    final(self).vsig(),
                    I,
                    tt.term_at(uid).unwrap(),
                )
            },
    {
        let m = extract(tt, uid, Ghost(self.vsig@))?;
        if is_self_ref(&m, e) {
            return None;
        }
        Some(self.coeff_map_to_expr(&m, tt))
    }

    /// The `ArithExpr` of a coefficient map, registering the `VarId`s it needs, in the map's
    /// order.
    #[verifier::exec_allows_no_decreases_clause]
    fn coeff_map_to_expr(&mut self, m: &CoeffMap, tt: &TermTable) -> (r: ArithExpr)
        requires
            old(self).inv(),
            old(self).tt() == *tt,
            m.wf(),
            m.keys_ok(*tt),
        ensures
            final(self).inv(),
            old(self).regs(*final(self)),
            lin_below(expr_view(r), final(self).len()),
            forall|I: Interp| #[trigger] lin_val(I, expr_view(r), final(self).val(I)) == m.mval(
                I,
                id_vals(final(self).vsig(), *tt, I),
            ),
    {
        let ghost s0 = *self;
        let ghost vsig = self.vsig@;
        let mut terms: Vec<(VarId, IBig)> = Vec::new();
        let mut constant = ibig_zero();
        let mut divs: Vec<(VarId, VarId, IBig)> = Vec::new();
        let mut mods: Vec<(VarId, VarId, IBig)> = Vec::new();
        let mut i: usize = 0;
        while i < m.len()
            invariant
                self.inv(),
                self.tt() == *tt,
                s0.regs(*self),
                self.vsig() == vsig,
                m.wf(),
                m.keys_ok(*tt),
                i <= m@.len(),
                (forall|j: int| 0 <= j < i ==> (#[trigger] m@[j]).0 != Coefficient::Constant) ==> ibig_val(constant) == 0,
                lin_below(parts(terms@, constant, divs@, mods@), self.len()),
                forall|I: Interp| #[trigger] lin_val(I, parts(terms@, constant, divs@, mods@), self.val(I)) == esum(
                    I,
                    id_vals(vsig, *tt, I),
                    m@,
                    i as int,
                ),
        {
            let k = m.key(i);
            let c = m.coef(i);
            let ghost a = *self;
            let ghost p0 = parts(terms@, constant, divs@, mods@);
            proof {
                assert(key_ok(*tt, m@[i as int].0));
            }
            match k {
                Coefficient::Constant => {
                    proof {
                        assert forall|j: int| 0 <= j < i implies (#[trigger] m@[j]).0 != Coefficient::Constant by {
                            assert(key_lt(m@[j].0, m@[i as int].0));
                        }
                    }
                    constant = ibig_clone(c);
                    proof {
                        assert forall|I: Interp| #[trigger] lin_val(I, parts(terms@, constant, divs@, mods@), self.val(I))
                            == esum(I, id_vals(vsig, *tt, I), m@, i + 1) by {
                            assert(lin_val(I, p0, self.val(I)) == esum(I, id_vals(vsig, *tt, I), m@, i as int));
                        }
                    }
                },
                Coefficient::Term(eid) => {
                    let v = self.register(eid, tt, false);
                    let ghost b = *self;
                    let ghost ts0 = terms@;
                    let x = (v, ibig_clone(c));
                    terms.push(x);
                    proof {
                        assert(terms_view(terms@) =~= terms_view(ts0).push((v as nat, ibig_val(x.1))));
                        lemma_lin_below_mono(p0, a.len(), b.len());
                        assert forall|I: Interp| #[trigger] lin_val(I, parts(terms@, constant, divs@, mods@), self.val(I))
                            == esum(I, id_vals(vsig, *tt, I), m@, i + 1) by {
                            Self::lemma_val_prefix(a, b, I);
                            lemma_lin_val_agree(I, p0, a.val(I), b.val(I), a.len());
                            lemma_tsum_push(terms_view(ts0), (v as nat, ibig_val(x.1)), b.val(I));
                            assert(lin_val(I, p0, a.val(I)) == esum(I, id_vals(vsig, *tt, I), m@, i as int));
                        }
                    }
                },
                Coefficient::Div(x, y) | Coefficient::Mod(x, y) => {
                    let is_mod = matches!(k, Coefficient::Mod(..));
                    let vx = self.register(x, tt, false);
                    let ghost a1 = *self;
                    let vy = self.register(y, tt, false);
                    let ghost b = *self;
                    let ghost ds0 = if is_mod { mods@ } else { divs@ };
                    let entry = (vx, vy, ibig_clone(c));
                    let ghost ve = (vx as nat, vy as nat, ibig_val(entry.2));
                    if is_mod {
                        mods.push(entry);
                    } else {
                        divs.push(entry);
                    }
                    proof {
                        assert(dm_view(if is_mod { mods@ } else { divs@ }) =~= dm_view(ds0).push(ve));
                        lemma_lin_below_mono(p0, a.len(), b.len());
                        assert forall|I: Interp| #[trigger] lin_val(I, parts(terms@, constant, divs@, mods@), self.val(I))
                            == esum(I, id_vals(vsig, *tt, I), m@, i + 1) by {
                            Self::lemma_val_prefix(a, b, I);
                            Self::lemma_val_prefix(a1, b, I);
                            lemma_lin_val_agree(I, p0, a.val(I), b.val(I), a.len());
                            lemma_dsum_push(I, dm_view(ds0), ve, b.val(I), is_mod);
                            assert(lin_val(I, p0, a.val(I)) == esum(I, id_vals(vsig, *tt, I), m@, i as int));
                        }
                    }
                },
            }
            i = i + 1;
        }
        ArithExpr { terms, constant, divs, mods }
    }
    /// The constraint of literal `lit`, if it is an arithmetic atom: the
    /// literal stands for a comparison `(⋈ a b)` of two linear terms, or its negation, and the
    /// constraint is what the literal says about `a` and `b`.
    #[verifier::exec_allows_no_decreases_clause]
    fn extract_constraint(&mut self, lit: i32, ss: &SolverState) -> (r: Option<ArithConstraint>)
        requires
            old(self).inv(),
            old(self).current(*ss),
            lit != 0,
            lit != i32::MIN,
        ensures
            final(self).inv(),
            old(self).regs(*final(self)),
            r matches Some(c) ==> {
                &&& final(self).lits().contains_key(var_of(lit as int))
                &&& con_below(con_view(c), final(self).len())
                &&& forall|I: Interp| #![trigger induced(final(self).sig().dt, I, final(self).lits())]
                    wf_interp(final(self).sig(), I) && lit_true(
                        induced(final(self).sig().dt, I, final(self).lits()),
                        lit as int,
                    ) ==> con_holds(I, con_view(c), final(self).val(I))
            },
    {
        let ghost s0 = *self;
        let ghost vsig = self.vsig@;
        let cache = ss_cache_ref(ss);
        let tt = ss_terms_ref(ss);
        let ghost c0 = *cache;
        let ghost sig = c0.sig();
        let ghost lits = c0.lits();
        let ghost cv = c0.vsig();
        let (u, pol0) = match cache.reverse(lit) {
            Some(u) => (u, true),
            None => match cache.reverse(-lit) {
                Some(u) => (u, false),
                None => lit_not_found(lit),
            },
        };
        let t0 = tt.get_term(u);
        let ghost phi = if pol0 { view(cv, t0) } else { STerm::Not(Box::new(view(cv, t0))) };
        proof {
            // The literal stands for the term, or for its negation.
            if pol0 {
                assert(c0.denotes(lit as int, t0));
            } else {
                assert(c0.denotes(-lit as int, t0));
                lemma_denotes_not(sig, lits, -lit as int, view(cv, t0));
                assert(-(-lit as int) == lit as int);
            }
            assert(lit_denotes(sig, lits, lit as int, phi));
        }
        let neg = match term_repr(&t0) {
            ATerm::Not(a) => Some(term_clone(a)),
            _ => None,
        };
        let (t, pol) = match neg {
            Some(a) => (a, !pol0),
            None => (t0, pol0),
        };
        proof {
            // In every interpretation, the literal is true iff `t` has truth value `pol`.
            if neg is Some {
                crate::verified::nnf::lemma_view_not(cv, t0, t);
            }
            assert forall|I: Interp| #![trigger induced(sig.dt, I, lits)] wf_interp(sig, I) implies (lit_true(
                induced(sig.dt, I, lits),
                lit as int,
            ) == (holds(sig.dt, I, view(cv, t)) == pol)) by {
                assert(lit_true(induced(sig.dt, I, lits), lit as int) == holds(sig.dt, I, phi));
                if !pol0 {
                    assert(holds(sig.dt, I, phi) == !holds(sig.dt, I, view(cv, t0)));
                }
                if neg is Some {
                    assert(view(cv, t0) == STerm::Not(Box::new(view(cv, t))));
                    assert(holds(sig.dt, I, view(cv, t0)) == !holds(sig.dt, I, view(cv, t)));
                } else {
                    assert(t == t0);
                }
            }
        }
        let (f, args) = match term_repr(&t) {
            ATerm::App(f, args, _) => (f, args),
            _ => return None,
        };
        if args.len() != 2 {
            return None;
        }
        let lm = extract(tt, term_uid(&args[0]), Ghost(vsig))?;
        let rm = extract(tt, term_uid(&args[1]), Ghost(vsig))?;
        let left = self.coeff_map_to_expr(&lm, tt);
        let ghost s1 = *self;
        let right = self.coeff_map_to_expr(&rm, tt);
        let ghost s2 = *self;
        let op = qid_arith_op(f);
        let ghost ga = args@;
        let ghost a0 = ga[0];
        let ghost a1 = ga[1];
        proof {
            lemma_term_of_uid(*tt, a0);
            lemma_term_of_uid(*tt, a1);
            lemma_lin_below_mono(expr_view(left), s1.len(), s2.len());
            c0.lemma_vsig_extends();
            lemma_view_dt(cv, vsig, a0);
            lemma_view_dt(cv, vsig, a1);
        }
        let r = match (op, pol) {
            (Some(ArithOp::Le), true) => ArithConstraint::Leq(left, right),
            (Some(ArithOp::Le), false) => ArithConstraint::Lt(right, left),
            (Some(ArithOp::Ge), true) => ArithConstraint::Leq(right, left),
            (Some(ArithOp::Ge), false) => ArithConstraint::Lt(left, right),
            (Some(ArithOp::Lt), true) => ArithConstraint::Lt(left, right),
            (Some(ArithOp::Lt), false) => ArithConstraint::Leq(right, left),
            (Some(ArithOp::Gt), true) => ArithConstraint::Lt(right, left),
            (Some(ArithOp::Gt), false) => ArithConstraint::Leq(left, right),
            _ => return None,
        };
        proof {
            let opv = op.unwrap();
            assert forall|I: Interp| #![trigger induced(s2.sig().dt, I, s2.lits())]
                wf_interp(s2.sig(), I) && lit_true(induced(s2.sig().dt, I, s2.lits()), lit as int) implies con_holds(
                I,
                con_view(r),
                s2.val(I),
            ) by {
                let x = tval(vsig, I, a0);
                let y = tval(vsig, I, a1);
                Self::lemma_val_prefix(s1, s2, I);
                lemma_lin_val_agree(I, expr_view(left), s1.val(I), s2.val(I), s1.len());
                assert(lin_val(I, expr_view(left), s2.val(I)) == x);
                assert(lin_val(I, expr_view(right), s2.val(I)) == y);
                lemma_arith_val(cv, I, t, *f, *args, opv);
                let vs = arg_vals(cv, I, ga);
                assert(as_int(vs[0]) == x);
                assert(as_int(vs[1]) == y);
                assert(holds(sig.dt, I, view(cv, t)) == cmp(opv, x, y)) by {
                    if cmp(opv, x, y) {
                        assert forall|j: int| 0 <= j < vs.len() - 1 implies cmp(
                            opv,
                            as_int(#[trigger] vs[j]),
                            as_int(vs[j + 1]),
                        ) by {
                            assert(j == 0);
                        }
                    } else {
                        assert(!cmp(opv, as_int(vs[0]), as_int(vs[1])));
                    }
                }
            }
        }
        Some(r)
    }

    /// Push the constraint of literal `lit`, if it is arithmetic.
    pub fn on_literal(&mut self, lit: i32, ss: &SolverState)
        requires
            old(self).inv(),
            old(self).tracks(*ss),
            lit != 0,
            lit != i32::MIN,
        ensures
            final(self).inv(),
            final(self).current(*ss),
    {
        self.refresh(ss);
        let abs_lit = if lit < 0 {
            -lit
        } else {
            lit
        };
        proof {
            assert(self.inv());
        }
        if self.non_arithmetic_lits.contains(&abs_lit) {
            proof {
                assert(self.inv());
            }
            return;
        }
        match self.extract_constraint(lit, ss) {
            None => {
                let ghost a = *self;
                proof {
                    assert(self.inv());
                }
                self.non_arithmetic_lits.insert(abs_lit);
                proof {
                    Self::lemma_inv_frame(a, *self);
                }
            },
            Some(c) => {
                // The backend records its relation for `c` with `lit`, and the translator records
                // `c` with `lit`: the relation is for one of the translator's constraints.
                let ghost a = *self;
                let ghost cv = con_view(c);
                backend_push_constraint(&mut self.backend, c, lit);
                self.cons = Ghost(self.cons@.push((cv, lit as int)));
                proof {
                    let b = *self;
                    assert(b.con_ok(a.cons().len() as int));
                    lemma_lira_ok_pushed(a.backend, b.backend, a.defs@, a.cons@, lit, cv);
                    Self::lemma_inv_grow(a, b);
                }
            },
        }
    }

    /// Register the `VarId` of e-graph id `e` for the model (formerly `get_or_register_model_var`).
    pub fn register_model_var(&mut self, e: u32, ss: &SolverState) -> (v: VarId)
        requires
            old(self).inv(),
            old(self).tracks(*ss),
        ensures
            final(self).inv(),
            final(self).current(*ss),
    {
        self.refresh(ss);
        if let Some(v) = self.egraph_to_var.get(&e) {
            let v = *v;
            let ghost a = *self;
            backend_mark_model_var(&mut self.backend, v);
            proof {
                Self::lemma_inv_frame(a, *self);
            }
            return v;
        }
        self.register(e, ss_terms_ref(ss), true)
    }

    /// Push the equality of each e-graph merge `(a, b)` with the literal of `(= a b)`
    /// (`make_eq`), and return the literals not returned before (the body of `drain_merges`).
    pub fn push_merges(&mut self, merges: Vec<(u32, u32)>, ss: &mut SolverState) -> (r: Vec<i32>)
        requires
            old(self).inv(),
            old(self).tracks(*old(ss)),
            forall|k: int|
                #![trigger merges@[k]]
                0 <= k < merges@.len() ==> ss_terms(*old(ss)).eterm(merges@[k].0) is Some && ss_terms(
                    *old(ss),
                ).eterm(merges@[k].1) is Some && eq_ok(*old(ss), merges@[k].0, merges@[k].1),
        ensures
            final(self).inv(),
            final(self).current(*final(ss)),
            ss_grows(*old(ss), *final(ss)),
            ss_terms(*old(ss)).grows_to(&ss_terms(*final(ss))),
    {
        let ghost s0 = *ss;
        proof {
            ss_cache(s0).lemma_grows_refl();
            ss_terms(s0).lemma_grows_refl();
        }
        self.refresh(ss);
        let mut new_lits: Vec<i32> = Vec::new();
        let mut i: usize = 0;
        while i < merges.len()
            invariant
                0 <= i <= merges@.len(),
                self.inv(),
                self.current(*ss),
                ss_grows(s0, *ss),
                ss_terms(s0).inv(),
                ss_terms(s0).grows_to(&ss_terms(*ss)),
                forall|k: int|
                    #![trigger merges@[k]]
                    0 <= k < merges@.len() ==> ss_terms(s0).eterm(merges@[k].0) is Some && ss_terms(s0).eterm(
                        merges@[k].1,
                    ) is Some && eq_ok(s0, merges@[k].0, merges@[k].1),
            decreases merges@.len() - i,
        {
            let (a, b) = merges[i];
            let ghost s1 = *ss;
            proof {
                let t0 = ss_terms(s0);
                let t1 = ss_terms(s1);
                assert(eq_ok(s0, a, b));
                t0.lemma_eterm_stable(&t1, a);
                t0.lemma_eterm_stable(&t1, b);
                assert(eq_ok(s1, a, b));
            }
            let lit = make_eq(ss, a, b);
            let ghost s2 = *ss;
            proof {
                lemma_ss_grows_trans(s0, s1, s2);
                ss_terms(s0).lemma_grows_trans(&ss_terms(s1), &ss_terms(s2));
                ss_cache(s2).lemma_mapped_lit_ok(lit as int);
                crate::verified::euf::lemma_denotes_eq_grow(
                    ss_cache(s2),
                    ss_cache(s2),
                    ss_terms(s1),
                    ss_terms(s2),
                    lit as int,
                    a,
                    b,
                );
            }
            self.refresh(ss);
            let va = self.register(a, ss_terms_ref(ss), false);
            let vb = self.register(b, ss_terms_ref(ss), false);
            let abs_lit = if lit < 0 {
                -lit
            } else {
                lit
            };
            let ghost s3 = *self;
            if self.seen_merge_lits.insert(abs_lit) {
                new_lits.push(lit);
            }
            proof {
                Self::lemma_inv_frame(s3, *self);
            }
            let ghost st = *self;
            let ghost cv = Con::Eq(lin_var(va as nat), lin_var(vb as nat));
            backend_push_equality(&mut self.backend, va, vb, lit);
            self.cons = Ghost(self.cons@.push((cv, lit as int)));
            proof {
                let bt = *self;
                let c2 = ss_cache(s2);
                let tt2 = ss_terms(s2);
                let ta = tt2.eterm(a).unwrap();
                let tb = tt2.eterm(b).unwrap();
                let vsig = bt.vsig();
                c2.lemma_vsig_extends();
                lemma_view_dt(c2.vsig(), vsig, ta);
                lemma_view_dt(c2.vsig(), vsig, tb);
                assert(lin_below(lin_var(va as nat), bt.len()));
                assert(lin_below(lin_var(vb as nat), bt.len()));
                assert forall|I: Interp| #![trigger induced(bt.sig().dt, I, bt.lits())]
                    wf_interp(bt.sig(), I) && lit_true(induced(bt.sig().dt, I, bt.lits()), lit as int) implies con_holds(
                    I,
                    cv,
                    bt.val(I),
                ) by {
                    lemma_lin_var(I, va as nat, bt.val(I));
                    lemma_lin_var(I, vb as nat, bt.val(I));
                    assert(holds(c2.sig().dt, I, eq_view(c2.vsig(), ta, tb)));
                    assert(bt.vterms()[va as int] == ta);
                    assert(bt.vterms()[vb as int] == tb);
                }
                assert(bt.con_ok(st.cons().len() as int));
                lemma_lira_ok_pushed(st.backend, bt.backend, st.defs@, st.cons@, lit, cv);
                Self::lemma_inv_grow(st, bt);
            }
            i = i + 1;
        }
        new_lits
    }

    /// The SAT solver advanced a decision level.
    pub fn notify_new_decision_level(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_snap(*old(self)),
    {
        let ghost a = *self;
        backend_new_level(&mut self.backend);
        proof {
            Self::lemma_inv_frame(a, *self);
        }
    }

    /// The SAT solver backtracked to `level`. `VarId` bindings are permanent (never recycled), so
    /// the egraph_id -> VarId map is *not* evicted here: a term keeps the same VarId for the whole
    /// solve. Evicting it would force re-registration under a new VarId on every backtrack —
    /// either recycling an index (colliding two contradictory `var_N` definitions in Z3, a
    /// spurious empty-core unsat) or growing the VarId space without bound.
    pub fn notify_backtrack(&mut self, level: usize)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_snap(*old(self)),
    {
        let ghost a = *self;
        backend_backtrack(&mut self.backend, level);
        proof {
            Self::lemma_inv_frame(a, *self);
        }
    }

    /// The clause of a conflict of the LIRA backend, in a buffer of proved clauses.
    fn conflict_buf(&self, c: &Refutation, ss: &SolverState) -> (r: ClauseBuf)
        requires
            self.inv(),
            self.current(*ss),
            self.backend is Lira,
            ref_ok(self.backend->Lira_0.forms_s(), *c),
        ensures
            conflict_buf_ok(r, *ss),
    {
        c.facts();
        let ghost l = self.backend->Lira_0;
        proof {
            l.lemma_forms_inv();
            self.lemma_conflict_valid(l.forms_s(), *c);
        }
        let cache = ss_cache_ref(ss);
        let mut b = ClauseBuf::new(cache);
        b.push_valid(cache, clone_clause(c.clause()));
        b
    }

    /// Check the backend: all the constraints pushed (the full check).
    pub fn check_backend(&mut self, ss: &SolverState) -> (r: TheoryCheck)
        requires
            old(self).inv(),
            old(self).tracks(*ss),
        ensures
            final(self).inv(),
            final(self).current(*ss),
            r matches TheoryCheck::Conflict(b) ==> conflict_buf_ok(b, *ss),
            r matches TheoryCheck::Result(_) ==> true,
    {
        self.refresh(ss);
        let ghost a = *self;
        let out = match &mut self.backend {
            Backend::Lira(l) => match l.check() {
                Ok(LiraCheck::Unsat(c)) => Ok(c),
                Ok(LiraCheck::Sat(m)) => Err(lira_sat(l, &m)),
                Ok(LiraCheck::Unknown) => Err(arith_unknown()),
                Err(e) => backend_failed(e),
            },
            Backend::Other(o) => Err(other_check(o)),
        };
        proof {
            Self::lemma_inv_frame(a, *self);
        }
        match out {
            Ok(c) => {
                log_conflict(&c);
                TheoryCheck::Conflict(self.conflict_buf(&c, ss))
            },
            Err(res) => TheoryCheck::Result(res),
        }
    }

    /// Check the backend cheaply on the current trail (the partial check: no model, no
    /// Nelson–Oppen probe).
    pub fn check_partial(&mut self, ss: &SolverState) -> (r: PartialCheck)
        requires
            old(self).inv(),
            old(self).tracks(*ss),
        ensures
            final(self).inv(),
            final(self).current(*ss),
            r matches PartialCheck::Conflict(b) ==> conflict_buf_ok(b, *ss),
    {
        self.refresh(ss);
        let ghost a = *self;
        let out = match &mut self.backend {
            Backend::Lira(l) => match l.check_partial() {
                Ok(LiraPartial::Unsat(c)) => Ok(c),
                Ok(LiraPartial::Sat) => Err(partial_sat()),
                Ok(LiraPartial::Unchanged) => Err(partial_unchanged()),
                Err(e) => backend_failed(e),
            },
            Backend::Other(o) => Err(other_check_partial(o)),
        };
        proof {
            Self::lemma_inv_frame(a, *self);
        }
        match out {
            Ok(c) => PartialCheck::Conflict(self.conflict_buf(&c, ss)),
            Err(res) => PartialCheck::Result(res),
        }
    }

    /// The definition of `VarId` `v`, if any, holds under the valuation `val`.
    pub open spec fn def_holds(&self, I: Interp, val: spec_fn(nat) -> int, v: int) -> bool {
        self.defs()[v] matches Some(d) ==> lin_val(I, d, val) == val(v as nat)
    }

    /// Every definition holds under `val`.
    pub open spec fn defs_hold(&self, I: Interp, val: spec_fn(nat) -> int) -> bool {
        forall|v: int| 0 <= v < self.len() ==> #[trigger] self.def_holds(I, val, v)
    }

    /// The definitions hold under `val` exactly when the backend's forms say so (`wdefs_hold`,
    /// `verified/lira_forms.rs`, over the same definitions), and the values of the `VarId`s'
    /// terms satisfy them.
    pub proof fn lemma_wdefs(&self, I: Interp, val: spec_fn(nat) -> int)
        requires
            self.inv(),
        ensures
            self.defs_hold(I, val) == wdefs_hold(I, self.defs(), val),
            wdefs_hold(I, self.defs(), self.val(I)),
    {
        if self.defs_hold(I, val) {
            assert forall|v: int| 0 <= v < self.defs().len() implies (#[trigger] self.defs()[v] matches Some(d) ==> lin_val(I, d, val) == val(
                v as nat,
            )) by {
                assert(self.def_holds(I, val, v));
            }
        }
        if wdefs_hold(I, self.defs(), val) {
            assert forall|v: int| 0 <= v < self.len() implies #[trigger] self.def_holds(I, val, v) by {
                assert(self.defs()[v] == self.defs()[v]);
            }
        }
        assert forall|v: int| 0 <= v < self.defs().len() implies (#[trigger] self.defs()[v] matches Some(d) ==> lin_val(I, d, self.val(I))
            == self.val(I)(v as nat)) by {
            assert(self.def_ok(v));
        }
    }

    /// **The literal → relation link.** Let the backend's forms `f` have been registered with
    /// (a prefix of) the translator's definitions, and let the `k`-th relation they built be for
    /// the translator's `i`-th constraint (the same constraint and literal). Then in every
    /// well-formed interpretation in which the literal is true, the relation holds under the
    /// valuation `lira_val` of the backend's variables, with the `VarId`s valued as their terms,
    /// for any well-founded, integral definitions `defs` whose slacks are the allocator's slacks
    /// (`slacks_ok`), such as a `Refutation`'s.
    pub proof fn lemma_lit_rel(&self, f: &Forms, i: int, k: int, I: Interp, defs: Seq<Def>)
        requires
            self.inv(),
            f.inv(),
            f.vdefs().is_prefix_of(self.defs()),
            0 <= i < self.cons().len(),
            0 <= k < f.links().len(),
            self.cons()[i] == (f.links()[k].1, f.links()[k].0 as int),
            wf_interp(self.sig(), I),
            lit_true(induced(self.sig().dt, I, self.lits()), f.links()[k].0 as int),
            defs_ord(defs),
            defs_int(defs),
            slacks_ok(defs, f.origins()),
        ensures
            rel_holds(lira_val(I, self.val(I), f.origins(), defs), f.links()[k].2),
    {
        assert(self.con_ok(i));
        self.lemma_wdefs(I, self.val(I));
        lemma_wdefs_prefix(I, f.vdefs(), self.defs(), self.val(I));
        f.lemma_link_val(k, I, self.val(I), defs);
    }

    /// A literal a conflict of the LIRA backend cites is the literal of one of the translator's
    /// constraints, `cons()[i]`, and its relation is the `j`-th relation the forms built, for
    /// that constraint.
    proof fn lemma_cite_con(&self, f: Forms, x: (i32, RelV<Var>)) -> (r: (int, int))
        requires
            forall|k: int| 0 <= k < f.links().len() ==> has_con(self.cons(), #[trigger] f.links()[k]),
            links_has(f, x),
        ensures
            0 <= r.0 < self.cons().len(),
            0 <= r.1 < f.links().len(),
            self.cons()[r.0] == (f.links()[r.1].1, f.links()[r.1].0 as int),
            f.links()[r.1].0 == x.0,
            f.links()[r.1].2 == x.1,
    {
        let j = choose|j: int| #![trigger f.links()[j]] 0 <= j < f.links().len() && f.links()[j].0 == x.0 && f.links()[j].2 == x.1;
        assert(has_con(self.cons(), f.links()[j]));
        let i = choose|i: int| #![trigger self.cons()[i]] 0 <= i < self.cons().len() && self.cons()[i] == (f.links()[j].1, f.links()[j].0 as int);
        (i, j)
    }

    /// **The conflicts of the LIRA backend are valid clauses.** Let `c` be a conflict of the
    /// translator's LIRA backend, with forms `f`, whose claims are the forms' (`ref_ok`). In any
    /// well-formed interpretation `I`, value the `VarId`s by their terms (`val(I)`, which
    /// satisfies their definitions) and the backend's variables by `lira_val`: an integral
    /// valuation that satisfies `c`'s definitions (they are well founded and integral, and no
    /// slack of them is a free, quotient or opaque variable) and every permanent relation `c`
    /// relies on (they are quotient rows of `f`). So `c` refutes it: some cited relation fails
    /// under it. That relation is the one `f` built for a translator constraint with the same
    /// literal, which holds under `lira_val` whenever the literal is true (`lemma_lit_rel`). So
    /// the literal is false in `I`, and its negation, which the clause holds, is true. Every
    /// literal of the clause is such a negation (`only_cited`), of a mapped literal (`con_ok`).
    proof fn lemma_conflict_valid(&self, f: Forms, c: Refutation)
        requires
            self.inv(),
            f.inv(),
            f.vdefs() == self.defs(),
            forall|k: int| 0 <= k < f.links().len() ==> has_con(self.cons(), #[trigger] f.links()[k]),
            ref_ok(f, c),
            forall|k: int|
                0 <= k < c.cites_s().len() ==> (#[trigger] c.cites_s()[k]).0 != 0 && c.cites_s()[k].0 != i32::MIN
                    && c.clause_s().contains(neg(c.cites_s()[k].0)),
            only_cited(c.cites_s(), c.clause_s()),
            refutes(c.defs_s(), c.perms_s(), c.cites_s()),
            defs_ord(c.defs_s()),
            defs_int(c.defs_s()),
        ensures
            valid_clause(self.sig(), self.lits(), clause_of(c.clause_s())),
    {
        let cl = clause_of(c.clause_s());
        let cites = c.cites_s();
        let defs = c.defs_s();
        let o = f.origins();
        assert(slacks_ok(defs, o)) by {
            assert forall|k: int| 0 <= k < defs.len() && o.contains_key((#[trigger] defs[k]).0.id) implies o[defs[k].0.id] is Slack by {
                assert(slacks_fixed(defs, o));
            }
        }
        // Every literal of the clause is the negation of a cited literal, which is mapped.
        assert forall|q: int| #![trigger cl[q]] 0 <= q < cl.len() implies cl[q] != 0 && self.lits().contains_key(var_of(cl[q])) by {
            let z = c.clause_s()[q];
            assert(is_cited(cites, z));
            let k = choose|k: int| #![trigger cites[k]] 0 <= k < cites.len() && z == neg(cites[k].0);
            let (i, j) = self.lemma_cite_con(f, cites[k]);
            assert(self.con_ok(i));
            assert(cl[q] == -(cites[k].0 as int));
        }
        assert forall|I: Interp| #![trigger induced(self.sig().dt, I, self.lits())] wf_interp(self.sig(), I) implies clause_sat(
            induced(self.sig().dt, I, self.lits()),
            cl,
        ) by {
            let a = induced(self.sig().dt, I, self.lits());
            let w = self.val(I);
            let y = lira_val(I, w, o, defs);
            self.lemma_wdefs(I, w);
            lemma_lira_val(I, w, o, defs);
            f.lemma_perms_val(c.perms_s(), I, w, defs);
            assert(perms_hold(c.perms_s(), y));
            // Some cited relation fails under `y`.
            let k = choose|k: int| 0 <= k < cites.len() && !rel_holds(y, #[trigger] cites[k].1);
            let (i, j) = self.lemma_cite_con(f, cites[k]);
            let l = cites[k].0;
            if lit_true(a, l as int) {
                self.lemma_lit_rel(&f, i, j, I, defs);
                assert(false);
            }
            assert(c.clause_s().contains(neg(l)));
            let q = choose|q: int| 0 <= q < c.clause_s().len() && c.clause_s()[q] == neg(l);
            assert(cl[q] == -(l as int));
            assert(lit_true(a, cl[q]));
        }
    }

    /// **What the translator provides.** If the pushed constraints `idx` (indices into `cons()`)
    /// have no common integer solution that also satisfies the definitions, then the clause of
    /// their negated literals is valid.
    pub proof fn lemma_refutation(&self, idx: Seq<int>)
        requires
            self.inv(),
            forall|k: int| 0 <= k < idx.len() ==> 0 <= #[trigger] idx[k] < self.cons().len(),
            forall|I: Interp, val: spec_fn(nat) -> int| #[trigger] self.defs_hold(I, val) ==> exists|k: int|
                0 <= k < idx.len() && !con_holds(I, #[trigger] self.cons()[idx[k]].0, val),
        ensures
            valid_clause(self.sig(), self.lits(), Seq::new(idx.len(), |k: int| -self.cons()[idx[k]].1)),
    {
        let cl = Seq::new(idx.len(), |k: int| -self.cons()[idx[k]].1);
        assert forall|k: int| #![trigger cl[k]] 0 <= k < cl.len() implies cl[k] != 0 && self.lits().contains_key(var_of(cl[k])) by {
            assert(self.con_ok(idx[k]));
        }
        assert forall|I: Interp| #![trigger induced(self.sig().dt, I, self.lits())]
            wf_interp(self.sig(), I) implies clause_sat(induced(self.sig().dt, I, self.lits()), cl) by {
            let val = self.val(I);
            assert forall|v: int| 0 <= v < self.len() implies #[trigger] self.def_holds(I, val, v) by {
                assert(self.def_ok(v));
            }
            assert(self.defs_hold(I, val));
            let k = choose|k: int| 0 <= k < idx.len() && !con_holds(I, #[trigger] self.cons()[idx[k]].0, val);
            assert(self.con_ok(idx[k]));
            assert(!lit_true(induced(self.sig().dt, I, self.lits()), self.cons()[idx[k]].1));
            assert(lit_true(induced(self.sig().dt, I, self.lits()), cl[k]));
        }
    }
}

} // verus!

/// A backend other than the incremental LIRA one, behind the trait (the Z3 incremental backend,
/// outside the verified configuration).
pub struct OtherBackend(pub Box<dyn IncrementalArithSolver>);

/// The outcome of [`ArithTranslator::check`].
pub enum CheckOutcome {
    /// A conflict clause, proved valid (the LIRA backend): queue it with `Glue::push_proved`.
    Proved(ClauseBuf),
    /// Anything else. An `Unsat` here is another backend's, unverified.
    Result(ArithResult),
}

/// The outcome of [`ArithTranslator::check_partial_trail`].
pub enum PartialOutcome {
    /// A conflict clause, proved valid (the LIRA backend): queue it with `Glue::push_proved`.
    Proved(ClauseBuf),
    /// Anything else. An `Unsat` here is another backend's, unverified.
    Result(PartialCheckResult),
}

// Unverified: the model (`sat`) path, which carries no soundness claim for `unsat`, and the
// calls that only drive the backend. None of them touches the ghost records, the maps the
// invariant reads or the backend, except through the verified methods.
impl ArithTranslator {
    /// A translator for another backend, behind the trait (`ArithTranslator::new`). Outside the
    /// verified configuration: its conflicts are not verified.
    pub fn with_backend(
        backend: Box<dyn IncrementalArithSolver>,
        solver_state: &SolverState,
    ) -> Self {
        Self::new(Backend::Other(OtherBackend(backend)), solver_state)
    }

    /// Drain egraph merge queue and push equalities (verified `push_merges`). Returns new SAT
    /// lits.
    pub fn drain_merges(&mut self, solver_state: &mut SolverState) -> Vec<i32> {
        let merges = solver_state.egraph.drain_arithmetic_equalities();
        if merges.is_empty() {
            return Vec::new();
        }
        self.push_merges(merges, solver_state)
    }

    /// Cheap feasibility check on the current trail (no model, no NO probe; verified
    /// `check_partial`).
    pub fn check_partial_trail(&mut self, solver_state: &SolverState) -> PartialOutcome {
        match self.check_partial(solver_state) {
            PartialCheck::Conflict(clause) => PartialOutcome::Proved(clause),
            PartialCheck::Result(result) => PartialOutcome::Result(result),
        }
    }

    /// See [`IncrementalArithSolver::is_exact`].
    pub fn is_exact(&self) -> bool {
        match &self.backend {
            Backend::Lira(l) => l.is_exact(),
            Backend::Other(o) => o.0.is_exact(),
        }
    }

    /// Register all arithmetic terms (with report_in_model=true), call check (verified
    /// `check_backend`), and translate the result back.
    pub fn check(&mut self, solver_state: &mut SolverState) -> CheckOutcome {
        let arith_terms = solver_state.arithmetic_terms.clone();
        for term_id in &arith_terms {
            let egraph_id = solver_state.to_egraph_id(*term_id);
            let _ = self.register_model_var(egraph_id, solver_state);
        }
        let result = match self.check_backend(solver_state) {
            TheoryCheck::Conflict(clause) => return CheckOutcome::Proved(clause),
            TheoryCheck::Result(result) => result,
        };
        #[cfg(debug_assertions)]
        if let ArithCheckResult::Sat(buckets) = &result {
            self.debug_assert_one_value_per_class(buckets, solver_state);
        }
        CheckOutcome::Result(self.translate_result(result, solver_state))
    }

    /// Debug-build check of what `drain_merges` maintains: terms in one egraph class
    /// get the same value in the solver's model. Nelson-Oppen probing only compares
    /// class roots, so a missing equality would otherwise go unnoticed.
    #[cfg(debug_assertions)]
    fn debug_assert_one_value_per_class(
        &self,
        buckets: &DeterministicHashMap<IBig, DeterministicHashSet<VarId>>,
        solver_state: &SolverState,
    ) {
        let mut class_value: DeterministicHashMap<u32, (&IBig, u64)> = DeterministicHashMap::new();
        for (value, var_ids) in buckets {
            for var_id in var_ids {
                let Some(Some(uid)) = self.var_to_solver_uid.get(*var_id as usize) else {
                    continue;
                };
                let root = solver_state.egraph.find(solver_state.to_egraph_id(*uid));
                if let Some((other_value, other_uid)) = class_value.insert(root, (value, *uid)) {
                    assert!(
                        other_value == value,
                        "egraph-equal Int terms {} and {} have different arithmetic values {} and {}",
                        solver_state.get_term(other_uid),
                        solver_state.get_term(*uid),
                        other_value,
                        value
                    );
                }
            }
        }
    }

    fn translate_result(
        &self,
        result: ArithCheckResult,
        solver_state: &SolverState,
    ) -> ArithResult {
        match result {
            ArithCheckResult::Unsat(lits) => ArithResult::Unsat(lits, LiaStats::new()),
            ArithCheckResult::Sat(buckets) => {
                let mut translated: DeterministicHashMap<IBig, DeterministicHashSet<u64>> =
                    DeterministicHashMap::new();
                for (value, var_ids) in buckets {
                    let mut set = DeterministicHashSet::default();
                    for var_id in var_ids {
                        if let Some(Some(solver_uid)) = self.var_to_solver_uid.get(var_id as usize)
                        {
                            let egraph_id = solver_state.to_egraph_id(*solver_uid);
                            if solver_state.egraph.find(egraph_id) == egraph_id {
                                set.insert(*solver_uid);
                            }
                        }
                    }
                    if !set.is_empty() {
                        translated.insert(value, set);
                    }
                }
                ArithResult::Sat(translated, LiaStats::new())
            }
            ArithCheckResult::Unknown => ArithResult::Unknown,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use yaspar_ir::ast::{Context, Repr, Typecheck, alg};
    use yaspar_ir::untyped::UntypedAst;

    /// A solver state with the (registered) assertions of `input`, and a literal for each.
    fn state_of(input: &str) -> (SolverState, Vec<i32>) {
        let commands = UntypedAst.parse_script_str(input).expect("parse failed");
        let mut context = Context::new();
        let typed = commands.type_check(&mut context).expect("typecheck failed");
        let assertions: Vec<_> = typed
            .iter()
            .filter_map(|c| match c.repr() {
                alg::Command::Assert(t) => Some(t.clone()),
                _ => None,
            })
            .collect();
        let mut ss = SolverState::new(context, true, false, false, false);
        for a in &assertions {
            ss.insert_predecessor(a, None, None, false);
        }
        let lits = assertions
            .iter()
            .map(|a| ss.get_or_allocate_lit_for_term(a))
            .collect();
        (ss, lits)
    }

    fn sorted(mut v: Vec<i32>) -> Vec<i32> {
        v.sort();
        v
    }

    /// The LIRA backend's conflict reaches the propagator as a proved clause, from the full
    /// check and from the partial one, and it is the negation of the conflicting literals.
    #[test]
    fn lira_conflict_is_a_proved_clause() {
        let (mut ss, lits) = state_of(
            "(declare-const x Int) (declare-const y Int) (assert (<= (+ x y) 1)) (assert (>= (+ x y) 2))",
        );
        let mut t = ArithTranslator::with_lira(SolverConfig::default(), &ss);
        for lit in &lits {
            t.on_literal(*lit, &ss);
        }
        let expected = sorted(lits.iter().map(|l| -l).collect());
        match t.check_partial_trail(&ss) {
            PartialOutcome::Proved(b) => {
                assert_eq!(b.len(), 1);
                assert_eq!(sorted(b.get(0).clone()), expected);
            }
            PartialOutcome::Result(r) => panic!("expected a proved conflict, got {r:?}"),
        }
        match t.check(&mut ss) {
            CheckOutcome::Proved(b) => {
                assert_eq!(b.len(), 1);
                assert_eq!(sorted(b.get(0).clone()), expected);
            }
            CheckOutcome::Result(_) => panic!("expected a proved conflict"),
        }
    }

    /// Without a conflict, the LIRA backend's model reaches the propagator as before.
    #[test]
    fn lira_model_is_a_result() {
        let (mut ss, lits) = state_of("(declare-const x Int) (assert (<= x 1)) (assert (>= x 0))");
        let mut t = ArithTranslator::with_lira(SolverConfig::default(), &ss);
        for lit in &lits {
            t.on_literal(*lit, &ss);
        }
        assert!(matches!(
            t.check(&mut ss),
            CheckOutcome::Result(ArithResult::Sat(_, _))
        ));
    }

    fn keys() -> Vec<Coefficient> {
        let mut ks = vec![Coefficient::Constant];
        for a in 0..4 {
            ks.push(Coefficient::Term(a));
            for b in 0..4 {
                ks.push(Coefficient::Div(a, b));
                ks.push(Coefficient::Mod(a, b));
            }
        }
        ks
    }

    /// `key_cmp` is the derived `Ord` of `Coefficient`, which orders the `BTreeMap` the
    /// coefficient maps replace.
    #[test]
    fn key_cmp_is_the_derived_order() {
        for a in keys() {
            for b in keys() {
                assert_eq!(key_cmp(&a, &b), a.cmp(&b), "{a:?} vs {b:?}");
            }
        }
    }

    fn entries(m: &CoeffMap) -> Vec<(Coefficient, IBig)> {
        m.entries.clone()
    }

    /// `add` and `scaled` keep the same entries, in the same order, as `BTreeMap`'s
    /// `entry(k).or_insert(0) += c` and insert-all.
    #[test]
    fn coeff_map_matches_btree_map() {
        let ks = keys();
        let mut m = CoeffMap::constant(IBig::ZERO);
        let mut b: BTreeMap<Coefficient, IBig> = BTreeMap::new();
        b.insert(Coefficient::Constant, IBig::ZERO);
        let mut x: u64 = 7;
        for _ in 0..500 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let k = ks[(x >> 33) as usize % ks.len()];
            let c = IBig::from(((x >> 13) % 7) as i64 - 3);
            m.add(k, c.clone(), Ghost::assume_new());
            *b.entry(k).or_insert(IBig::ZERO) += c;
            let expected: Vec<_> = b.iter().map(|(k, c)| (*k, c.clone())).collect();
            assert_eq!(entries(&m), expected);
        }
        let k = IBig::from(-5);
        let scaled: Vec<_> = b.iter().map(|(key, c)| (*key, &k * c)).collect();
        assert_eq!(entries(&m.scaled(&k)), scaled);
        assert_eq!(
            entries(&CoeffMap::opaque(3)),
            vec![
                (Coefficient::Term(3), IBig::ONE),
                (Coefficient::Constant, IBig::ZERO)
            ]
        );
        assert_eq!(
            entries(&CoeffMap::divmod(true, 1, 2)),
            vec![
                (Coefficient::Constant, IBig::ZERO),
                (Coefficient::Mod(1, 2), IBig::ONE)
            ]
        );
    }
}
