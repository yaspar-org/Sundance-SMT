// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The internal variables of the incremental arithmetic backend, and their values in an
//! interpretation (verified).
//!
//! The backend (`incremental_solver/lira.rs`) works over internal [`Var`]s, which it allocates
//! from one counter: a fresh variable for each free `VarId`, a quotient variable for each
//! `div(a, n)` by a non-zero constant, an opaque variable for each other `div` / `mod`, and a
//! slack for each multi-variable form (and each quotient row). [`VarAlloc`] is that counter; it
//! records, as ghost state, what each variable it allocated stands for (its [`Origin`]).
//!
//! **The valuation.** Given an interpretation `I` and the values `w` of the `VarId`s (the
//! translator's `ArithTranslator::val(I)`: each `VarId`'s term's value), every allocated
//! variable has a value (`lira_y0`): a free variable the value of its `VarId`, a quotient
//! `(div w(a) n)` as `I` has it, an opaque variable `(div w(a) w(b))` or `(mod w(a) w(b))`. A
//! slack's value is then given by its definition: `lira_val` extends the valuation by the
//! basis's definitions in order (`verified/valuation.rs`). `lemma_lira_val`: the result is an
//! integral valuation that satisfies every definition, and on every variable that is not a
//! slack it is the value of what the variable stands for.

use crate::arithmetic::incremental_solver::VarId;
use crate::arithmetic::lia::solver_result::SolverResult;
use crate::arithmetic::lia::variables::{Var, VarType};
use crate::verified::basis::solver_error;
#[cfg(verus_only)]
use crate::verified::basis::*;
#[cfg(verus_only)]
use crate::verified::dashu_spec::*;
#[cfg(verus_only)]
use crate::verified::linear_rel::int_val;
#[cfg(verus_only)]
use crate::verified::valuation::*;
use dashu::integer::IBig;
#[cfg(verus_only)]
use sundance_spec::lin::divmod;
#[cfg(verus_only)]
use sundance_spec::rat::*;
#[cfg(verus_only)]
use sundance_spec::rel::*;
#[cfg(verus_only)]
use sundance_spec::semantics::{Interp, smt_div};
use vstd::prelude::*;

verus! {

/// What an internal variable stands for.
pub enum Origin {
    /// The free `VarId` it was allocated for.
    Free(VarId),
    /// The quotient `(div a n)` of the `VarId` `a` by the non-zero constant `n`.
    Quot(VarId, IBig),
    /// `(div a b)` (`false`) or `(mod a b)` (`true`) of two `VarId`s, the divisor not a
    /// non-zero constant.
    Opaque(bool, VarId, VarId),
    /// A slack: its value is its definition's (`lira_val`).
    Slack,
}

/// The value of what a variable stands for, in `I`, where the `VarId`s have the values `w`. A
/// slack's value comes from its definition instead; here it is `0`.
pub open spec fn origin_val(I: Interp, w: spec_fn(nat) -> int, o: Origin) -> int {
    match o {
        Origin::Free(x) => w(x as nat),
        Origin::Quot(a, n) => smt_div(I, w(a as nat), ibig_val(n)),
        Origin::Opaque(is_mod, a, b) => divmod(I, is_mod, w(a as nat), w(b as nat)),
        Origin::Slack => 0,
    }
}

/// The valuation of the allocated variables (`0` for any other).
pub open spec fn lira_y0(I: Interp, w: spec_fn(nat) -> int, origins: Map<usize, Origin>) -> spec_fn(Var) -> Rat {
    |v: Var|
        if v.typ == VarType::Int && origins.contains_key(v.id) {
            rat(origin_val(I, w, origins[v.id]))
        } else {
            rzero()
        }
}

/// **The valuation of the backend's variables** in `I`: `lira_y0`, with each slack of `defs`
/// (the basis's definitions) given the value of its definition.
pub open spec fn lira_val(I: Interp, w: spec_fn(nat) -> int, origins: Map<usize, Origin>, defs: Seq<Def>) -> spec_fn(Var) -> Rat {
    def_val(defs, lira_y0(I, w, origins))
}

/// `lira_y0` is an integral valuation.
pub proof fn lemma_lira_y0(I: Interp, w: spec_fn(nat) -> int, origins: Map<usize, Origin>)
    ensures
        val_wf(lira_y0(I, w, origins)),
        int_val(lira_y0(I, w, origins)),
{
    let y0 = lira_y0(I, w, origins);
    assert forall|v: Var| (#[trigger] y0(v)).wf() && ris_int(y0(v)) by {
        if v.typ == VarType::Int && origins.contains_key(v.id) {
            lemma_rat_int(origin_val(I, w, origins[v.id]), 0);
        } else {
            lemma_rat_int(0, 0);
        }
    }
}

/// **The valuation of the backend.** For the basis's definitions `defs` (well founded, integral on `Int`
/// slacks: `Basis::inv`, or a `Refutation`'s), `lira_val` is an integral valuation that
/// satisfies every definition, and every allocated `Int` variable that is not a slack of `defs`
/// has the value of what it stands for.
pub proof fn lemma_lira_val(I: Interp, w: spec_fn(nat) -> int, origins: Map<usize, Origin>, defs: Seq<Def>)
    requires
        defs_ord(defs),
        defs_int(defs),
    ensures
        val_wf(lira_val(I, w, origins, defs)),
        int_val(lira_val(I, w, origins, defs)),
        defs_hold(defs, lira_val(I, w, origins, defs)),
        forall|v: Var|
            v.typ == VarType::Int && origins.contains_key(v.id) && !is_slack(defs, v) ==> #[trigger] lira_val(I, w, origins, defs)(v)
                == rat(origin_val(I, w, origins[v.id])),
{
    lemma_lira_y0(I, w, origins);
    lemma_valuation(defs, lira_y0(I, w, origins));
}

/// The allocator of the backend's internal variables: the next id, and what each allocated
/// variable stands for, both as exec data (`list`, read by [`VarAlloc::origin_of`]) and as the
/// ghost map `origins`. Every allocated variable is an `Int` variable with an id below the next
/// one, so two allocations never return the same variable.
pub struct VarAlloc {
    next: usize,
    /// The origin of each allocated id, from `first` on.
    list: Vec<Origin>,
    first: Ghost<usize>,
    origins: Ghost<Map<usize, Origin>>,
}

// The origins are ghost: the arguments that only build them are unused in a plain build.
#[allow(unused_variables)]
impl VarAlloc {
    /// The allocator's invariant: the exec list and the ghost map agree, and hold exactly the
    /// ids from the first one up to the next one. (Not a type invariant: `fresh` pushes to the
    /// list, which may unwind.)
    pub closed spec fn wf(&self) -> bool {
        &&& 2 <= self.first@
        &&& self.first@ <= self.next
        &&& self.list@.len() == self.next - self.first@
        &&& forall|id: usize| #[trigger] self.origins@.contains_key(id) <==> self.first@ <= id < self.next
        &&& forall|id: usize| #[trigger] self.origins@.contains_key(id) ==> self.origins@[id] == self.list@[id - self.first@]
    }

    /// What each allocated variable (by id) stands for.
    pub closed spec fn origins(&self) -> Map<usize, Origin> {
        self.origins@
    }

    /// The id the next allocation gets.
    pub closed spec fn next_s(&self) -> usize {
        self.next
    }

    /// Every allocated id is below the next one.
    pub proof fn lemma_below(&self)
        requires
            self.wf(),
        ensures
            forall|id: usize| #[trigger] self.origins().contains_key(id) ==> id < self.next_s(),
    {
    }

    /// Ids `0` and `1` are never allocated (they are the seed row's).
    pub proof fn lemma_reserved(&self)
        requires
            self.wf(),
        ensures
            forall|id: usize| #[trigger] self.origins().contains_key(id) ==> id >= 2,
    {
    }

    /// An allocator whose first variable gets the id `first` (the ids below it are the caller's).
    pub fn new(first: usize) -> (r: VarAlloc)
        requires
            first >= 2,
        ensures
            r.wf(),
            r.origins() == Map::<usize, Origin>::empty(),
            r.next_s() == first,
    {
        VarAlloc { next: first, list: Vec::new(), first: Ghost(first), origins: Ghost(Map::empty()) }
    }

    /// The id the next allocation gets.
    pub fn next_id(&self) -> (r: usize)
        ensures
            r == self.next_s(),
    {
        self.next
    }

    /// What the variable with id `id` stands for, if it was allocated.
    pub fn origin_of(&self, id: usize) -> (r: Option<&Origin>)
        requires
            self.wf(),
        ensures
            r matches Some(o) ==> self.origins().contains_key(id) && self.origins()[id] == *o,
            r is None ==> !self.origins().contains_key(id),
    {
        if id < self.next && id >= self.next - self.list.len() {
            let ghost first = self.first@;
            assert(self.next - self.list@.len() == first);
            Some(&self.list[id - (self.next - self.list.len())])
        } else {
            None
        }
    }

    /// A fresh `Int` variable standing for `o`; an error if the ids are exhausted.
    fn fresh(&mut self, o: Origin) -> (r: SolverResult<Var>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r matches Ok(v) ==> {
                &&& v == Var { id: old(self).next_s(), typ: VarType::Int }
                &&& !old(self).origins().contains_key(v.id)
                &&& final(self).origins() == old(self).origins().insert(v.id, o)
                &&& final(self).next_s() == old(self).next_s() + 1
            },
            r is Err ==> final(self).origins() == old(self).origins() && final(self).next_s() == old(self).next_s(),
    {
        if self.next == usize::MAX {
            return Err(solver_error("lira-inc: out of internal variable ids"));
        }
        let id = self.next;
        let ghost o2 = o;
        self.list.push(o);
        self.next = id + 1;
        self.origins = Ghost(self.origins@.insert(id, o2));
        proof {
            assert forall|k: usize| #[trigger] self.origins@.contains_key(k) implies self.origins@[k] == self.list@[k - self.first@] by {
                if k != id {
                    assert(old(self).origins@.contains_key(k));
                }
            }
        }
        Ok(Var { id, typ: VarType::Int })
    }

    /// A fresh variable for the free `VarId` `x`.
    pub fn fresh_free(&mut self, x: VarId) -> (r: SolverResult<Var>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r matches Ok(v) ==> {
                &&& v == Var { id: old(self).next_s(), typ: VarType::Int }
                &&& !old(self).origins().contains_key(v.id)
                &&& final(self).origins() == old(self).origins().insert(v.id, Origin::Free(x))
                &&& final(self).next_s() == old(self).next_s() + 1
            },
            r is Err ==> final(self).origins() == old(self).origins() && final(self).next_s() == old(self).next_s(),
    {
        self.fresh(Origin::Free(x))
    }

    /// A fresh variable for the quotient `(div a n)`, `n` a non-zero constant.
    pub fn fresh_quotient(&mut self, a: VarId, n: IBig) -> (r: SolverResult<Var>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r matches Ok(v) ==> {
                &&& v == Var { id: old(self).next_s(), typ: VarType::Int }
                &&& !old(self).origins().contains_key(v.id)
                &&& final(self).origins() == old(self).origins().insert(v.id, Origin::Quot(a, n))
                &&& final(self).next_s() == old(self).next_s() + 1
            },
            r is Err ==> final(self).origins() == old(self).origins() && final(self).next_s() == old(self).next_s(),
    {
        self.fresh(Origin::Quot(a, n))
    }

    /// A fresh variable for `(div a b)` (`is_mod` false) or `(mod a b)`.
    pub fn fresh_opaque(&mut self, is_mod: bool, a: VarId, b: VarId) -> (r: SolverResult<Var>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r matches Ok(v) ==> {
                &&& v == Var { id: old(self).next_s(), typ: VarType::Int }
                &&& !old(self).origins().contains_key(v.id)
                &&& final(self).origins() == old(self).origins().insert(v.id, Origin::Opaque(is_mod, a, b))
                &&& final(self).next_s() == old(self).next_s() + 1
            },
            r is Err ==> final(self).origins() == old(self).origins() && final(self).next_s() == old(self).next_s(),
    {
        self.fresh(Origin::Opaque(is_mod, a, b))
    }

    /// A fresh slack variable.
    pub fn fresh_slack(&mut self) -> (r: SolverResult<Var>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r matches Ok(v) ==> {
                &&& v == Var { id: old(self).next_s(), typ: VarType::Int }
                &&& !old(self).origins().contains_key(v.id)
                &&& final(self).origins() == old(self).origins().insert(v.id, Origin::Slack)
                &&& final(self).next_s() == old(self).next_s() + 1
            },
            r is Err ==> final(self).origins() == old(self).origins() && final(self).next_s() == old(self).next_s(),
    {
        self.fresh(Origin::Slack)
    }
}

} // verus!

impl std::fmt::Debug for VarAlloc {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("VarAlloc")
            .field("next", &self.next)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allocations_are_sequential_int_vars() {
        let mut a = VarAlloc::new(2);
        assert_eq!(a.fresh_free(0).unwrap(), Var::int(2));
        assert_eq!(a.fresh_quotient(0, IBig::from(3)).unwrap(), Var::int(3));
        assert_eq!(a.fresh_opaque(true, 0, 1).unwrap(), Var::int(4));
        assert_eq!(a.fresh_slack().unwrap(), Var::int(5));
        assert_eq!(a.next_id(), 6);
    }

    #[test]
    fn exhausted_ids_are_an_error() {
        let mut a = VarAlloc::new(usize::MAX);
        assert!(a.fresh_slack().is_err());
        assert_eq!(a.next_id(), usize::MAX);
    }
}
