// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The meaning of a branch-and-bound conflict, and why combining the conflicts of two branches
//! is sound.
//!
//! Branch-and-bound (`arithmetic/lia/lira_solver.rs`, with its bounds and conflicts kept by the
//! verified [`crate::verified::basis::Basis`]) explores a tree whose nodes differ only in their
//! bounds. A node picks an integer variable `x` and a bound `k`; its *floor* child is the node
//! with the upper bound of `x` replaced by `k`, and its *ceil* child the node with the lower
//! bound of `x` replaced by `k + 1` (`set_side`). A conflict is a list of [`BoundRef`]s, each
//! naming one side of one variable's bounds, and it means something only together with the
//! bounds of the node it was found at: **no integer valuation that satisfies the definitions
//! satisfies every cited bound of that node** (`int_inf`).
//!
//! What is proved here:
//! * `lemma_drop_branch`: a child's conflict that does not cite the bound the child replaced is
//!   a conflict of the node, because every bound it cites is the node's;
//! * `lemma_resolve`: if both children have conflicts, the floor one without `U(x)` together
//!   with the ceil one without `L(x)` is a conflict of the node. An integer `x` is at most `k`
//!   or at least `k + 1` (`lemma_qd_int_split`), so a valuation satisfying the node's cited
//!   bounds satisfies every bound one of the two children cites;
//! * `lemma_crossed`: a branch bound that crosses the opposite bound of `x` makes that child
//!   infeasible with the conflict `{L(x), U(x)}`;
//! * `lemma_int_inf_superset`: citing more bounds keeps a conflict.
//!
//! The resolution needs `x` to be the variable of exactly one record (the replaced bound is the
//! only bound of `x` on that side), which the basis invariant gives (distinct variable ids).

use crate::arithmetic::lia::bounds::Bounds;
use crate::arithmetic::lia::qdelta::QDelta;
use crate::arithmetic::lia::solver_result::{BoundRef, BoundSide};
use crate::arithmetic::lia::variables::{Var, VarType};
use crate::verified::basis::{Def, bound_sat, defs_hold};
use crate::verified::linear_rel::int_val;
use crate::verified::qdelta::lemma_qdelta_wf;
use sundance_spec::qdelta::*;
use sundance_spec::rat::*;
use sundance_spec::rel::val_wf;
use vstd::prelude::*;

verus! {

/// The bound on the branch side of `b`: the lower bound for the ceil child, the upper bound for
/// the floor child.
pub open spec fn side_of(b: Bounds<QDelta>, ceil: bool) -> Option<QDelta> {
    if ceil {
        b.lower
    } else {
        b.upper
    }
}

/// The bounds `s` with the branch side of record `i` replaced by `v`.
pub open spec fn set_side(s: Seq<Bounds<QDelta>>, i: int, ceil: bool, v: Option<QDelta>) -> Seq<Bounds<QDelta>> {
    s.update(
        i,
        if ceil {
            Bounds { lower: v, upper: s[i].upper }
        } else {
            Bounds { lower: s[i].lower, upper: v }
        },
    )
}

/// The bound a branch on `x` replaces: `L(x)` for the ceil child, `U(x)` for the floor child.
pub open spec fn branch_ref(x: Var, ceil: bool) -> BoundRef {
    BoundRef { var: x, side: if ceil { BoundSide::Lower } else { BoundSide::Upper } }
}

/// The value of a branch bound on `k`: `k` for the floor child (`x <= k`), `k + 1` for the ceil
/// child (`x >= k + 1`).
pub open spec fn branch_val(k: int, ceil: bool) -> QD {
    qof(rat(if ceil { k + 1 } else { k }))
}

/// The valuation `y` satisfies the bound `b` cites in the bounds `st` of the records of `vars`:
/// the `b.side` bound of every record whose variable is `b.var`.
pub open spec fn sat_in(st: Seq<Bounds<QDelta>>, vars: Seq<Var>, y: spec_fn(Var) -> Rat, b: BoundRef) -> bool {
    forall|j: int|
        #![trigger st[j]]
        0 <= j < st.len() && j < vars.len() && vars[j] == b.var ==> bound_sat(st[j], b.side, qof(y(b.var)))
}

/// **The conflict `c` of the bounds `st`**: no integer valuation that satisfies the definitions
/// satisfies every bound `c` cites in `st`.
pub open spec fn int_inf(defs: Seq<Def>, vars: Seq<Var>, st: Seq<Bounds<QDelta>>, c: Seq<BoundRef>) -> bool {
    forall|y: spec_fn(Var) -> Rat|
        val_wf(y) && int_val(y) && #[trigger] defs_hold(defs, y) ==> exists|k: int| 0 <= k < c.len() && !sat_in(st, vars, y, #[trigger] c[k])
}

/// Only record `i` has the variable `vars[i]`.
pub open spec fn unique_at(vars: Seq<Var>, i: int) -> bool {
    forall|j: int| 0 <= j < vars.len() && j != i ==> #[trigger] vars[j] != vars[i]
}

/// A bound other than the one a child replaced is the same in the node and in the child.
pub proof fn lemma_sat_child(
    node: Seq<Bounds<QDelta>>,
    vars: Seq<Var>,
    i: int,
    ceil: bool,
    v: Option<QDelta>,
    y: spec_fn(Var) -> Rat,
    b: BoundRef,
)
    requires
        0 <= i < node.len(),
        i < vars.len(),
        b != branch_ref(vars[i], ceil),
        sat_in(node, vars, y, b),
    ensures
        sat_in(set_side(node, i, ceil, v), vars, y, b),
{
    let ch = set_side(node, i, ceil, v);
    assert forall|j: int| 0 <= j < ch.len() && j < vars.len() && vars[j] == b.var implies bound_sat(#[trigger] ch[j], b.side, qof(y(b.var))) by {
        assert(bound_sat(node[j], b.side, qof(y(b.var))));
        if j == i {
            // `b` names `x`, so it is the other side.
            assert(b.side != branch_ref(vars[i], ceil).side);
        }
    }
}

/// A child's conflict that does not cite the bound the child replaced is a conflict of the node.
pub proof fn lemma_drop_branch(
    defs: Seq<Def>,
    vars: Seq<Var>,
    node: Seq<Bounds<QDelta>>,
    i: int,
    ceil: bool,
    v: Option<QDelta>,
    c: Seq<BoundRef>,
)
    requires
        0 <= i < node.len(),
        i < vars.len(),
        int_inf(defs, vars, set_side(node, i, ceil, v), c),
        !c.contains(branch_ref(vars[i], ceil)),
    ensures
        int_inf(defs, vars, node, c),
{
    let ch = set_side(node, i, ceil, v);
    assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && #[trigger] defs_hold(defs, y) implies exists|k: int|
        0 <= k < c.len() && !sat_in(node, vars, y, #[trigger] c[k]) by {
        let k = choose|k: int| 0 <= k < c.len() && !sat_in(ch, vars, y, #[trigger] c[k]);
        if sat_in(node, vars, y, c[k]) {
            assert(c.contains(c[k]));
            lemma_sat_child(node, vars, i, ceil, v, y, c[k]);
        }
    }
}

/// The branch bound itself: `x`'s value is on the child's side of `k`, so the child's replaced
/// bound is satisfied.
proof fn lemma_sat_branch(
    node: Seq<Bounds<QDelta>>,
    vars: Seq<Var>,
    i: int,
    ceil: bool,
    q: QDelta,
    k: int,
    y: spec_fn(Var) -> Rat,
)
    requires
        0 <= i < node.len(),
        i < vars.len(),
        unique_at(vars, i),
        val_wf(y),
        qeq(q@, branch_val(k, ceil)),
        ceil ==> qle(branch_val(k, ceil), qof(y(vars[i]))),
        !ceil ==> qle(qof(y(vars[i])), branch_val(k, ceil)),
    ensures
        sat_in(set_side(node, i, ceil, Some(q)), vars, y, branch_ref(vars[i], ceil)),
{
    let ch = set_side(node, i, ceil, Some(q));
    let b = branch_ref(vars[i], ceil);
    lemma_qdelta_wf(q);
    let yx = qof(y(vars[i]));
    assert(y(vars[i]).wf());
    lemma_rat_int(0, 0);
    lemma_rat_int(k, k);
    lemma_rat_int(k + 1, k + 1);
    lemma_qeq_equiv(q@, branch_val(k, ceil), q@);
    assert forall|j: int| 0 <= j < ch.len() && j < vars.len() && vars[j] == b.var implies bound_sat(#[trigger] ch[j], b.side, qof(y(b.var))) by {
        if j != i {
            assert(vars[j] != vars[i]);
        }
        if ceil {
            lemma_qle_cong(branch_val(k, ceil), q@, yx, yx);
        } else {
            lemma_qle_cong(yx, yx, branch_val(k, ceil), q@);
        }
    }
}

/// Both children of a node on the integer variable `vars[i]` have conflicts: the floor one
/// without `U(x)` together with the ceil one without `L(x)` is a conflict of the node.
pub proof fn lemma_resolve(
    defs: Seq<Def>,
    vars: Seq<Var>,
    node: Seq<Bounds<QDelta>>,
    i: int,
    k: int,
    qf: QDelta,
    qc: QDelta,
    cf: Seq<BoundRef>,
    cc: Seq<BoundRef>,
    r: Seq<BoundRef>,
)
    requires
        0 <= i < node.len(),
        i < vars.len(),
        vars[i].typ == VarType::Int,
        unique_at(vars, i),
        qeq(qf@, branch_val(k, false)),
        qeq(qc@, branch_val(k, true)),
        int_inf(defs, vars, set_side(node, i, false, Some(qf)), cf),
        int_inf(defs, vars, set_side(node, i, true, Some(qc)), cc),
        forall|a: int| 0 <= a < cf.len() && cf[a] != branch_ref(vars[i], false) ==> r.contains(#[trigger] cf[a]),
        forall|a: int| 0 <= a < cc.len() && cc[a] != branch_ref(vars[i], true) ==> r.contains(#[trigger] cc[a]),
    ensures
        int_inf(defs, vars, node, r),
{
    let x = vars[i];
    let fs = set_side(node, i, false, Some(qf));
    let cs = set_side(node, i, true, Some(qc));
    assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && #[trigger] defs_hold(defs, y) implies exists|a: int|
        0 <= a < r.len() && !sat_in(node, vars, y, #[trigger] r[a]) by {
        if forall|a: int| 0 <= a < r.len() ==> sat_in(node, vars, y, #[trigger] r[a]) {
            assert(y(x).wf());
            assert(ris_int(y(x)));
            lemma_qd_int_split(y(x), k);
            if qle(qof(y(x)), qof(rat(k))) {
                lemma_sat_branch(node, vars, i, false, qf, k, y);
                let a = choose|a: int| 0 <= a < cf.len() && !sat_in(fs, vars, y, #[trigger] cf[a]);
                if cf[a] != branch_ref(x, false) {
                    let b = choose|b: int| 0 <= b < r.len() && r[b] == cf[a];
                    assert(sat_in(node, vars, y, r[b]));
                    lemma_sat_child(node, vars, i, false, Some(qf), y, cf[a]);
                }
            } else {
                lemma_sat_branch(node, vars, i, true, qc, k, y);
                let a = choose|a: int| 0 <= a < cc.len() && !sat_in(cs, vars, y, #[trigger] cc[a]);
                if cc[a] != branch_ref(x, true) {
                    let b = choose|b: int| 0 <= b < r.len() && r[b] == cc[a];
                    assert(sat_in(node, vars, y, r[b]));
                    lemma_sat_child(node, vars, i, true, Some(qc), y, cc[a]);
                }
            }
        }
    }
}

/// A branch bound `q` that crosses the opposite bound of record `i`: no `Q_δ` value is within
/// both. Then `{L(x), U(x)}` is a conflict of the child.
pub proof fn lemma_crossed(defs: Seq<Def>, vars: Seq<Var>, node: Seq<Bounds<QDelta>>, i: int, ceil: bool, q: QDelta)
    requires
        0 <= i < node.len(),
        i < vars.len(),
        ceil ==> node[i].upper is Some && forall|x: QD| x.wf() ==> !(qle(q@, x) && #[trigger] qle(x, node[i].upper->Some_0@)),
        !ceil ==> node[i].lower is Some && forall|x: QD| x.wf() ==> !(#[trigger] qle(node[i].lower->Some_0@, x) && qle(x, q@)),
    ensures
        int_inf(
            defs,
            vars,
            set_side(node, i, ceil, Some(q)),
            seq![BoundRef { var: vars[i], side: BoundSide::Lower }, BoundRef { var: vars[i], side: BoundSide::Upper }],
        ),
{
    let ch = set_side(node, i, ceil, Some(q));
    let x = vars[i];
    let c = seq![BoundRef { var: x, side: BoundSide::Lower }, BoundRef { var: x, side: BoundSide::Upper }];
    assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && #[trigger] defs_hold(defs, y) implies exists|a: int|
        0 <= a < c.len() && !sat_in(ch, vars, y, #[trigger] c[a]) by {
        if sat_in(ch, vars, y, c[0]) && sat_in(ch, vars, y, c[1]) {
            let yx = qof(y(x));
            assert(y(x).wf());
            lemma_rat_int(0, 0);
            assert(yx.wf());
            assert(bound_sat(ch[i], BoundSide::Lower, yx));
            assert(bound_sat(ch[i], BoundSide::Upper, yx));
        }
        assert(c[0] == BoundRef { var: x, side: BoundSide::Lower });
        assert(c[1] == BoundRef { var: x, side: BoundSide::Upper });
    }
}

/// Citing more bounds keeps a conflict.
pub proof fn lemma_int_inf_superset(defs: Seq<Def>, vars: Seq<Var>, st: Seq<Bounds<QDelta>>, c: Seq<BoundRef>, c2: Seq<BoundRef>)
    requires
        int_inf(defs, vars, st, c),
        forall|k: int| 0 <= k < c.len() ==> c2.contains(#[trigger] c[k]),
    ensures
        int_inf(defs, vars, st, c2),
{
    assert forall|y: spec_fn(Var) -> Rat| val_wf(y) && int_val(y) && #[trigger] defs_hold(defs, y) implies exists|k: int|
        0 <= k < c2.len() && !sat_in(st, vars, y, #[trigger] c2[k]) by {
        let k = choose|k: int| 0 <= k < c.len() && !sat_in(st, vars, y, #[trigger] c[k]);
        assert(c2.contains(c[k]));
        let k2 = choose|k2: int| 0 <= k2 < c2.len() && c2[k2] == c[k];
        assert(!sat_in(st, vars, y, c2[k2]));
    }
}

} // verus!
