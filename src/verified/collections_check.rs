// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Verified smoke tests for the collection specs (P1.5). They check that verified code can
//! use each collection Sundance relies on, at the concrete types Sundance uses, and prove
//! something about the result. Compiled only under Verus.

use crate::utils::{
    DeterministicHashMap, DeterministicHashSet, FastDeterministicHashMap, FastDeterministicHashSet,
};
use crate::verified::collections_spec::*;
use vstd::prelude::*;

verus! {

broadcast use {
    group_collections_axioms,
    vstd::std_specs::hash::group_hash_axioms,
    vstd::std_specs::btree::group_btree_axioms,
};

/// `CNFCache.var_map` / `var_map_reverse` shape (FxHash).
fn check_fx_map() {
    let mut m: FastDeterministicHashMap<u64, i32> = FastDeterministicHashMap::default();
    let mut rev: FastDeterministicHashMap<i32, u64> = FastDeterministicHashMap::default();
    m.insert(17, 3);
    rev.insert(3, 17);
    m.insert(18, 4);
    assert(m@[17] == 3 && rev@[3] == 17);
    let g = m.get(&17);
    assert(g == Some(&3i32));
    let n = m.get(&19);
    assert(n is None);
    let k = m.contains_key(&18);
    assert(k);
}

fn check_fx_set() {
    let mut s: FastDeterministicHashSet<i32> = FastDeterministicHashSet::default();
    s.insert(5);
    let c = s.contains(&5);
    assert(c);
    assert(!s@.contains(6));
}

fn check_btree() {
    let mut m: DeterministicHashMap<u32, u64> = DeterministicHashMap::new();
    m.insert(1, 10);
    m.insert(2, 20);
    let g = m.get(&2);
    assert(g == Some(&20u64));
    let mut s: DeterministicHashSet<i32> = DeterministicHashSet::new();
    s.insert(-3);
    assert(s@.contains(-3i32));
}

fn check_id_map() {
    let mut m = id_map_new();
    id_map_insert(&mut m, 100, 1);
    id_map_insert(&mut m, 200, 2);
    let a = id_map_get_by_left(&m, 100);
    assert(a == Some(1u32));
    let b = id_map_get_by_right(&m, 2);
    assert(b == Some(200u64));
    // Re-inserting a right value drops its old pair.
    id_map_insert(&mut m, 300, 1);
    let c = id_map_get_by_left(&m, 100);
    assert(c is None);
    let d = id_map_get_by_right(&m, 1);
    assert(d == Some(300u64));
}

/// Injectivity lets a right-lookup recover the left key.
proof fn check_id_map_injective(m: IdMap, a: u64, b: u64)
    requires
        id_map_view(m).contains_key(a),
        id_map_view(m).contains_key(b),
        id_map_view(m)[a] == id_map_view(m)[b],
    ensures
        a == b,
{
}

} // verus!
