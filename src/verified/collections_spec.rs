// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Specifications for the collections that verified code uses (P1.5).
//!
//! * `DeterministicHashMap` / `DeterministicHashSet` (`BTreeMap` / `BTreeSet`): vstd's specs
//!   (`vstd::std_specs::btree`) apply directly. They need `key_obeys_cmp_spec::<K>()`, which
//!   vstd proves for the primitive key types Sundance uses (`u32`, `u64`, `i32`).
//! * `FastDeterministicHashMap` / `FastDeterministicHashSet` (std `HashMap` / `HashSet` with
//!   `BuildHasherDefault<FxHasher>`): vstd's specs (`vstd::std_specs::hash`) are generic in the
//!   hasher, but they apply only if `builds_valid_hashers::<S>()`. vstd states that only for
//!   `RandomState`. **TRUSTED (T-L1)**: [`axiom_fx_builds_valid_hashers`] states it for FxHash.
//! * `bimap::BiHashMap<u64, u32, Fx, Fx>` (`SolverState::id_map`): no vstd spec exists.
//!   **TRUSTED (T-L2)**: the opaque [`IdMap`] is viewed as an injective `Map<u64, u32>`
//!   ([`id_map_view`]), and the wrappers below specify the operations Sundance calls.
//!
//! The wrappers are `#[inline(always)]` one-liners, so they have no run-time cost.
//!
//! Map keys of type `Term` (hash-consed handles) would also need `obeys_key_model::<Term>()`.
//! None of the maps on the verified path is keyed by `Term` (they are keyed by `uid`), so
//! that fact is not assumed.

use rustc_hash::FxHasher;
use std::hash::BuildHasherDefault;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::std_specs::hash::builds_valid_hashers;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFxHasher(FxHasher);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(H)]
pub struct ExBuildHasherDefault<H>(BuildHasherDefault<H>);

/// The hash builder of `FastDeterministicHashMap` / `Set` and of `SolverState::id_map`.
pub type FxBuild = BuildHasherDefault<FxHasher>;

/// TRUSTED (T-L1): FxHash's builder satisfies vstd's hasher model. Every `FxHasher` it builds
/// starts in the same state (`BuildHasherDefault` calls `FxHasher::default()`), and the digest
/// is a deterministic function of the bytes written. That is what `builds_valid_hashers`
/// requires; vstd assumes the same for `RandomState`.
pub broadcast axiom fn axiom_fx_builds_valid_hashers()
    ensures
        #[trigger] builds_valid_hashers::<FxBuild>(),
;

// ---------------------------------------------------------------------------
// bimap (SolverState::id_map)
// ---------------------------------------------------------------------------

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(LS)]
#[verifier::reject_recursive_types(RS)]
pub struct ExBiHashMap<L, R, LS, RS>(bimap::BiHashMap<L, R, LS, RS>);

/// `SolverState::id_map`: solver term uid <-> e-graph id.
pub type IdMap = bimap::BiHashMap<u64, u32, FxBuild, FxBuild>;

/// TRUSTED (T-L2): the left-to-right pairs of the bimap.
pub uninterp spec fn id_map_view(m: IdMap) -> Map<u64, u32>;

/// Two left values map to the same right value only if they are equal.
pub open spec fn map_injective<K, V>(m: Map<K, V>) -> bool {
    forall|a: K, b: K|
        #![trigger m[a], m[b]]
        m.contains_key(a) && m.contains_key(b) && m[a] == m[b] ==> a == b
}

/// TRUSTED (T-L2): a bimap is a bijection between its left and right values. bimap keeps
/// this by construction: `insert` first removes any pair with the same left or the same right
/// value.
pub broadcast axiom fn axiom_id_map_injective(m: IdMap)
    ensures
        map_injective(#[trigger] id_map_view(m)),
;

/// `m2` is what `insert(l, r)` leaves of `m`: every pair with left value `l` or right value
/// `r` is removed, then `(l, r)` is added.
pub open spec fn bimap_inserted(m: Map<u64, u32>, m2: Map<u64, u32>, l: u64, r: u32) -> bool {
    &&& m2.contains_key(l) && m2[l] == r
    &&& forall|a: u64| #![trigger m2.contains_key(a)] #![trigger m.contains_key(a)]
        a != l ==> (m2.contains_key(a) <==> (m.contains_key(a) && m[a] != r))
    &&& forall|a: u64| #![trigger m2[a]] a != l && m2.contains_key(a) ==> m2[a] == m[a]
}

/// TRUSTED (T-L2): `BiHashMap::default()` is empty.
#[verifier::external_body]
#[inline(always)]
pub fn id_map_new() -> (m: IdMap)
    ensures
        id_map_view(m) == Map::<u64, u32>::empty(),
{
    bimap::BiHashMap::default()
}

/// TRUSTED (T-L2): `BiHashMap::insert` (bimap `hash.rs`: `remove_by_left`, `remove_by_right`,
/// then insert the pair). The `Overwritten` result is not used by Sundance.
#[verifier::external_body]
#[inline(always)]
pub fn id_map_insert(m: &mut IdMap, l: u64, r: u32)
    ensures
        bimap_inserted(id_map_view(*old(m)), id_map_view(*final(m)), l, r),
{
    m.insert(l, r);
}

/// TRUSTED (T-L2): `BiHashMap::get_by_left`, copied out (the values are `Copy`).
#[verifier::external_body]
#[inline(always)]
pub fn id_map_get_by_left(m: &IdMap, l: u64) -> (r: Option<u32>)
    ensures
        match r {
            Some(v) => id_map_view(*m).contains_key(l) && id_map_view(*m)[l] == v,
            None => !id_map_view(*m).contains_key(l),
        },
{
    m.get_by_left(&l).copied()
}

/// TRUSTED (T-L2): `BiHashMap::get_by_right`, copied out.
#[verifier::external_body]
#[inline(always)]
pub fn id_map_get_by_right(m: &IdMap, r: u32) -> (res: Option<u64>)
    ensures
        match res {
            Some(l) => id_map_view(*m).contains_key(l) && id_map_view(*m)[l] == r,
            None => forall|l: u64| #[trigger]
                id_map_view(*m).contains_key(l) ==> id_map_view(*m)[l] != r,
        },
{
    m.get_by_right(&r).copied()
}

pub broadcast group group_collections_axioms {
    axiom_fx_builds_valid_hashers,
    axiom_id_map_injective,
}

} // verus!
