// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! datastructures for proof forest inside of the egraph
use super::datastructures::DisequalTerm;
use super::egraph::valid_hash;
use crate::debug_println;
use crate::utils::{DeterministicHashMap, DeterministicHashSet};
use std::fmt;

/// Represents an edge in the egraph's proof forest
/// Each edge is either a root (i.e. it has not parent)
/// or is created by an equality or
#[derive(Debug, Clone)]
pub(crate) enum ProofForestEdge {
    /// Represents being the root
    Root {
        size: u32, // TODO: I don't know of a good way to recover the size when backtracking, so I need to figure out an efficient way to do this or maybe just remove size
        child: u32, // TODO: I am not 100% sure if child actually does anything, I think it is useful for reversing edges in the proof forest, but not 100% sure
        disequalities: DeterministicHashMap<u32, DisequalTerm>, // TODO: this might lead to a lot of allocations
        children: DeterministicHashSet<u32>,
    },
    /// Represents a node with an equality relationship
    Equality {
        term: Option<(u32, u32)>,
        size: u32,
        parent: u32,
        child: u32,
        disequalities: DeterministicHashMap<u32, DisequalTerm>,
        level: usize,
        hash: u32,
        children: DeterministicHashSet<u32>,
    },
    /// Represents a node with congruence relationships
    Congruence {
        pairs: Vec<(u32, u32)>,
        size: u32,
        parent: u32,
        child: u32,
        disequalities: DeterministicHashMap<u32, DisequalTerm>,
        level: usize,
        hash: u32,
        children: DeterministicHashSet<u32>,
    },
}

impl fmt::Display for ProofForestEdge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProofForestEdge::Root {
                size,
                child,
                disequalities,
                children,
            } => {
                write!(
                    f,
                    "Root(size: {}, child: {:?}, disequalities: {:?}, children: {:?})",
                    size, child, disequalities, children
                )
            }
            ProofForestEdge::Equality {
                term: Some((t1, t2)),
                size,
                parent,
                child,
                disequalities,
                level,
                hash,
                children,
            } => {
                write!(
                    f,
                    "Equality({} = {}, size : {}, parent: {}, child : {:?}, disequalities: {:?}, level : {}, hash: {}, children : {:?})",
                    t1, t2, size, parent, child, disequalities, level, hash, children
                )
            }
            ProofForestEdge::Equality {
                term: None,
                size,
                parent,
                child,
                disequalities,
                level,
                hash,
                children,
            } => {
                write!(
                    f,
                    "Equality(None, size : {}, parent: {}, child: {:?}, disequalities: {:?}, level: {}, hash: {}, children: {:?})",
                    size, parent, child, disequalities, level, hash, children
                )
            }
            ProofForestEdge::Congruence {
                pairs,
                size,
                parent,
                child,
                disequalities,
                level,
                hash,
                children,
            } => {
                write!(
                    f,
                    "Congruence(pairs: {:?}, size : {}, parent: {}, child: {:?}, disequalities: {:?}, level: {}, hash: {}, children: {:?})",
                    pairs, size, parent, child, disequalities, level, hash, children
                )
            }
        }
    }
}

impl ProofForestEdge {
    /// Get the parent of a ProofForestEdge
    pub(super) fn get_parent(&self) -> u32 {
        match self {
            ProofForestEdge::Root { .. } => panic!("Root does not have a parent"),
            ProofForestEdge::Equality { parent, .. }
            | ProofForestEdge::Congruence { parent, .. } => *parent,
        }
    }

    /// Get a reference to the disequalities vector for any ProofForestEdge variant
    pub(crate) fn disequalities(&self) -> &DeterministicHashMap<u32, DisequalTerm> {
        match self {
            ProofForestEdge::Root { disequalities, .. } => disequalities,
            ProofForestEdge::Equality { disequalities, .. } => disequalities,
            ProofForestEdge::Congruence { disequalities, .. } => disequalities,
        }
    }

    /// Add a single disequality to a ProofForestEdge
    #[cfg(test)]
    fn add_disequality(&mut self, key: u32, t: DisequalTerm, hash_level_map: &[u32]) {
        let disequalities = match self {
            ProofForestEdge::Root { disequalities, .. } => disequalities,
            ProofForestEdge::Equality { disequalities, .. } => disequalities,
            ProofForestEdge::Congruence { disequalities, .. } => disequalities,
        };
        add_disequality_to(disequalities, key, t, hash_level_map);
    }
}

/// Add a single disequality to the disequalities of a proof-forest node.
pub(super) fn add_disequality_to(
    disequalities: &mut DeterministicHashMap<u32, DisequalTerm>,
    key: u32,
    t: DisequalTerm,
    hash_level_map: &[u32],
) {
    // will only insert a disequality if is not already in the map
    // or if the hash is outdated (i.e. we have already backtracked on this disequality).
    // Use the same validity test as everywhere else (`valid_hash`): an entry recorded
    // after a backtrack to a level above its own carries a hash *greater* than
    // `hash_level_map[level]` and is still in force. Treating it as outdated would
    // replace it with this (higher-level) disequality, and backtracking past that
    // level would then leave the class with no record of the still-asserted one.
    if let Some(disequality) = disequalities.get(&key) {
        if !valid_hash(disequality.hash, disequality.level, hash_level_map) {
            debug_println!(
                5,
                0,
                "We are inserting a disequality {:?} with key {}",
                t,
                key
            );
            // should only insert if the key hash is outdated (i.e. we have backtracked on this)
            disequalities.insert(key, t);
        }
    } else {
        debug_println!(
            5,
            0,
            "We are inserting a disequality {:?} with key {}",
            t,
            key
        );
        // should only insert if there is not a value for key
        disequalities.insert(key, t);
    }
}

/// The disequalities of `e` that are still in force (`valid_hash`).
pub(crate) fn valid_disequalities(
    e: &ProofForestEdge,
    predecessor_level: &[u32],
) -> DeterministicHashMap<u32, DisequalTerm> {
    let mut new_disequalities = DeterministicHashMap::new();
    for (k, v) in e.disequalities().iter() {
        if valid_hash(v.hash, v.level, predecessor_level) {
            debug_println!(11, 0, "Keeping disequality {}: {}", k, v);
            new_disequalities.insert(*k, v.clone());
        } else {
            debug_println!(11, 0, "Removing disequality {}: {} from {}", k, v, e);
        }
    }
    new_disequalities
}

#[cfg(test)]
mod tests {
    use super::*;

    fn diseq(diseq_lit: i32, level: usize, hash: u32) -> DisequalTerm {
        DisequalTerm {
            term: 7,
            level,
            diseq_lit,
            hash,
            original_disequality: (3, 7),
        }
    }

    fn root() -> ProofForestEdge {
        ProofForestEdge::Root {
            size: 1,
            child: 0,
            disequalities: DeterministicHashMap::new(),
            children: DeterministicHashSet::new(),
        }
    }

    /// A disequality recorded at level 2 after the solver had already backtracked
    /// (so its hash, 5, is newer than level 2's invalidation stamp, 4) is still in
    /// force. Adding a second disequality between the same classes at level 3 must
    /// keep it: otherwise backtracking to level 2 drops the only record of a
    /// disequality that is still asserted.
    #[test]
    fn add_disequality_keeps_valid_lower_level_entry() {
        // predecessor_level stamps per level: level 2 was last invalidated at hash 4.
        let stamps = [0, 0, 4, 4];
        let mut edge = root();
        edge.add_disequality(7, diseq(-10, 2, 5), &stamps);
        edge.add_disequality(7, diseq(-11, 3, 5), &stamps);
        assert_eq!(edge.disequalities()[&7].diseq_lit, -10);
    }

    /// An entry whose level was backtracked over (hash older than the stamp) is
    /// replaced.
    #[test]
    fn add_disequality_replaces_outdated_entry() {
        let stamps = [0, 0, 6, 6];
        let mut edge = root();
        edge.add_disequality(7, diseq(-10, 2, 5), &stamps);
        edge.add_disequality(7, diseq(-11, 2, 6), &stamps);
        assert_eq!(edge.disequalities()[&7].diseq_lit, -11);
    }
}
