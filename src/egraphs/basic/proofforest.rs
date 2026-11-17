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
    /// Get a reference to the disequalities vector for any ProofForestEdge variant
    pub(crate) fn disequalities(&self) -> &DeterministicHashMap<u32, DisequalTerm> {
        match self {
            ProofForestEdge::Root { disequalities, .. } => disequalities,
            ProofForestEdge::Equality { disequalities, .. } => disequalities,
            ProofForestEdge::Congruence { disequalities, .. } => disequalities,
        }
    }
}

/// The keys of the disequalities in `disequalities` that are no longer in force
/// (`valid_hash`), in key order.
pub(crate) fn stale_disequalities(
    disequalities: &DeterministicHashMap<u32, DisequalTerm>,
    predecessor_level: &[u32],
) -> Vec<u32> {
    let mut stale = Vec::new();
    for (k, v) in disequalities.iter() {
        if valid_hash(v.hash, v.level, predecessor_level) {
            debug_println!(11, 0, "Keeping disequality {}: {}", k, v);
        } else {
            debug_println!(11, 0, "Removing disequality {}: {}", k, v);
            stale.push(*k);
        }
    }
    stale
}

#[cfg(test)]
mod tests {
    use crate::verified::proof_forest::ProofForest;

    /// A forest with 8 slots.
    fn forest() -> ProofForest {
        let mut f = ProofForest::new();
        f.grow();
        f.grow();
        f.grow();
        f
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
        let mut f = forest();
        f.add_disequality((3, 7), (3, 7), -10, 2, 5, &stamps);
        f.add_disequality((3, 7), (3, 7), -11, 3, 5, &stamps);
        assert_eq!(f.edge(3).disequalities()[&7].diseq_lit, -10);
        assert_eq!(f.edge(7).disequalities()[&3].diseq_lit, -10);
    }

    /// An entry whose level was backtracked over (hash older than the stamp) is
    /// replaced.
    #[test]
    fn add_disequality_replaces_outdated_entry() {
        let stamps = [0, 0, 6, 6];
        let mut f = forest();
        f.add_disequality((3, 7), (3, 7), -10, 2, 5, &stamps);
        f.add_disequality((3, 7), (3, 7), -11, 2, 6, &stamps);
        assert_eq!(f.edge(3).disequalities()[&7].diseq_lit, -11);
    }

    /// Copying keeps an entry's literal and pair, with the new level and hash.
    #[test]
    fn copy_diseq_keeps_claim() {
        let stamps = [0, 0, 6, 6];
        let mut f = forest();
        f.add_disequality((3, 7), (2, 6), -10, 2, 5, &stamps);
        f.copy_diseq(1, 3, 7, 3, 9);
        let d = &f.edge(1).disequalities()[&7];
        assert_eq!(
            (d.diseq_lit, d.original_disequality, d.level, d.hash),
            (-10, (2, 6), 3, 9)
        );
        // No entry under that key: nothing is copied.
        f.copy_diseq(1, 3, 5, 3, 9);
        assert!(!f.edge(1).disequalities().contains_key(&5));
    }
}
