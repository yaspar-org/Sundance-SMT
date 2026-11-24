// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use std::collections::HashSet;

use crate::egraphs::traits::EgraphTrait;
use crate::solver_state::SolverState;
use crate::solver_types::ConstructorType;
use crate::utils::DeterministicHashMap;
use crate::verified::clause_buf::ClauseBuf;
use crate::verified::dt_lazy::deferred_split;
use crate::verified::dt_occurs::occurs_clause;
use crate::verified::glue::Glue;

/// An edge in the constructor graph, from a constructor term to one of its
/// recursive children.
#[derive(Clone, Copy)]
struct Edge {
    /// UID of the constructor (parent) term: its `term_constructors` key, whose
    /// `tester_term` makes the parent this constructor. The conflict clause is
    /// guarded by the negation of that tester's literal, if it has one.
    parent_uid: u64,
    /// Egraph ID of the constructor (parent) term.
    parent_eid: u32,
    /// Egraph ID of the recursive child (selector application or argument).
    child_eid: u32,
}

/// Performs the occurs check for inductive datatypes.
///
/// Detects cycles in the constructor-child graph over e-classes. A cycle means
/// a term is a subterm of itself, which violates well-foundedness.
/// Returns a conflict clause if a cycle is found, None otherwise. The clause is built by
/// verified code (`dt_occurs::occurs_clause`) and proved valid; `glue` is the propagator's
/// glue, which tracks `solver_state`'s cache (S3).
pub fn datatype_occurs_check(solver_state: &mut SolverState, glue: &Glue) -> Option<ClauseBuf> {
    // Build directed graph: canonical parent eid -> [(canonical child eid, edge)]
    let mut graph: DeterministicHashMap<u32, Vec<(u32, Edge)>> = Default::default();

    for (&uid, ctor_type) in solver_state.term_constructors.iter() {
        let children = match ctor_type {
            ConstructorType::Constructor {
                children,
                hash,
                level,
                ..
            } if !children.is_empty() && solver_state.is_valid_hash(*hash, *level) => children,
            _ => continue,
        };

        let Some(term_eid) = solver_state.egraph_id(uid) else {
            continue;
        };
        let parent_canonical = solver_state.egraph.find(term_eid);

        for &child_uid in children {
            let Some(child_eid) = solver_state.egraph_id(child_uid) else {
                continue;
            };
            let child_canonical = solver_state.egraph.find(child_eid);
            graph.entry(parent_canonical).or_default().push((
                child_canonical,
                Edge {
                    parent_uid: uid,
                    parent_eid: term_eid,
                    child_eid,
                },
            ));
        }
    }

    // DFS with path tracking — when we find a back-edge, the path IS the cycle.
    let mut visited: HashSet<u32> = Default::default();

    for &start in graph.keys() {
        if visited.contains(&start) {
            continue;
        }

        let mut on_path: HashSet<u32> = HashSet::from([start]);
        // path[i] = (canonical_node, edge that brought us here)
        // The first entry has a dummy edge since nothing "brought us" to start.
        let dummy_edge = Edge {
            parent_uid: 0,
            parent_eid: 0,
            child_eid: 0,
        };
        let mut path: Vec<(u32, Edge)> = vec![(start, dummy_edge)];
        let mut stack: Vec<(u32, usize)> = vec![(start, 0)];

        while let Some((node, idx)) = stack.last_mut() {
            let node = *node;
            let neighbors = graph.get(&node);
            let neighbor_count = neighbors.map_or(0, |n| n.len());

            if *idx >= neighbor_count {
                on_path.remove(&node);
                visited.insert(node);
                path.pop();
                stack.pop();
                continue;
            }

            let &(child_canonical, edge) = &neighbors.unwrap()[*idx];
            *idx += 1;

            if on_path.contains(&child_canonical) {
                // Found a cycle. Extract the cycle edges from the path.
                let cycle_start = path
                    .iter()
                    .position(|(n, _)| *n == child_canonical)
                    .unwrap();
                // Edges forming the cycle: from path[cycle_start+1..] (edges into each node)
                // plus the closing back-edge we just found.
                let mut cycle_edges: Vec<Edge> =
                    path[cycle_start + 1..].iter().map(|(_, e)| *e).collect();
                cycle_edges.push(edge);
                let conflict_clause = build_conflict_clause(solver_state, glue, &cycle_edges);
                if crate::log::is_important(25) {
                    let clause_terms: Vec<String> = conflict_clause
                        .get(0)
                        .iter()
                        .map(|&lit| format!("{}", solver_state.get_term_from_lit(lit)))
                        .collect();
                    crate::debug_println!(
                        25,
                        10,
                        "OCCURS CHECK AXIOM (conflict clause): (or {})",
                        clause_terms.join(" ")
                    );
                }
                return Some(conflict_clause);
            }

            if !visited.contains(&child_canonical) {
                on_path.insert(child_canonical);
                path.push((child_canonical, edge));
                stack.push((child_canonical, 0));
            }
        }
    }

    None
}

/// Build a conflict clause from the edges forming a cycle.
///
/// The cycle only contradicts under the assignment that produced it: every
/// parent's tester holds and the linking equalities (edge_i.child_eid ==
/// edge_{i+1}.parent_eid) hold. The clause negates that conjunction. Omitting
/// the testers would wrongly forbid the equalities even for other constructors.
///
/// Built by verified code (`dt_occurs::occurs_clause`), which checks every edge (the child is a
/// field of the parent) and proves the clause valid. Call-site obligations: the links come from
/// the e-graph's proof forest (S6), and the parents' terms are stored terms, closed terms of the
/// fragment (S13).
fn build_conflict_clause(
    solver_state: &mut SolverState,
    glue: &Glue,
    cycle_edges: &[Edge],
) -> ClauseBuf {
    let n = cycle_edges.len();
    let mut parents = Vec::with_capacity(n);
    let mut children = Vec::with_capacity(n);
    let mut testers = Vec::with_capacity(n);
    let mut links = Vec::with_capacity(n);
    for i in 0..n {
        let edge = &cycle_edges[i];
        let Some(ConstructorType::Constructor { tester_term, .. }) =
            solver_state.term_constructors.get(&edge.parent_uid)
        else {
            panic!("occurs check: a cycle edge's parent has no constructor entry")
        };
        parents.push(edge.parent_eid);
        children.push(edge.child_eid);
        testers.push(tester_term.clone());
        // The two are in one class (the graph is built over class roots), so the
        // explanation exists. Dropping it would leave the clause without the
        // equalities the cycle depends on.
        let next_parent = cycle_edges[(i + 1) % n].parent_eid;
        links.push(
            solver_state
                .egraph
                .explain_link(edge.child_eid, next_parent),
        );
    }
    occurs_clause(glue, solver_state, &parents, &children, &testers, &links)
        .expect("occurs check: a cycle edge whose child is not a field of its parent")
}

/// Generate tester clauses for datatype terms that are still Uninitialized.
/// Called from cb_check_found_model to lazily add case splits (matching Z3's final_check).
///
/// The splits are built by verified code (`dt_lazy::deferred_split`) and proved valid. Each uid
/// is a key of `term_constructors`, whose stored term is a closed term of the fragment (S13).
/// `glue` is the propagator's glue, which tracks `solver_state`'s cache (S3).
pub fn generate_deferred_tester_clauses(solver_state: &mut SolverState, glue: &Glue) -> ClauseBuf {
    let uninitialized_uids: Vec<u64> = solver_state
        .term_constructors
        .iter()
        .filter_map(|(&uid, ctor_type)| match ctor_type {
            ConstructorType::Uninitialized => Some(uid),
            ConstructorType::Constructor { hash, level, .. }
                if !solver_state.is_valid_hash(*hash, *level) =>
            {
                Some(uid)
            }
            _ => None,
        })
        .collect();

    let mut all_clauses = ClauseBuf::new(&solver_state.cnf_cache);
    for uid in uninitialized_uids {
        deferred_split(glue, solver_state, uid, &mut all_clauses);
    }
    all_clauses
}
