// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Relevancy of e-graph terms for e-matching (`--relevancy`), after Z3's `smt_relevancy.cpp`
//! at relevancy level 1: relevancy filters matching, every assigned atom still reaches the
//! e-graph.
//!
//! - The input assertions are relevant; the body of an instance or skolemization becomes relevant
//!   when it is true.
//! - A relevant application makes its arguments relevant. A relevant true `or` (false `and`)
//!   makes one true (false) child relevant, a false `or` (true `and`) all children; `=>` the same
//!   as the `or` it stands for; `ite` its condition and the branch the condition selects; `not` its
//!   child.
//! - Marking a term marks its whole class, and merging a relevant class with another marks the
//!   other one (Z3's `mark_as_relevant` and `add_eq`). The classes of true and false are exempt:
//!   every assigned atom is merged with them.
//! - Marks are trailed by decision level and undone on backtrack.
//!
//! E-matching only uses relevant applications, except in one round over all terms before a model
//! is accepted. The relevant terms, in marking order, are also case-split candidates.

use super::{Egraph, Op, TermSlot};
use crate::utils::FastDeterministicHashSet;

/// The relevancy marks of e-graph terms.
#[derive(Default)]
pub(crate) struct TermRelevancy {
    /// Whether relevancy is on.
    enabled: bool,
    /// Per term: whether it is relevant.
    marked: Vec<bool>,
    /// (level, term) of each mark above level 0.
    trail: Vec<(usize, u32)>,
    /// Marked or re-examined terms whose rule has to be applied.
    queue: Vec<u32>,
    /// Per term: the Boolean connectives that have it as a child (connectives have no
    /// signature, so they are not in the parent lists).
    connective_parents: Vec<Vec<u32>>,
    /// Terms that become relevant once they are true (instance and skolemization bodies).
    bodies: FastDeterministicHashSet<u32>,
    /// Terms that joined the class of true or false since the last propagation.
    valued: Vec<u32>,
    /// (level, term) of every mark, in order: the case-split candidates.
    order: Vec<(usize, u32)>,
    /// The next case-split candidate in `order`.
    cursor: usize,
    /// The cursor when each decision level was entered (index = level - 1).
    cursor_at_level: Vec<usize>,
    /// Whether e-matching uses all terms instead of only the relevant ones.
    match_all_terms: bool,
}

impl Egraph {
    /// Turn relevancy on with the input assertions `roots` as relevant terms; `t` and `f` are
    /// the ids of `true` and `false`.
    pub(crate) fn enable_relevancy(&mut self, roots: &[u32], t: u32, f: u32) {
        self.bool_constants = Some((t, f));
        self.relevancy.enabled = true;
        for id in 0..self.terms.len() as u32 {
            if let TermSlot::Term(entry) = &self.terms[id as usize] {
                let (op, children) = (entry.op.clone(), entry.children.clone());
                self.record_connective_parent(id, &op, children.as_slice());
            }
        }
        for &root in roots {
            self.mark_relevant(root);
        }
        self.propagate_relevancy();
    }

    /// Record `id` as a parent of its children if it is a Boolean connective.
    pub(super) fn record_connective_parent(&mut self, id: u32, op: &Op, children: &[u32]) {
        if !self.relevancy.enabled
            || !matches!(op, Op::And | Op::Or | Op::Not | Op::Implies | Op::Distinct)
        {
            return;
        }
        let parents = &mut self.relevancy.connective_parents;
        for (k, &child) in children.iter().enumerate() {
            if !children[..k].contains(&child) {
                if parents.len() <= child as usize {
                    parents.resize_with(child as usize + 1, Vec::new);
                }
                parents[child as usize].push(id);
            }
        }
    }

    /// The value of the Boolean term `id`: whether its class is the class of true or false.
    fn bool_value(&self, id: u32) -> Option<bool> {
        let (t, f) = self.bool_constants?;
        let root = self.uf_root[id as usize];
        if root == self.uf_root[t as usize] {
            Some(true)
        } else if root == self.uf_root[f as usize] {
            Some(false)
        } else {
            None
        }
    }

    fn is_relevant(&self, id: u32) -> bool {
        self.relevancy
            .marked
            .get(id as usize)
            .copied()
            .unwrap_or(false)
    }

    /// Mark the term `id` alone.
    fn mark_term(&mut self, id: u32) {
        let i = id as usize;
        let relevancy = &mut self.relevancy;
        if relevancy.marked.len() <= i {
            relevancy
                .marked
                .resize(self.uf_root.len().max(i + 1), false);
        }
        if relevancy.marked[i] {
            return;
        }
        relevancy.marked[i] = true;
        let level = self.decision_level;
        if level > 0 {
            relevancy.trail.push((level, id));
        }
        relevancy.order.push((level, id));
        relevancy.queue.push(id);
    }

    /// Mark the term `id` and, outside the classes of true and false, its whole class.
    fn mark_relevant(&mut self, id: u32) {
        if !self.relevancy.enabled || id as usize >= self.uf_root.len() || self.is_relevant(id) {
            return;
        }
        if self.bool_value(id).is_some() {
            self.mark_term(id);
            return;
        }
        let root = self.uf_root[id as usize];
        let mut member = root;
        loop {
            self.mark_term(member);
            member = self.uf_next[member as usize];
            if member == root {
                break;
            }
        }
    }

    /// After `uf_merge(x_root, y_root)`: a relevant class makes the other one relevant.
    pub(super) fn relevancy_on_merge(&mut self, x_root: u32, y_members: &[u32]) {
        if !self.relevancy.enabled {
            return;
        }
        let (t, f) = self
            .bool_constants
            .expect("enable_relevancy sets the ids of true and false");
        if x_root == self.uf_root[t as usize] || x_root == self.uf_root[f as usize] {
            self.relevancy.valued.extend_from_slice(y_members);
            return;
        }
        let y_relevant = y_members.iter().any(|&m| self.is_relevant(m));
        let x_relevant = self.is_relevant(x_root);
        if x_relevant && !y_relevant {
            for &member in y_members {
                self.mark_term(member);
            }
        } else if y_relevant && !x_relevant {
            self.mark_relevant(x_root);
        }
    }

    /// Undo the marks above `level`.
    pub(super) fn relevancy_backtrack(&mut self, level: usize) {
        let relevancy = &mut self.relevancy;
        if !relevancy.enabled {
            return;
        }
        while let Some(&(l, id)) = relevancy.trail.last()
            && l > level
        {
            relevancy.trail.pop();
            relevancy.marked[id as usize] = false;
        }
        relevancy.queue.clear();
        relevancy.valued.clear();
        while relevancy.order.last().is_some_and(|&(l, _)| l > level) {
            relevancy.order.pop();
        }
        // the literals assigned above `level` are unassigned again: scan again from where the
        // scan stood when level + 1 was entered
        if let Some(&cursor) = relevancy.cursor_at_level.get(level) {
            relevancy.cursor = relevancy.cursor.min(cursor);
            relevancy.cursor_at_level.truncate(level);
        }
        relevancy.cursor = relevancy.cursor.min(relevancy.order.len());
    }

    /// Record the case-split cursor for the decision level just entered.
    pub(super) fn relevancy_on_new_decision_level(&mut self) {
        let relevancy = &mut self.relevancy;
        if relevancy.enabled {
            relevancy.cursor_at_level.push(relevancy.cursor);
        }
    }

    /// Apply the relevancy rules until nothing changes.
    pub(crate) fn propagate_relevancy(&mut self) {
        if !self.relevancy.enabled {
            return;
        }
        // Terms that got a value: their own rule, the rules of their relevant connective and
        // `ite` parents (the other parents' rules do not depend on values), and bodies that
        // became true.
        for id in std::mem::take(&mut self.relevancy.valued) {
            if self.is_relevant(id) {
                self.relevancy.queue.push(id);
            }
            if let Some(parents) = self.relevancy.connective_parents.get(id as usize) {
                for &parent in parents {
                    if self.is_relevant(parent) {
                        self.relevancy.queue.push(parent);
                    }
                }
            }
            for &parent in &self.parents[id as usize] {
                if self.is_relevant(parent)
                    && matches!(&self.terms[parent as usize], TermSlot::Term(e) if e.op == Op::Ite)
                {
                    self.relevancy.queue.push(parent);
                }
            }
            if self.relevancy.bodies.contains(&id) && self.bool_value(id) == Some(true) {
                self.mark_relevant(id);
            }
        }
        while let Some(id) = self.relevancy.queue.pop() {
            if !self.is_relevant(id) {
                continue;
            }
            let TermSlot::Term(entry) = &self.terms[id as usize] else {
                continue;
            };
            let op = entry.op.clone();
            let children = entry.children.as_slice().to_vec();
            let value = self.bool_value(id);
            let marks: Vec<u32> = match op {
                Op::Or | Op::And => {
                    let is_or = op == Op::Or;
                    match value {
                        // a false `or` (true `and`): every child
                        Some(v) if v != is_or => children,
                        // a true `or` (false `and`): one child with that value
                        Some(v) => {
                            if children
                                .iter()
                                .any(|&c| self.is_relevant(c) && self.bool_value(c) == Some(v))
                            {
                                continue;
                            }
                            children
                                .iter()
                                .copied()
                                .find(|&c| self.bool_value(c) == Some(v))
                                .into_iter()
                                .collect()
                        }
                        None => continue,
                    }
                }
                // children: premises, then the conclusion
                Op::Implies => match value {
                    Some(false) => children,
                    Some(true) => {
                        let (premises, conclusion) =
                            children.split_at(children.len().saturating_sub(1));
                        match premises
                            .iter()
                            .find(|&&p| self.bool_value(p) == Some(false))
                        {
                            Some(&premise) => vec![premise],
                            None => conclusion
                                .iter()
                                .copied()
                                .filter(|&c| self.bool_value(c) == Some(true))
                                .collect(),
                        }
                    }
                    None => continue,
                },
                Op::Ite => {
                    let Some(&condition) = children.first() else {
                        continue;
                    };
                    let branch = match self.bool_value(condition) {
                        Some(true) => children.get(1),
                        Some(false) => children.get(2),
                        None => None,
                    };
                    std::iter::once(condition).chain(branch.copied()).collect()
                }
                _ => children,
            };
            for child in marks {
                self.mark_relevant(child);
            }
        }
    }

    /// The term `id` becomes relevant once it is true (an instance or skolemization body).
    pub(crate) fn add_relevant_when_true(&mut self, id: u32) {
        if !self.relevancy.enabled || id as usize >= self.uf_root.len() {
            return;
        }
        self.relevancy.bodies.insert(id);
        if self.bool_value(id) == Some(true) {
            self.mark_relevant(id);
        }
    }

    /// Whether relevancy is on.
    pub(crate) fn relevancy_enabled(&self) -> bool {
        self.relevancy.enabled
    }

    /// Let e-matching use all terms (`true`) or only the relevant ones (`false`).
    pub(crate) fn match_all_terms(&mut self, all: bool) {
        self.relevancy.match_all_terms = all;
    }

    /// Whether e-matching may use the application `term`: with relevancy on, only relevant
    /// applications are matched.
    pub(super) fn is_match_candidate(&self, term: u32) -> bool {
        let relevancy = &self.relevancy;
        !relevancy.enabled
            || relevancy.match_all_terms
            || relevancy
                .marked
                .get(term as usize)
                .copied()
                .unwrap_or(false)
    }

    /// The case-split candidate at the cursor.
    pub(crate) fn relevant_term_at_cursor(&self) -> Option<u32> {
        let relevancy = &self.relevancy;
        relevancy.order.get(relevancy.cursor).map(|&(_, id)| id)
    }

    /// Move the case-split cursor to the next candidate.
    pub(crate) fn advance_relevant_cursor(&mut self) {
        self.relevancy.cursor += 1;
    }
}
