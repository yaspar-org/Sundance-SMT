// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Canonical assertion order (`--canonical-order`).
//!
//! The search depends on the order of the assertions: term ids, e-class ids, Tseitin variables,
//! the order of trigger matches and the relevancy decision queues all follow it. Permuting the
//! assertions of a query (as Mariposa's `shuffle` does) therefore changes the search, and on hard
//! queries turns `unsat` into a timeout or back.
//!
//! This pass reorders the assertions before the script is parsed: the last assertion (the
//! conjecture) first, then the others sorted by a key that depends only on the structure of the
//! query. Two queries that differ by the order of their assertions other than the last are then
//! solved identically. The key is independent of symbol names (Mariposa's
//! `rename`, which does not change the search, must stay that way): declared symbols are replaced
//! by colours computed by Weisfeiler-Lehman refinement over the occurrences of the symbols in all
//! commands, bound variables by their binding position, and attributes other than `:pattern` are
//! ignored. Assertions with equal keys keep their relative order.
//!
//! Scripts with `push`, `pop`, `:named` or more than one `check-sat` are left unchanged.

use rustc_hash::FxHasher;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};

/// Rounds of colour refinement.
const ROUNDS: usize = 4;

#[derive(Debug)]
enum Node {
    Atom(usize),
    List(Vec<Node>),
}

struct Script<'a> {
    text: &'a str,
    /// (start, end) of each atom's text.
    atoms: Vec<(usize, usize)>,
    /// The top-level commands and the byte range of each.
    commands: Vec<(Node, usize, usize)>,
}

fn h<T: Hash>(x: T) -> u64 {
    // FxHash: fixed across runs and toolchains, so the order is too
    let mut s = FxHasher::default();
    x.hash(&mut s);
    s.finish()
}

impl<'a> Script<'a> {
    fn atom(&self, i: usize) -> &'a str {
        let (s, e) = self.atoms[i];
        &self.text[s..e]
    }

    fn parse(text: &'a str) -> Option<Self> {
        let bytes = text.as_bytes();
        let mut atoms = Vec::new();
        let mut commands = Vec::new();
        let mut stack: Vec<(Vec<Node>, usize)> = Vec::new();
        let mut i = 0;
        while i < bytes.len() {
            let c = bytes[i];
            match c {
                b';' => {
                    while i < bytes.len() && bytes[i] != b'\n' {
                        i += 1;
                    }
                }
                b'(' => {
                    stack.push((Vec::new(), i));
                    i += 1;
                }
                b')' => {
                    let (items, start) = stack.pop()?;
                    let node = Node::List(items);
                    i += 1;
                    match stack.last_mut() {
                        Some((parent, _)) => parent.push(node),
                        None => commands.push((node, start, i)),
                    }
                }
                c if c.is_ascii_whitespace() => i += 1,
                _ => {
                    let start = i;
                    if c == b'"' {
                        i += 1;
                        loop {
                            if i >= bytes.len() {
                                return None;
                            }
                            if bytes[i] == b'"' {
                                if i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                                    i += 2;
                                    continue;
                                }
                                i += 1;
                                break;
                            }
                            i += 1;
                        }
                    } else if c == b'|' {
                        i += 1;
                        while i < bytes.len() && bytes[i] != b'|' {
                            i += 1;
                        }
                        if i >= bytes.len() {
                            return None;
                        }
                        i += 1;
                    } else {
                        while i < bytes.len() {
                            let d = bytes[i];
                            if d.is_ascii_whitespace() || d == b'(' || d == b')' || d == b';' {
                                break;
                            }
                            i += 1;
                        }
                    }
                    atoms.push((start, i));
                    let node = Node::Atom(atoms.len() - 1);
                    match stack.last_mut() {
                        Some((parent, _)) => parent.push(node),
                        // a top-level atom is not a command
                        None => return None,
                    }
                }
            }
        }
        if !stack.is_empty() {
            return None;
        }
        Some(Script {
            text,
            atoms,
            commands,
        })
    }

    fn head(&self, node: &Node) -> Option<&'a str> {
        match node {
            Node::List(xs) => match xs.first() {
                Some(Node::Atom(a)) => Some(self.atom(*a)),
                _ => None,
            },
            Node::Atom(_) => None,
        }
    }

    fn atom_of(&self, node: &Node) -> Option<&'a str> {
        match node {
            Node::Atom(a) => Some(self.atom(*a)),
            _ => None,
        }
    }

    /// The symbols the script declares: functions, constants, sorts, datatypes, constructors,
    /// selectors and testers.
    fn declared(&self) -> HashSet<&'a str> {
        let mut out = HashSet::new();
        for (cmd, _, _) in &self.commands {
            let Node::List(xs) = cmd else { continue };
            match self.head(cmd) {
                Some(
                    "declare-fun" | "declare-const" | "define-fun" | "declare-sort"
                    | "define-fun-rec" | "define-sort",
                ) => {
                    if let Some(name) = xs.get(1).and_then(|n| self.atom_of(n)) {
                        out.insert(name);
                    }
                }
                Some("declare-datatypes") => {
                    if let Some(Node::List(sorts)) = xs.get(1) {
                        for s in sorts {
                            if let Node::List(p) = s
                                && let Some(name) = p.first().and_then(|n| self.atom_of(n))
                            {
                                out.insert(name);
                            }
                        }
                    }
                    if let Some(Node::List(decls)) = xs.get(2) {
                        for decl in decls {
                            let Node::List(ctors) = decl else { continue };
                            for ctor in ctors {
                                match ctor {
                                    Node::Atom(a) => {
                                        out.insert(self.atom(*a));
                                    }
                                    Node::List(parts) => {
                                        for (k, p) in parts.iter().enumerate() {
                                            if k == 0 {
                                                if let Some(name) = self.atom_of(p) {
                                                    out.insert(name);
                                                }
                                            } else if let Node::List(sel) = p
                                                && let Some(name) =
                                                    sel.first().and_then(|n| self.atom_of(n))
                                            {
                                                out.insert(name);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        // Z3-style testers `is-C` of declared constructors
        let testers: Vec<_> = self
            .atoms
            .iter()
            .map(|&(s, e)| &self.text[s..e])
            .filter(|a| a.strip_prefix("is-").is_some_and(|c| out.contains(c)))
            .collect();
        out.extend(testers);
        out
    }
}

/// Hashing of commands under a colouring of the declared symbols.
struct Hashing<'s, 'a> {
    script: &'s Script<'a>,
    /// Colour index of each declared symbol.
    symbol: &'s HashMap<&'a str, usize>,
    colours: &'s [u64],
    /// Bound variables in scope, innermost last.
    scope: Vec<&'a str>,
    /// Occurrences (symbol index, parent head hash, argument position), when recording.
    occurrences: Option<Vec<(usize, u64, usize)>>,
}

impl<'s, 'a> Hashing<'s, 'a> {
    fn atom_hash(&self, a: usize) -> u64 {
        let text = self.script.atom(a);
        if let Some(depth) = self.scope.iter().rposition(|v| *v == text) {
            return h((1u8, depth));
        }
        if let Some(&s) = self.symbol.get(text) {
            return h((2u8, self.colours[s]));
        }
        h((3u8, text))
    }

    fn record(&mut self, node: &Node, parent: u64, position: usize) {
        if let Some(occ) = self.occurrences.as_mut()
            && let Node::Atom(a) = node
        {
            let text = self.script.atom(*a);
            if !self.scope.contains(&text)
                && let Some(&s) = self.symbol.get(text)
            {
                occ.push((s, parent, position));
            }
        }
    }

    /// Bind the variables of a binder list `((x S) ...)` and return the hash of their sorts.
    fn bind(&mut self, vars: &Node) -> u64 {
        let mut acc = Vec::new();
        let mut names = Vec::new();
        if let Node::List(vs) = vars {
            for v in vs {
                match v {
                    Node::List(p) => {
                        if let Some(name) = p.first().and_then(|n| self.script.atom_of(n)) {
                            names.push(name);
                        }
                        acc.push(p.get(1).map(|s| self.term(s, 0, 0)).unwrap_or(0));
                    }
                    Node::Atom(a) => names.push(self.script.atom(*a)),
                }
            }
        }
        self.scope.extend(names);
        h(acc)
    }

    fn term(&mut self, node: &Node, parent: u64, position: usize) -> u64 {
        self.record(node, parent, position);
        let xs = match node {
            Node::Atom(a) => return self.atom_hash(*a),
            Node::List(xs) => xs,
        };
        let head = self.script.head(node);
        let in_scope = self.scope.len();
        let result = match head {
            Some(q @ ("forall" | "exists")) if xs.len() == 3 => {
                let sorts = self.bind(&xs[1]);
                let body = self.term(&xs[2], h(q), 2);
                h((q, sorts, body))
            }
            Some("let") if xs.len() == 3 => {
                // parallel let: the bound terms are in the outer scope
                let mut bound = Vec::new();
                let mut names = Vec::new();
                if let Node::List(bs) = &xs[1] {
                    for b in bs {
                        if let Node::List(p) = b
                            && p.len() == 2
                        {
                            if let Some(name) = self.script.atom_of(&p[0]) {
                                names.push(name);
                            }
                            bound.push(self.term(&p[1], h("let"), 1));
                        }
                    }
                }
                self.scope.extend(names);
                let body = self.term(&xs[2], h("let"), 2);
                h(("let", bound, body))
            }
            Some("!") if xs.len() >= 2 => {
                let body = self.term(&xs[1], h("!"), 1);
                let mut attrs = Vec::new();
                let mut k = 2;
                while k < xs.len() {
                    let key = self.script.atom_of(&xs[k]);
                    match key {
                        Some(kw @ (":pattern" | ":no-pattern")) if k + 1 < xs.len() => {
                            attrs.push((kw, self.term(&xs[k + 1], h(kw), 0)));
                            k += 2;
                        }
                        // other attributes (`:qid`, `:skolemid`, `:weight`, ...) carry names
                        // or solver hints that are not part of the formula
                        Some(kw) if kw.starts_with(':') => {
                            k += 1;
                            if k < xs.len()
                                && !self
                                    .script
                                    .atom_of(&xs[k])
                                    .is_some_and(|a| a.starts_with(':'))
                            {
                                k += 1;
                            }
                        }
                        _ => k += 1,
                    }
                }
                h(("!", body, attrs))
            }
            Some("define-fun") if xs.len() == 5 => {
                let name = self.term(&xs[1], h("define-fun"), 1);
                let params = self.bind(&xs[2]);
                let sort = self.term(&xs[3], h("define-fun"), 3);
                let body = self.term(&xs[4], h("define-fun"), 4);
                h(("define-fun", name, params, sort, body))
            }
            _ => {
                let head_hash = xs.first().map(|n| self.term(n, 0, 0)).unwrap_or(0);
                let mut acc = vec![head_hash];
                for (k, x) in xs.iter().enumerate().skip(1) {
                    acc.push(self.term(x, head_hash, k));
                }
                h(acc)
            }
        };
        self.scope.truncate(in_scope);
        result
    }
}

/// Put the assertions of `text` in a canonical order. Returns `None` when
/// the script is left unchanged.
pub fn canonical_assert_order(text: &str) -> Option<String> {
    let script = Script::parse(text)?;
    let heads: Vec<Option<&str>> = script
        .commands
        .iter()
        .map(|(c, _, _)| script.head(c))
        .collect();
    if heads.iter().any(|h| matches!(h, Some("push" | "pop")))
        || heads
            .iter()
            .filter(|h| matches!(h, Some("check-sat")))
            .count()
            > 1
        || script.atoms.iter().any(|&(s, e)| &text[s..e] == ":named")
    {
        return None;
    }

    let declared = script.declared();
    let mut names: Vec<&str> = declared.into_iter().collect();
    names.sort_unstable(); // only for a deterministic index; colours do not depend on it
    let symbol: HashMap<&str, usize> = names.iter().enumerate().map(|(i, n)| (*n, i)).collect();
    let mut colours = vec![0u64; names.len()];
    let mut command_hashes = vec![0u64; script.commands.len()];
    let mut classes = 1;
    for round in 0..=ROUNDS {
        let last = round == ROUNDS;
        let mut contexts: Vec<Vec<(u64, u64, usize)>> = vec![Vec::new(); names.len()];
        for (i, (cmd, _, _)) in script.commands.iter().enumerate() {
            let mut hashing = Hashing {
                script: &script,
                symbol: &symbol,
                colours: &colours,
                scope: Vec::new(),
                occurrences: (!last).then(Vec::new),
            };
            command_hashes[i] = hashing.term(cmd, 0, 0);
            if let Some(occ) = hashing.occurrences {
                for (s, parent, position) in occ {
                    contexts[s].push((command_hashes[i], parent, position));
                }
            }
        }
        if last {
            break;
        }
        let new: Vec<u64> = contexts
            .iter_mut()
            .zip(&colours)
            .map(|(ctx, &c)| {
                ctx.sort_unstable();
                h((c, &*ctx))
            })
            .collect();
        let count = new.iter().collect::<HashSet<_>>().len();
        if count == classes {
            // the partition is stable: the command hashes of this round are final
            break;
        }
        colours = new;
        classes = count;
    }

    // The assertions before the check-sat are moved after every other command before it: with
    // one check-sat and no `:named`, no command refers to an assertion. The last one is the
    // conjecture in the scripts of verifiers (Mariposa's `shuffle` keeps it last too); it goes
    // first, so that the relevancy decisions start from it. The others are stably sorted by hash.
    let end = heads
        .iter()
        .position(|h| matches!(h, Some("check-sat")))
        .unwrap_or(heads.len());
    let (mut asserts, mut order): (Vec<usize>, Vec<usize>) =
        (0..end).partition(|&i| heads[i] == Some("assert"));
    let goal = asserts.pop();
    asserts.sort_by_key(|&i| command_hashes[i]);
    order.extend(goal);
    order.extend(asserts);
    order.extend(end..heads.len());

    let mut out = String::with_capacity(text.len());
    for i in order {
        let (_, s, e) = script.commands[i];
        out.push_str(&text[s..e]);
        out.push('\n');
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const Q: &str = "(declare-sort S 0)\n(declare-fun f (S) S)\n(declare-fun g (S) Bool)\n\
        (declare-const a S)\n(assert (forall ((x S)) (! (g (f x)) :pattern ((f x)) :qid q1)))\n\
        (assert (g a))\n(assert (not (g (f a))))\n(check-sat)\n";

    #[test]
    fn permutation_invariant() {
        let a = canonical_assert_order(Q).unwrap();
        let lines: Vec<&str> = Q.lines().collect();
        let mut p = lines.clone();
        p.swap(4, 5);
        let b = canonical_assert_order(&(p.join("\n") + "\n")).unwrap();
        assert_eq!(a, b);
    }

    /// Rename the symbols of `s` token by token.
    fn rename(s: &str, map: &[(&str, &str)]) -> String {
        let mut out = String::new();
        let mut tok = String::new();
        for c in s.chars() {
            if c.is_whitespace() || c == '(' || c == ')' {
                let t = map
                    .iter()
                    .find(|(a, _)| *a == tok)
                    .map_or(tok.as_str(), |(_, b)| b);
                out.push_str(t);
                tok.clear();
                out.push(c);
            } else {
                tok.push(c);
            }
        }
        out + &tok
    }

    #[test]
    fn rename_invariant() {
        // swapping the names of f and g, and of the constants, must not change the order
        let map = [
            ("f", "g"),
            ("g", "f"),
            ("a", "b"),
            ("x", "y"),
            ("q1", "zz"),
            ("S", "T"),
        ];
        let a = canonical_assert_order(Q).unwrap();
        let b = canonical_assert_order(&rename(Q, &map)).unwrap();
        assert_eq!(rename(&a, &map), b);
    }

    #[test]
    fn push_pop_unchanged() {
        assert!(canonical_assert_order("(push 1)\n(assert true)\n(check-sat)\n").is_none());
    }
}
