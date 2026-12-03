// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Batched relational e-matching.
//!
//! [`Egraph::match_multipatterns`] matches all multi-patterns of a matching round in one pass,
//! bottom-up, in the style of a relational join:
//!
//! 1. The applications of the symbols that occur in the patterns are copied into flat tables,
//!    together with their classes and an index from (symbol, argument position, argument class)
//!    to applications. With relevancy on, only the relevant applications are copied.
//! 2. The patterns are flattened into nodes, children before parents; identical nodes are shared.
//! 3. Each node gets a match table: the distinct (class, variable classes) rows of the
//!    applications it matches. A node takes its candidate applications from the most selective
//!    source: the argument index for a ground child, the argument index for every class a nested
//!    child matched, or all applications of its symbol. A candidate must have the right arity,
//!    its ground children in the right classes and its nested children in classes the child nodes
//!    matched; its variable bindings are then joined with the rows of its nested children.
//! 4. The terms of each multi-pattern are hash-joined on a shared variable.
//!
//! Matches are class-level: one per distinct tuple of variable classes. Each variable is bound to
//! a witness term, the argument of the first matching application in `function_maps` order, as
//! the stock matcher binds it, so that instantiation keys stay stable from round to round. (The
//! stock matcher can also return matches that bind the same classes to other, congruent terms;
//! their instances are equal modulo the e-graph.)

use super::{Egraph, Pattern, PatternId};
use crate::utils::{DeterministicHashMap, FastDeterministicHashMap, FastDeterministicHashSet};
use yaspar_ir::ast::Local;

/// The class and witness of a variable that is not bound (yet).
const UNBOUND: u32 = u32::MAX;

/// The matches of one multi-pattern: rows of one witness term per variable.
pub(crate) struct Matches {
    /// The variables of the multi-pattern, in row order.
    pub(crate) variables: Vec<Local>,
    /// The number of rows.
    len: usize,
    /// The rows, concatenated.
    witnesses: Vec<u32>,
}

impl Matches {
    /// The matches found by the stock matcher, which all bind the same variables.
    fn from_assignments(assignments: Vec<DeterministicHashMap<Local, u32>>) -> Self {
        let variables: Vec<Local> = assignments
            .first()
            .map_or(Vec::new(), |a| a.keys().cloned().collect());
        let witnesses = assignments
            .iter()
            .flat_map(|a| {
                debug_assert!(a.keys().eq(&variables));
                a.values().copied()
            })
            .collect();
        Matches {
            variables,
            len: assignments.len(),
            witnesses,
        }
    }

    /// The rows: the witness of each variable.
    pub(crate) fn rows(&self) -> impl Iterator<Item = &[u32]> {
        let width = self.variables.len();
        (0..self.len).map(move |k| &self.witnesses[k * width..(k + 1) * width])
    }
}

/// The applications of the symbols that occur in the patterns, with the classes of the
/// applications and their arguments at the start of the round.
struct Applications {
    /// Index of each symbol in `symbol_range`.
    symbol_index: FastDeterministicHashMap<String, u32>,
    /// Per symbol: its first application and number of applications. The applications of a
    /// symbol are consecutive, in `function_maps` order.
    symbol_range: Vec<(u32, u32)>,
    /// Per application: its class.
    class: Vec<u32>,
    /// Per application, plus one at the end: the offset of its arguments in `arg_class` and
    /// `arg_term`.
    arg_start: Vec<u32>,
    /// The classes of the arguments of all applications.
    arg_class: Vec<u32>,
    /// The arguments of all applications (the witnesses that variables are bound to).
    arg_term: Vec<u32>,
    /// (symbol, argument position, argument class) -> range of `by_argument_apps`.
    by_argument: FastDeterministicHashMap<(u32, u32, u32), (u32, u32)>,
    /// The applications of each key of `by_argument`, in `function_maps` order.
    by_argument_apps: Vec<u32>,
}

impl Applications {
    /// The applications of `symbol`.
    fn of_symbol(&self, symbol: u32) -> std::ops::Range<u32> {
        let (first, len) = self.symbol_range[symbol as usize];
        first..first + len
    }

    /// The applications of `symbol` whose argument at `position` is in `class`.
    fn with_argument(&self, symbol: u32, position: usize, class: u32) -> &[u32] {
        match self.by_argument.get(&(symbol, position as u32, class)) {
            Some(&(first, len)) => &self.by_argument_apps[first as usize..(first + len) as usize],
            None => &[],
        }
    }

    /// The classes and the terms of the arguments of `app`.
    fn arguments(&self, app: usize) -> (&[u32], &[u32]) {
        let range = self.arg_start[app] as usize..self.arg_start[app + 1] as usize;
        (&self.arg_class[range.clone()], &self.arg_term[range])
    }
}

/// A child of a pattern node.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Child {
    /// A variable, by its index in the variables of the multi-pattern.
    Var(u32),
    /// A ground term, by its class.
    Ground(u32),
    /// A nested application pattern, by its node.
    Node(u32),
}

/// An application pattern, with its children flattened into earlier nodes.
#[derive(Clone, PartialEq, Eq, Hash)]
struct PatternNode {
    /// The symbol, or `None` if the e-graph has no application of it.
    symbol: Option<u32>,
    children: Vec<Child>,
    /// The number of variables of the multi-pattern the node belongs to.
    num_vars: usize,
}

/// A supported multi-pattern, flattened.
struct FlatMultiPattern {
    /// The variables, in the order of the variable indices of the nodes.
    variables: Vec<Local>,
    /// Per term: its node and, per variable, whether the term contains it.
    terms: Vec<(usize, Vec<bool>)>,
}

/// Builds the application tables and the pattern nodes of a round.
struct Flattener<'a> {
    egraph: &'a Egraph,
    applications: Applications,
    /// The keys of `applications.by_argument`, with the application:
    /// (symbol, argument position, argument class, application).
    argument_keys: Vec<(u32, u32, u32, u32)>,
    nodes: Vec<PatternNode>,
    /// The index of each node in `nodes`.
    node_index: FastDeterministicHashMap<PatternNode, usize>,
}

impl<'a> Flattener<'a> {
    fn new(egraph: &'a Egraph) -> Self {
        Flattener {
            egraph,
            applications: Applications {
                symbol_index: FastDeterministicHashMap::default(),
                symbol_range: Vec::new(),
                class: Vec::new(),
                arg_start: vec![0],
                arg_class: Vec::new(),
                arg_term: Vec::new(),
                by_argument: FastDeterministicHashMap::default(),
                by_argument_apps: Vec::new(),
            },
            argument_keys: Vec::new(),
            nodes: Vec::new(),
            node_index: FastDeterministicHashMap::default(),
        }
    }

    /// The index of the symbol `name`, copying its applications on first use.
    fn symbol(&mut self, name: String) -> Option<u32> {
        let apps = &mut self.applications;
        if let Some(&symbol) = apps.symbol_index.get(&name) {
            return Some(symbol);
        }
        let terms = self.egraph.function_maps.get(&name)?;
        let candidates = self.egraph.match_candidates();
        let symbol = apps.symbol_range.len() as u32;
        let first = apps.class.len() as u32;
        for (term, args) in terms {
            if candidates.is_some_and(|c| !c.get(*term as usize).copied().unwrap_or(false)) {
                continue;
            }
            let app = apps.class.len() as u32;
            apps.class.push(self.egraph.find(*term));
            for (position, &arg) in args.iter().enumerate() {
                let class = self.egraph.find(arg);
                apps.arg_class.push(class);
                apps.arg_term.push(arg);
                self.argument_keys
                    .push((symbol, position as u32, class, app));
            }
            apps.arg_start.push(apps.arg_class.len() as u32);
        }
        apps.symbol_range
            .push((first, apps.class.len() as u32 - first));
        apps.symbol_index.insert(name, symbol);
        Some(symbol)
    }

    /// Flattens a multi-pattern, or returns `None` if one of its terms is not an application.
    fn add_multipattern(&mut self, multipattern: &[PatternId]) -> Option<FlatMultiPattern> {
        let patterns = &self.egraph.compiled_patterns;
        // the stock matcher handles terms that are variables or ground terms
        if !multipattern
            .iter()
            .all(|&id| matches!(patterns[id], Pattern::App(..)))
        {
            return None;
        }
        let mut variables = Vec::new();
        for &id in multipattern {
            collect_variables(&patterns[id], &mut variables);
        }
        let terms = multipattern
            .iter()
            .map(|&id| {
                let mut contains = vec![false; variables.len()];
                let node = self.add_node(&patterns[id], &variables, &mut contains);
                (node, contains)
            })
            .collect();
        Some(FlatMultiPattern { variables, terms })
    }

    /// Adds the nodes of the application pattern `pattern` and returns its node. Marks the
    /// variables it contains in `contains`.
    fn add_node(&mut self, pattern: &Pattern, variables: &[Local], contains: &mut [bool]) -> usize {
        let Pattern::App(op, args) = pattern else {
            unreachable!("only application patterns have nodes")
        };
        let children = args
            .iter()
            .map(|arg| match arg {
                Pattern::Var(var) => {
                    let index = variables.iter().position(|v| v == var).unwrap();
                    contains[index] = true;
                    Child::Var(index as u32)
                }
                Pattern::Ground(term) => Child::Ground(self.egraph.find(*term)),
                Pattern::App(..) => Child::Node(self.add_node(arg, variables, contains) as u32),
            })
            .collect();
        let node = PatternNode {
            symbol: self.symbol(op.to_function_map_key()),
            children,
            num_vars: variables.len(),
        };
        if let Some(&index) = self.node_index.get(&node) {
            return index;
        }
        let index = self.nodes.len();
        self.nodes.push(node.clone());
        self.node_index.insert(node, index);
        index
    }

    /// Indexes the applications by argument and returns the tables and the nodes.
    fn finish(mut self) -> (Applications, Vec<PatternNode>) {
        let keys = &mut self.argument_keys;
        keys.sort_unstable();
        let apps = &mut self.applications;
        apps.by_argument_apps = keys.iter().map(|key| key.3).collect();
        let mut first = 0;
        for group in keys.chunk_by(|a, b| (a.0, a.1, a.2) == (b.0, b.1, b.2)) {
            let (symbol, position, class, _) = group[0];
            apps.by_argument
                .insert((symbol, position, class), (first, group.len() as u32));
            first += group.len() as u32;
        }
        (self.applications, self.nodes)
    }
}

/// Appends the variables of `pattern` that are not in `variables` yet, in first-occurrence order.
fn collect_variables(pattern: &Pattern, variables: &mut Vec<Local>) {
    match pattern {
        Pattern::Var(var) => {
            if !variables.contains(var) {
                variables.push(var.clone());
            }
        }
        Pattern::Ground(_) => {}
        Pattern::App(_, args) => {
            for arg in args {
                collect_variables(arg, variables);
            }
        }
    }
}

/// The match tables of the pattern nodes. A row of the table of a node with `n` variables is the
/// class of the matched application, the class of each variable and the witness of each variable
/// (`UNBOUND` for the variables the node does not contain). The rows of a table are distinct in
/// their first `1 + n` entries and sorted, so the rows of one class are consecutive.
struct MatchTables {
    /// The rows of all tables.
    rows: Vec<u32>,
    /// Per node: the offset of its first row in `rows` and its number of rows.
    table: Vec<(u32, u32)>,
    /// Per node: the range of `classes` that holds the classes it matched.
    class_range: Vec<(u32, u32)>,
    /// The classes matched by the nodes.
    classes: Vec<u32>,
    /// (node, class) -> the offset of the node's first row with that class, and the number of
    /// those rows.
    rows_of_class: FastDeterministicHashMap<(u32, u32), (u32, u32)>,
}

impl MatchTables {
    /// Matches all nodes, children first.
    fn new(apps: &Applications, nodes: &[PatternNode]) -> Self {
        let mut tables = MatchTables {
            rows: Vec::new(),
            table: vec![(0, 0); nodes.len()],
            class_range: vec![(0, 0); nodes.len()],
            classes: Vec::new(),
            rows_of_class: FastDeterministicHashMap::default(),
        };
        for (index, node) in nodes.iter().enumerate() {
            tables.match_node(apps, index, node);
        }
        tables
    }

    /// The classes matched by `node`.
    fn classes_of(&self, node: u32) -> &[u32] {
        let (first, len) = self.class_range[node as usize];
        &self.classes[first as usize..(first + len) as usize]
    }

    /// Fills the table of `node`.
    fn match_node(&mut self, apps: &Applications, index: usize, node: &PatternNode) {
        let Some(symbol) = node.symbol else {
            return;
        };
        let children = &node.children;
        if children
            .iter()
            .any(|child| matches!(*child, Child::Node(c) if self.table[c as usize].1 == 0))
        {
            return;
        }

        // The most selective source of candidates: the argument index for a ground child or for
        // the classes of a nested child, or all applications of the symbol.
        let mut fewest = apps.of_symbol(symbol).len();
        let mut source = None;
        for (position, child) in children.iter().enumerate() {
            let count = match *child {
                Child::Ground(class) => apps.with_argument(symbol, position, class).len(),
                Child::Node(c) => {
                    let classes = self.classes_of(c);
                    if classes.len() >= fewest {
                        continue;
                    }
                    let mut count = 0;
                    for &class in classes {
                        count += apps.with_argument(symbol, position, class).len();
                        if count >= fewest {
                            break;
                        }
                    }
                    count
                }
                Child::Var(_) => continue,
            };
            if count < fewest {
                fewest = count;
                source = Some(position);
            }
        }
        let mut candidates = Vec::new();
        match source.map(|position| (position, children[position])) {
            None => candidates.extend(apps.of_symbol(symbol)),
            Some((position, Child::Ground(class))) => {
                candidates.extend_from_slice(apps.with_argument(symbol, position, class));
            }
            Some((position, Child::Node(c))) => {
                for &class in self.classes_of(c) {
                    candidates.extend_from_slice(apps.with_argument(symbol, position, class));
                }
                // `function_maps` order, as from the symbol's applications (stable witnesses)
                candidates.sort_unstable();
            }
            Some((_, Child::Var(_))) => unreachable!("variables are not candidate sources"),
        }

        let num_vars = node.num_vars;
        let mut expander = RowExpander {
            rows: &self.rows,
            num_vars,
            trail: Vec::new(),
            out: Vec::new(),
        };
        let mut nested = Vec::new();
        let mut binding = vec![UNBOUND; 2 * num_vars];
        // Candidates with the same class and argument classes give the same rows, and the
        // first one's witnesses are kept: expand only the first. Without this, equal parents
        // of a large class repeat the rows of its nested child many times over.
        let has_nested = children.iter().any(|c| matches!(c, Child::Node(_)));
        let mut seen_signatures: FastDeterministicHashSet<Vec<u32>> = Default::default();
        'candidates: for &app in &candidates {
            let app = app as usize;
            let (arg_classes, arg_terms) = apps.arguments(app);
            if arg_classes.len() != children.len() {
                continue;
            }
            nested.clear();
            for (child, &arg_class) in children.iter().zip(arg_classes) {
                match *child {
                    Child::Ground(class) if arg_class != class => continue 'candidates,
                    Child::Node(c) => match self.rows_of_class.get(&(c, arg_class)) {
                        Some(&rows) => nested.push(rows),
                        None => continue 'candidates,
                    },
                    _ => {}
                }
            }
            if has_nested {
                let mut signature = Vec::with_capacity(arg_classes.len() + 1);
                signature.push(apps.class[app]);
                signature.extend_from_slice(arg_classes);
                if !seen_signatures.insert(signature) {
                    continue;
                }
            }
            binding.fill(UNBOUND);
            for ((child, &arg_class), &arg_term) in children.iter().zip(arg_classes).zip(arg_terms)
            {
                if let Child::Var(var) = *child {
                    let var = var as usize;
                    if binding[var] == UNBOUND {
                        binding[var] = arg_class;
                        binding[num_vars + var] = arg_term;
                    } else if binding[var] != arg_class {
                        continue 'candidates;
                    }
                }
            }
            expander.expand(apps.class[app], &nested, &mut binding);
        }
        let new_rows = expander.out;
        self.add_table(index, num_vars, &new_rows);
    }

    /// Stores the distinct rows of `new_rows` as the table of `node`: the first of the rows with
    /// equal class and variable classes is kept.
    fn add_table(&mut self, node: usize, num_vars: usize, new_rows: &[u32]) {
        let width = 1 + 2 * num_vars;
        let key = |row: u32| &new_rows[row as usize * width..row as usize * width + 1 + num_vars];
        let mut order: Vec<u32> = (0..(new_rows.len() / width) as u32).collect();
        if order.is_empty() {
            return;
        }
        // a stable sort, so equal keys keep candidate order
        order.sort_by(|&x, &y| key(x).cmp(key(y)));
        order.dedup_by(|x, y| key(*x) == key(*y));
        let start = self.rows.len() as u32;
        self.table[node] = (start, order.len() as u32);
        let first_class = self.classes.len() as u32;
        let mut current_class = UNBOUND;
        let mut class_first_row = 0;
        let mut class_rows = 0;
        for (k, &row) in order.iter().enumerate() {
            let row = &new_rows[row as usize * width..(row as usize + 1) * width];
            if row[0] != current_class {
                if class_rows > 0 {
                    self.rows_of_class
                        .insert((node as u32, current_class), (class_first_row, class_rows));
                }
                current_class = row[0];
                class_first_row = start + (k * width) as u32;
                class_rows = 0;
                self.classes.push(current_class);
            }
            class_rows += 1;
            self.rows.extend_from_slice(row);
        }
        self.rows_of_class
            .insert((node as u32, current_class), (class_first_row, class_rows));
        self.class_range[node] = (first_class, self.classes.len() as u32 - first_class);
    }

    /// Joins the tables of the terms of `multipattern`.
    fn join(&self, multipattern: &FlatMultiPattern) -> Matches {
        let num_vars = multipattern.variables.len();
        let table_width = 1 + 2 * num_vars;
        // a partial match: the class of each variable, then the witness of each variable
        let width = 2 * num_vars;
        let mut partial: Vec<u32> = Vec::new();
        let mut num_partial = 0;
        let mut bound = vec![false; num_vars];
        for (term_index, (node, contains)) in multipattern.terms.iter().enumerate() {
            let (first, len) = self.table[*node];
            let rows = &self.rows[first as usize..first as usize + len as usize * table_width];
            let row = |k: usize| &rows[k * table_width + 1..(k + 1) * table_width];
            if term_index == 0 {
                num_partial = if num_vars == 0 { 1 } else { len as usize };
                for k in 0..len as usize {
                    partial.extend_from_slice(row(k));
                }
            } else if num_vars > 0 {
                let mut next = Vec::new();
                let mut num_next = 0;
                let mut merged = vec![0; width];
                let mut merge = |a: &[u32], b: &[u32], next: &mut Vec<u32>| {
                    for var in 0..num_vars {
                        if a[var] == UNBOUND {
                            merged[var] = b[var];
                            merged[num_vars + var] = b[num_vars + var];
                        } else {
                            if b[var] != UNBOUND && b[var] != a[var] {
                                return;
                            }
                            merged[var] = a[var];
                            merged[num_vars + var] = a[num_vars + var];
                        }
                    }
                    next.extend_from_slice(&merged);
                    num_next += 1;
                };
                let partials = partial.chunks_exact(width).take(num_partial);
                if let Some(shared) = (0..num_vars).find(|&var| bound[var] && contains[var]) {
                    let mut rows_by_class: FastDeterministicHashMap<u32, Vec<usize>> =
                        FastDeterministicHashMap::default();
                    for k in 0..len as usize {
                        rows_by_class.entry(row(k)[shared]).or_default().push(k);
                    }
                    for a in partials {
                        for &k in rows_by_class.get(&a[shared]).into_iter().flatten() {
                            merge(a, row(k), &mut next);
                        }
                    }
                } else {
                    for a in partials {
                        for k in 0..len as usize {
                            merge(a, row(k), &mut next);
                        }
                    }
                }
                partial = next;
                num_partial = num_next;
            }
            for (bound, &contains) in bound.iter_mut().zip(contains) {
                *bound |= contains;
            }
            if len == 0 || num_partial == 0 {
                num_partial = 0;
                break;
            }
        }
        let mut matches = Matches {
            variables: multipattern.variables.clone(),
            len: 0,
            witnesses: Vec::new(),
        };
        if num_vars == 0 {
            matches.len = num_partial.min(1);
        } else {
            // one match per tuple of variable classes, the first one in join order
            let classes = |x: usize| &partial[x * width..x * width + num_vars];
            let mut order: Vec<usize> = (0..num_partial).collect();
            order.sort_by(|&x, &y| classes(x).cmp(classes(y)));
            order.dedup_by(|x, y| classes(*x) == classes(*y));
            matches.len = order.len();
            for x in order {
                matches
                    .witnesses
                    .extend_from_slice(&partial[x * width + num_vars..(x + 1) * width]);
            }
        }
        matches
    }
}

/// Builds the rows of a candidate application: its variable bindings joined with one row of each
/// nested child, in every consistent combination.
struct RowExpander<'a> {
    /// The rows of the match tables.
    rows: &'a [u32],
    num_vars: usize,
    /// The variables bound by the rows of the nested children currently chosen.
    trail: Vec<usize>,
    /// The built rows, concatenated.
    out: Vec<u32>,
}

impl RowExpander<'_> {
    /// Adds the rows of an application of `class` with the variable classes and witnesses in
    /// `binding`, joined with the rows `nested` of its remaining nested children (each given by
    /// the offset of the first row and the number of rows).
    fn expand(&mut self, class: u32, nested: &[(u32, u32)], binding: &mut [u32]) {
        let num_vars = self.num_vars;
        let Some((&(first, len), rest)) = nested.split_first().filter(|_| num_vars > 0) else {
            self.out.push(class);
            self.out.extend_from_slice(binding);
            return;
        };
        let width = 1 + 2 * num_vars;
        for k in 0..len as usize {
            let row = first as usize + k * width + 1;
            let trail_len = self.trail.len();
            let mut consistent = true;
            for var in 0..num_vars {
                let var_class = self.rows[row + var];
                if var_class == UNBOUND {
                    continue;
                }
                if binding[var] == UNBOUND {
                    binding[var] = var_class;
                    binding[num_vars + var] = self.rows[row + num_vars + var];
                    self.trail.push(var);
                } else if binding[var] != var_class {
                    consistent = false;
                    break;
                }
            }
            if consistent {
                self.expand(class, rest, binding);
            }
            for var in self.trail.drain(trail_len..) {
                binding[var] = UNBOUND;
                binding[num_vars + var] = UNBOUND;
            }
        }
    }
}

impl Egraph {
    /// Matches each multi-pattern of `multipatterns` against the e-graph. Multi-patterns with a
    /// term that is not an application are matched by the stock matcher.
    pub(crate) fn match_multipatterns(&mut self, multipatterns: &[&[PatternId]]) -> Vec<Matches> {
        let mut flattener = Flattener::new(self);
        let flat: Vec<Option<FlatMultiPattern>> = multipatterns
            .iter()
            .map(|multipattern| flattener.add_multipattern(multipattern))
            .collect();
        let (apps, nodes) = flattener.finish();
        let tables = MatchTables::new(&apps, &nodes);
        flat.iter()
            .zip(multipatterns)
            .map(|(flat, multipattern)| match flat {
                Some(flat) => tables.join(flat),
                None => {
                    let pairs: Vec<(PatternId, Option<u32>)> =
                        multipattern.iter().map(|&id| (id, None)).collect();
                    let assignments =
                        self.match_patterns(&mut DeterministicHashMap::default(), &pairs);
                    Matches::from_assignments(assignments)
                }
            })
            .collect()
    }
}
