// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! E-graph explanations, read as statements about terms (verified).
//!
//! `explain.rs` shows that an explanation implies `u = v` for every valuation of the e-graph
//! ids that respects congruence over the term slots. Here the valuation is the one an
//! interpretation gives: an id is worth the value of the term it stands for
//! (`TermTable::eterm`). It respects congruence when the term slots match the terms
//! (`slots_link`): a registered application of a congruence operator stands for a term whose
//! arguments are the terms of its argument ids, and two applications with the same operator
//! key have the same head symbol. `slots_link` also says that a registered constant stands for
//! an integer or Boolean literal, and that two distinct ids of constants stand for different
//! literals. Then:
//!
//! * `lemma_explanation_holds`: in every interpretation in which the equations of the
//!   explanation's pairs hold, `(= u v)` holds;
//! * `lemma_explanation_clause`: so the clause `¬l₁ ∨ … ∨ ¬lₖ ∨ l` is valid when each `lᵢ`
//!   stands for the equation of the `i`-th pair and `l` for `(= u v)`;
//! * [`explanation_lits`]: the negated equation literals of an explanation (the
//!   `-make_eq(a, b)` that conflict clauses are built from), each still standing for its
//!   equation after the later ones are allocated (`lemma_denotes_eq_grow`);
//! * [`conflict_clause`]: the clause of an e-graph conflict (`conflict.rs`), proved valid
//!   (`lemma_conflict_valid`) and without repeated literals, in a `ClauseBuf` for
//!   `Glue::push_proved`. A conflict ends with the equation of the explained pair, with the
//!   negation of a literal that implies the pair's disequality (`diseq_ok`), or, for two
//!   distinct constants, with nothing.
//!
//! `slots_link` is an invariant of term registration (`SolverState::insert_predecessor` and
//! `build_pattern_tree`), which is not verified: it is the call-site obligation of the lemmas
//! here (S6). The other call-site obligation of [`conflict_clause`] is that the e-graph's
//! disequality claims are true (`claims_ok`, S7). See `VERIFICATION_PLAN.md`.

#[cfg(verus_only)]
use crate::egraphs::basic::repr::{Op, TermSlot};
use crate::solver_state::SolverState;
use crate::utils::DeterministicHashSet;
use crate::verified::clause_buf::ClauseBuf;
#[cfg(verus_only)]
use crate::verified::clause_queue::clause_of;
use crate::verified::cnf_cache::CNFCache;
use crate::verified::conflict::{EufConflict, Tail};
#[cfg(verus_only)]
use crate::verified::conflict::{const_pair, const_slot};
#[cfg(verus_only)]
use crate::verified::explain::*;
#[cfg(verus_only)]
use crate::verified::proof_forest::*;
use crate::verified::solver_state_spec::ss_cache_ref;
#[cfg(verus_only)]
use crate::verified::solver_state_spec::*;
use crate::verified::term_lits::make_eq;
#[cfg(verus_only)]
use crate::verified::term_lits::*;
#[cfg(verus_only)]
use crate::verified::term_table::TermTable;
#[cfg(verus_only)]
use crate::verified::view::*;
#[cfg(verus_only)]
use sundance_spec::clauses::*;
#[cfg(verus_only)]
use sundance_spec::denote::*;
#[cfg(verus_only)]
use sundance_spec::semantics::*;
#[cfg(verus_only)]
use sundance_spec::syntax::{DtSig, Sig, Term as STerm};
#[cfg(verus_only)]
use sundance_spec::typing::lemma_eval_seq_index;
use vstd::prelude::*;

verus! {

broadcast use vstd::std_specs::btree::group_btree_axioms;

/// The view of the term e-graph id `e` stands for.
pub(crate) open spec fn eview(tt: TermTable, vsig: Sig, e: u32) -> STerm {
    view(vsig, tt.eterm(e).unwrap())
}

/// The arguments of an application, an equation or an `ite`.
pub(crate) open spec fn args_of(t: STerm) -> Seq<STerm> {
    match t {
        STerm::App(_, args) => args,
        STerm::Arith(_, args) => args,
        STerm::Eq(a, b) => seq![*a, *b],
        STerm::Ite(c, a, b) => seq![*c, *a, *b],
        _ => Seq::empty(),
    }
}

/// `t1` and `t2` have the same head: the same function symbol, the same arithmetic operator,
/// or both are equations or both `ite`s.
pub(crate) open spec fn same_head(t1: STerm, t2: STerm) -> bool {
    match (t1, t2) {
        (STerm::App(f, _), STerm::App(g, _)) => f == g,
        (STerm::Arith(o, _), STerm::Arith(p, _)) => o == p,
        (STerm::Eq(..), STerm::Eq(..)) => true,
        (STerm::Ite(..), STerm::Ite(..)) => true,
        _ => false,
    }
}

/// `t` is an integer or a Boolean literal.
pub(crate) open spec fn const_lit(t: STerm) -> bool {
    t is IntLit || t is BoolLit
}

/// The slot of `e` matches its term: if it holds an application of a congruence operator,
/// `e` stands for a term whose arguments are the terms of the argument ids, in order; if it
/// holds a constant, `e` stands for an integer or a Boolean literal.
pub(crate) open spec fn slot_matches(terms: Seq<TermSlot>, tt: TermTable, vsig: Sig, e: u32) -> bool {
    match slot_entry(terms, e) {
        Some(en) => {
            &&& cong_op(en.op) ==> {
                let cs = children_seq(en.children);
                &&& tt.eterm(e) is Some
                &&& args_of(eview(tt, vsig, e)).len() == cs.len()
                &&& forall|i: int|
                    #![trigger cs[i]]
                    0 <= i < cs.len() ==> tt.eterm(cs[i]) is Some && eview(tt, vsig, cs[i])
                        == args_of(eview(tt, vsig, e))[i]
            }
            &&& en.op is Constant ==> tt.eterm(e) is Some && const_lit(eview(tt, vsig, e))
        },
        None => true,
    }
}

/// The term slots of the e-graph match the terms the ids stand for: every slot matches its
/// term, two applications of the same congruence operator (the same operator key, so the
/// same identifier) with the same arity have the same head, and two distinct ids of constants
/// stand for different literals.
pub(crate) open spec fn slots_link(terms: Seq<TermSlot>, tt: TermTable, vsig: Sig) -> bool {
    &&& forall|e: u32| #[trigger] slot_matches(terms, tt, vsig, e)
    &&& forall|a: u32, b: u32|
        #[trigger] cong_ok(terms, a, b) ==> same_head(eview(tt, vsig, a), eview(tt, vsig, b))
    &&& forall|a: u32, b: u32|
        #[trigger] const_pair(terms, a, b) ==> eview(tt, vsig, a) != eview(tt, vsig, b)
}

/// The valuation of e-graph ids an interpretation gives: the value of the term an id stands for.
pub(crate) open spec fn eval_val(dt: DtSig, I: Interp, tt: TermTable, vsig: Sig) -> spec_fn(u32) -> Value {
    |e: u32| eval(dt, I, Map::empty(), eview(tt, vsig, e))
}

/// Two terms with the same head and pairwise equal argument values have the same value.
proof fn lemma_same_head_eval(dt: DtSig, I: Interp, t1: STerm, t2: STerm)
    requires
        same_head(t1, t2),
        args_of(t1).len() == args_of(t2).len(),
        forall|i: int|
            #![trigger args_of(t1)[i]]
            0 <= i < args_of(t1).len() ==> eval(dt, I, Map::empty(), args_of(t1)[i]) == eval(
                dt,
                I,
                Map::empty(),
                args_of(t2)[i],
            ),
    ensures
        eval(dt, I, Map::empty(), t1) == eval(dt, I, Map::empty(), t2),
{
    let env = Map::<sundance_spec::syntax::Sym, Value>::empty();
    match (t1, t2) {
        (STerm::App(f, xs), STerm::App(g, ys)) => {
            lemma_eval_seq_index(dt, I, env, xs, xs.len() as int);
            lemma_eval_seq_index(dt, I, env, ys, ys.len() as int);
            assert(eval_seq(dt, I, env, xs, xs.len() as int) =~= eval_seq(dt, I, env, ys, ys.len() as int)) by {
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] eval_seq(dt, I, env, xs, xs.len() as int)[i]
                    == eval_seq(dt, I, env, ys, ys.len() as int)[i] by {
                    assert(args_of(t1)[i] == xs[i]);
                }
            }
        },
        (STerm::Arith(o, xs), STerm::Arith(p, ys)) => {
            lemma_eval_seq_index(dt, I, env, xs, xs.len() as int);
            lemma_eval_seq_index(dt, I, env, ys, ys.len() as int);
            assert(eval_seq(dt, I, env, xs, xs.len() as int) =~= eval_seq(dt, I, env, ys, ys.len() as int)) by {
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] eval_seq(dt, I, env, xs, xs.len() as int)[i]
                    == eval_seq(dt, I, env, ys, ys.len() as int)[i] by {
                    assert(args_of(t1)[i] == xs[i]);
                }
            }
        },
        (STerm::Eq(a1, b1), STerm::Eq(a2, b2)) => {
            assert(args_of(t1)[0] == *a1 && args_of(t2)[0] == *a2);
            assert(args_of(t1)[1] == *b1 && args_of(t2)[1] == *b2);
        },
        (STerm::Ite(c1, a1, b1), STerm::Ite(c2, a2, b2)) => {
            assert(args_of(t1)[0] == *c1 && args_of(t2)[0] == *c2);
            assert(args_of(t1)[1] == *a1 && args_of(t2)[1] == *a2);
            assert(args_of(t1)[2] == *b1 && args_of(t2)[2] == *b2);
        },
        _ => {},
    }
}

/// When the slots match the terms, an interpretation's valuation respects congruence.
pub(crate) proof fn lemma_congruent_eval(terms: Seq<TermSlot>, tt: TermTable, vsig: Sig, dt: DtSig, I: Interp)
    requires
        slots_link(terms, tt, vsig),
    ensures
        congruent(terms, eval_val(dt, I, tt, vsig)),
{
    let val = eval_val(dt, I, tt, vsig);
    assert forall|a: u32, b: u32| #[trigger] cong_ok(terms, a, b) && pairs_hold(val, arg_pairs(terms, a, b))
        implies val(a) == val(b) by {
        let ea = slot_entry(terms, a).unwrap();
        let eb = slot_entry(terms, b).unwrap();
        let ca = children_seq(ea.children);
        let cb = children_seq(eb.children);
        assert(slot_matches(terms, tt, vsig, a));
        assert(slot_matches(terms, tt, vsig, b));
        let ta = eview(tt, vsig, a);
        let tb = eview(tt, vsig, b);
        let ps = arg_pairs(terms, a, b);
        assert forall|i: int| #![trigger args_of(ta)[i]] 0 <= i < args_of(ta).len() implies eval(
            dt,
            I,
            Map::empty(),
            args_of(ta)[i],
        ) == eval(dt, I, Map::empty(), args_of(tb)[i]) by {
            assert(ps[i] == (ca[i], cb[i]));
            assert(val(ps[i].0) == val(ps[i].1));
            assert(eview(tt, vsig, ca[i]) == args_of(ta)[i]);
            assert(eview(tt, vsig, cb[i]) == args_of(tb)[i]);
        }
        lemma_same_head_eval(dt, I, ta, tb);
    }
}

/// The equations of the pairs `ps` hold in `I` (through the terms the ids stand for).
pub(crate) open spec fn eqs_hold(dt: DtSig, I: Interp, tt: TermTable, vsig: Sig, ps: Seq<(u32, u32)>) -> bool {
    forall|i: int|
        #![trigger ps[i]]
        0 <= i < ps.len() ==> holds(dt, I, eq_view(vsig, tt.eterm(ps[i].0).unwrap(), tt.eterm(ps[i].1).unwrap()))
}

/// An explanation is sound for terms: in every interpretation in which the equations of its
/// pairs hold, `(= u v)` holds.
pub(crate) proof fn lemma_explanation_holds(
    terms: Seq<TermSlot>,
    tt: TermTable,
    vsig: Sig,
    eqs: Seq<(u32, u32)>,
    u: u32,
    v: u32,
    dt: DtSig,
    I: Interp,
)
    requires
        implied(terms, eqs, u, v),
        slots_link(terms, tt, vsig),
        eqs_hold(dt, I, tt, vsig, eqs),
    ensures
        holds(dt, I, eq_view(vsig, tt.eterm(u).unwrap(), tt.eterm(v).unwrap())),
{
    let val = eval_val(dt, I, tt, vsig);
    lemma_congruent_eval(terms, tt, vsig, dt, I);
    assert forall|i: int| #![trigger eqs[i]] 0 <= i < eqs.len() implies val(eqs[i].0) == val(eqs[i].1) by {
        assert(holds(dt, I, eq_view(vsig, tt.eterm(eqs[i].0).unwrap(), tt.eterm(eqs[i].1).unwrap())));
    }
    assert(pairs_hold(val, eqs));
    assert(val(u) == val(v));
}

/// A literal that stands for an equation between e-graph ids keeps standing for it as the
/// cache and the term table grow (the literals of an explanation are allocated one after the
/// other).
pub(crate) proof fn lemma_denotes_eq_grow(
    c0: CNFCache,
    c1: CNFCache,
    t0: TermTable,
    t1: TermTable,
    l: int,
    x: u32,
    y: u32,
)
    requires
        c0.grows_to(&c1),
        t0.inv(),
        t0.grows_to(&t1),
        denotes_eq(c0, t0, l, x, y),
    ensures
        denotes_eq(c1, t1, l, x, y),
{
    t0.lemma_eterm_stable(&t1, x);
    t0.lemma_eterm_stable(&t1, y);
    lemma_denotes_extend(
        c0.sig(),
        c1.sig(),
        c0.lits(),
        c1.lits(),
        l,
        eq_view(c0.vsig(), t0.eterm(x).unwrap(), t0.eterm(y).unwrap()),
    );
}

/// The clause of an explanation: if `ls[i]` stands for the equation of the `i`-th pair and `l`
/// for `(= u v)`, then `¬ls[0] ∨ … ∨ ¬ls[k-1] ∨ l` is valid.
pub(crate) proof fn lemma_explanation_clause(
    terms: Seq<TermSlot>,
    c: CNFCache,
    tt: TermTable,
    eqs: Seq<(u32, u32)>,
    ls: Seq<i32>,
    u: u32,
    v: u32,
    l: i32,
)
    requires
        implied(terms, eqs, u, v),
        slots_link(terms, tt, c.vsig()),
        ls.len() == eqs.len(),
        forall|i: int| #![trigger ls[i]] 0 <= i < ls.len() ==> ls[i] != i32::MIN && denotes_eq(c, tt, ls[i] as int, eqs[i].0, eqs[i].1),
        denotes_eq(c, tt, l as int, u, v),
    ensures
        valid_clause(c.sig(), c.lits(), ls.map_values(|x: i32| -(x as int)).push(l as int)),
{
    let sig = c.sig();
    let lits = c.lits();
    let vsig = c.vsig();
    let cl = ls.map_values(|x: i32| -(x as int)).push(l as int);
    assert forall|i: int| #![trigger cl[i]] 0 <= i < cl.len() implies cl[i] != 0 && lits.contains_key(
        var_of(cl[i]),
    ) by {
        if i < ls.len() {
            assert(cl[i] == -(ls[i] as int));
            assert(var_of(-(ls[i] as int)) == var_of(ls[i] as int));
        } else {
            assert(cl[i] == l as int);
        }
    }
    assert forall|I: Interp| #[trigger] wf_interp(sig, I) implies clause_sat(induced(sig.dt, I, lits), cl) by {
        let a = induced(sig.dt, I, lits);
        if exists|i: int| 0 <= i < ls.len() && !lit_true(a, ls[i] as int) {
            let i = choose|i: int| 0 <= i < ls.len() && !lit_true(a, ls[i] as int);
            assert(cl[i] == -(ls[i] as int));
            assert(lit_true(a, cl[i]));
        } else {
            assert forall|i: int| #![trigger eqs[i]] 0 <= i < eqs.len() implies holds(
                sig.dt,
                I,
                eq_view(vsig, tt.eterm(eqs[i].0).unwrap(), tt.eterm(eqs[i].1).unwrap()),
            ) by {
                assert(denotes_eq(c, tt, ls[i] as int, eqs[i].0, eqs[i].1));
                assert(lit_true(a, ls[i] as int));
            }
            lemma_explanation_holds(terms, tt, vsig, eqs, u, v, sig.dt, I);
            assert(holds(sig.dt, I, eq_view(vsig, tt.eterm(u).unwrap(), tt.eterm(v).unwrap())));
            assert(cl[ls.len() as int] == l as int);
            assert(lit_true(a, cl[ls.len() as int]));
        }
    }
}

/// The negated equation literals `-make_eq(a, b)` of the pairs `eqs`, in order: each `-r[i]`
/// stands for the equation of the `i`-th pair, in the final cache (`lemma_denotes_eq_grow`).
pub fn explanation_lits(ss: &mut SolverState, eqs: &[(u32, u32)]) -> (r: Vec<i32>)
    requires
        ss_cache(*old(ss)).inv(),
        ss_terms(*old(ss)).inv(),
        forall|i: int|
            #![trigger eqs@[i]]
            0 <= i < eqs@.len() ==> ss_terms(*old(ss)).eterm(eqs@[i].0) is Some && ss_terms(
                *old(ss),
            ).eterm(eqs@[i].1) is Some && eq_ok(*old(ss), eqs@[i].0, eqs@[i].1),
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_terms(*old(ss)).grows_to(&ss_terms(*final(ss))),
        r@.len() == eqs@.len(),
        forall|i: int|
            #![trigger r@[i]]
            0 <= i < r@.len() ==> r@[i] != i32::MIN && denotes_eq(
                ss_cache(*final(ss)),
                ss_terms(*final(ss)),
                -(r@[i] as int),
                eqs@[i].0,
                eqs@[i].1,
            ),
{
    let ghost s0 = *ss;
    let mut r: Vec<i32> = Vec::with_capacity(eqs.len());
    let mut i: usize = 0;
    proof {
        ss_cache(s0).lemma_grows_refl();
        ss_terms(s0).lemma_grows_refl();
    }
    while i < eqs.len()
        invariant
            0 <= i <= eqs@.len(),
            r@.len() == i,
            ss_grows(s0, *ss),
            ss_terms(s0).inv(),
            ss_terms(s0).grows_to(&ss_terms(*ss)),
            forall|k: int|
                #![trigger eqs@[k]]
                0 <= k < eqs@.len() ==> ss_terms(s0).eterm(eqs@[k].0) is Some && ss_terms(s0).eterm(
                    eqs@[k].1,
                ) is Some && eq_ok(s0, eqs@[k].0, eqs@[k].1),
            forall|k: int|
                #![trigger r@[k]]
                0 <= k < i ==> r@[k] != i32::MIN && denotes_eq(
                    ss_cache(*ss),
                    ss_terms(*ss),
                    -(r@[k] as int),
                    eqs@[k].0,
                    eqs@[k].1,
                ),
        decreases eqs@.len() - i,
    {
        let (a, b) = eqs[i];
        let ghost s1 = *ss;
        proof {
            // The equation is still well-sorted: the signature and the terms of the ids are
            // unchanged.
            let t0 = ss_terms(s0);
            let t1 = ss_terms(s1);
            assert(eq_ok(s0, a, b));
            t0.lemma_eterm_stable(&t1, a);
            t0.lemma_eterm_stable(&t1, b);
            assert(eq_ok(s1, a, b));
        }
        let l = make_eq(ss, a, b);
        let ghost s2 = *ss;
        proof {
            ss_cache(s2).lemma_mapped_lit_ok(l as int);
            ss_cache(s2).lemma_grows_refl();
            lemma_ss_grows_trans(s0, s1, s2);
            ss_terms(s0).lemma_grows_trans(&ss_terms(s1), &ss_terms(s2));
        }
        r.push(-l);
        proof {
            assert(-r@[i as int] == l);
            assert forall|k: int| #![trigger r@[k]] 0 <= k < i + 1 implies r@[k] != i32::MIN && denotes_eq(
                ss_cache(s2),
                ss_terms(s2),
                -(r@[k] as int),
                eqs@[k].0,
                eqs@[k].1,
            ) by {
                if k < i {
                    lemma_denotes_eq_grow(
                        ss_cache(s1),
                        ss_cache(s2),
                        ss_terms(s1),
                        ss_terms(s2),
                        -(r@[k] as int),
                        eqs@[k].0,
                        eqs@[k].1,
                    );
                } else {
                    lemma_denotes_eq_grow(
                        ss_cache(s2),
                        ss_cache(s2),
                        ss_terms(s1),
                        ss_terms(s2),
                        l as int,
                        a,
                        b,
                    );
                }
            }
        }
        i = i + 1;
    }
    r
}

// ---------------------------------------------------------------------------------
// Conflict clauses
// ---------------------------------------------------------------------------------

/// The ids `x` and `y` stand for terms of one sort (what `make_eq(x, y)` needs, for ids that
/// are mapped already).
pub(crate) open spec fn pair_ok(ss: SolverState, x: u32, y: u32) -> bool {
    ss_terms(ss).eterm(x) is Some && ss_terms(ss).eterm(y) is Some && eq_ok(ss, x, y)
}

/// Every pair of `eqs` stands for terms of one sort (the precondition of `explanation_lits`).
pub(crate) open spec fn pairs_ok(ss: SolverState, eqs: Seq<(u32, u32)>) -> bool {
    forall|i: int|
        #![trigger eqs[i]]
        0 <= i < eqs.len() ==> ss_terms(ss).eterm(eqs[i].0) is Some && ss_terms(ss).eterm(
            eqs[i].1,
        ) is Some && eq_ok(ss, eqs[i].0, eqs[i].1)
}

/// The claim of a disequality: the literal `l` (read through cache `c`) implies that the terms
/// of the ids `x` and `y` are different, in every interpretation.
pub(crate) open spec fn diseq_ok(c: CNFCache, tt: TermTable, l: i32, x: u32, y: u32) -> bool {
    &&& l != 0
    &&& l != i32::MIN
    &&& c.lits().contains_key(var_of(l as int))
    &&& tt.eterm(x) is Some
    &&& tt.eterm(y) is Some
    &&& forall|I: Interp|
        #![trigger induced(c.sig().dt, I, c.lits())]
        wf_interp(c.sig(), I) && lit_true(induced(c.sig().dt, I, c.lits()), l as int) ==> !holds(
            c.sig().dt,
            I,
            eq_view(c.vsig(), tt.eterm(x).unwrap(), tt.eterm(y).unwrap()),
        )
}

/// Every recorded disequality claim is true.
pub(crate) open spec fn claims_ok(c: CNFCache, tt: TermTable, claims: Set<(i32, u32, u32)>) -> bool {
    forall|cl: (i32, u32, u32)| #[trigger] claims.contains(cl) ==> diseq_ok(c, tt, cl.0, cl.1, cl.2)
}

/// A disequality claim survives the growth of the cache and the term table.
pub(crate) proof fn lemma_diseq_ok_grow(
    c0: CNFCache,
    c1: CNFCache,
    t0: TermTable,
    t1: TermTable,
    l: i32,
    x: u32,
    y: u32,
)
    requires
        c0.grows_to(&c1),
        t0.inv(),
        t0.grows_to(&t1),
        diseq_ok(c0, t0, l, x, y),
    ensures
        diseq_ok(c1, t1, l, x, y),
{
    t0.lemma_eterm_stable(&t1, x);
    t0.lemma_eterm_stable(&t1, y);
    let sig = c0.sig();
    let v = var_of(l as int);
    assert forall|I: Interp| #![trigger induced(c1.sig().dt, I, c1.lits())] wf_interp(c1.sig(), I)
        && lit_true(induced(c1.sig().dt, I, c1.lits()), l as int) implies !holds(
        c1.sig().dt,
        I,
        eq_view(c1.vsig(), t1.eterm(x).unwrap(), t1.eterm(y).unwrap()),
    ) by {
        assert(induced(sig.dt, I, c0.lits())(v) == induced(sig.dt, I, c1.lits())(v));
        assert(lit_true(induced(sig.dt, I, c0.lits()), l as int));
    }
}

/// The claims survive the growth of the cache and the term table.
pub(crate) proof fn lemma_claims_ok_grow(
    c0: CNFCache,
    c1: CNFCache,
    t0: TermTable,
    t1: TermTable,
    claims: Set<(i32, u32, u32)>,
)
    requires
        c0.grows_to(&c1),
        t0.inv(),
        t0.grows_to(&t1),
        claims_ok(c0, t0, claims),
    ensures
        claims_ok(c1, t1, claims),
{
    assert forall|cl: (i32, u32, u32)| #[trigger] claims.contains(cl) implies diseq_ok(
        c1,
        t1,
        cl.0,
        cl.1,
        cl.2,
    ) by {
        lemma_diseq_ok_grow(c0, c1, t0, t1, cl.0, cl.1, cl.2);
    }
}

/// The slots keep matching the terms as the term table grows.
pub(crate) proof fn lemma_slots_link_grow(terms: Seq<TermSlot>, t0: TermTable, t1: TermTable, vsig: Sig)
    requires
        t0.inv(),
        t0.grows_to(&t1),
        slots_link(terms, t0, vsig),
    ensures
        slots_link(terms, t1, vsig),
{
    assert forall|e: u32| #[trigger] slot_matches(terms, t1, vsig, e) by {
        assert(slot_matches(terms, t0, vsig, e));
        match slot_entry(terms, e) {
            Some(en) => {
                if cong_op(en.op) {
                    let cs = children_seq(en.children);
                    t0.lemma_eterm_stable(&t1, e);
                    assert forall|i: int| #![trigger cs[i]] 0 <= i < cs.len() implies t1.eterm(cs[i]) is Some
                        && eview(t1, vsig, cs[i]) == args_of(eview(t1, vsig, e))[i] by {
                        t0.lemma_eterm_stable(&t1, cs[i]);
                    }
                }
                if en.op is Constant {
                    t0.lemma_eterm_stable(&t1, e);
                }
            },
            None => {},
        }
    }
    assert forall|a: u32, b: u32| #[trigger] cong_ok(terms, a, b) implies same_head(
        eview(t1, vsig, a),
        eview(t1, vsig, b),
    ) by {
        assert(slot_matches(terms, t0, vsig, a));
        assert(slot_matches(terms, t0, vsig, b));
        t0.lemma_eterm_stable(&t1, a);
        t0.lemma_eterm_stable(&t1, b);
    }
    assert forall|a: u32, b: u32| #[trigger] const_pair(terms, a, b) implies eview(t1, vsig, a)
        != eview(t1, vsig, b) by {
        assert(slot_matches(terms, t0, vsig, a));
        assert(slot_matches(terms, t0, vsig, b));
        t0.lemma_eterm_stable(&t1, a);
        t0.lemma_eterm_stable(&t1, b);
    }
}

/// How a conflict clause ends (`ts`), read through cache `c`: the equation of `(a, b)`, the
/// negation of a literal that implies `a ≠ b`, or nothing for two distinct constants.
pub(crate) open spec fn tail_ok(
    c: CNFCache,
    tt: TermTable,
    terms: Seq<TermSlot>,
    tail: Tail,
    a: u32,
    b: u32,
    ts: Seq<i32>,
) -> bool {
    match tail {
        Tail::Eq => ts.len() == 1 && ts[0] != i32::MIN && denotes_eq(c, tt, ts[0] as int, a, b),
        Tail::Lit(l) => ts.len() == 1 && ts[0] == -l && diseq_ok(c, tt, l, a, b),
        Tail::Clash => ts.len() == 0 && const_pair(terms, a, b),
    }
}

/// Two different literals have different values.
proof fn lemma_const_lits_differ(dt: DtSig, I: Interp, s: STerm, t: STerm)
    requires
        const_lit(s),
        const_lit(t),
        s != t,
    ensures
        eval(dt, I, Map::empty(), s) != eval(dt, I, Map::empty(), t),
{
}

/// A conflict clause is valid: `ls` are the negated equations of the explanation `eqs` of
/// `a = b`, and `ts` ends the clause (`tail_ok`).
pub(crate) proof fn lemma_conflict_valid(
    terms: Seq<TermSlot>,
    c: CNFCache,
    tt: TermTable,
    eqs: Seq<(u32, u32)>,
    a: u32,
    b: u32,
    tail: Tail,
    ls: Seq<i32>,
    ts: Seq<i32>,
)
    requires
        implied(terms, eqs, a, b),
        slots_link(terms, tt, c.vsig()),
        ls.len() == eqs.len(),
        forall|i: int|
            #![trigger ls[i]]
            0 <= i < ls.len() ==> ls[i] != i32::MIN && denotes_eq(
                c,
                tt,
                -(ls[i] as int),
                eqs[i].0,
                eqs[i].1,
            ),
        tail_ok(c, tt, terms, tail, a, b, ts),
    ensures
        valid_clause(c.sig(), c.lits(), clause_of(ls + ts)),
{
    let sig = c.sig();
    let lits = c.lits();
    let vsig = c.vsig();
    let full = ls + ts;
    let cl = clause_of(full);
    assert forall|i: int| #![trigger cl[i]] 0 <= i < cl.len() implies cl[i] != 0 && lits.contains_key(
        var_of(cl[i]),
    ) by {
        if i < ls.len() {
            assert(full[i] == ls[i]);
            assert(var_of(-(ls[i] as int)) == var_of(ls[i] as int));
        } else {
            assert(full[i] == ts[i - ls.len()]);
            match tail {
                Tail::Lit(l) => {
                    assert(var_of(-(l as int)) == var_of(l as int));
                },
                _ => {},
            }
        }
    }
    assert forall|I: Interp| #[trigger] wf_interp(sig, I) implies clause_sat(induced(sig.dt, I, lits), cl) by {
        let asg = induced(sig.dt, I, lits);
        if exists|i: int| 0 <= i < ls.len() && lit_true(asg, ls[i] as int) {
            let i = choose|i: int| 0 <= i < ls.len() && lit_true(asg, ls[i] as int);
            assert(full[i] == ls[i]);
            assert(cl[i] == ls[i] as int);
        } else {
            assert forall|i: int| #![trigger eqs[i]] 0 <= i < eqs.len() implies holds(
                sig.dt,
                I,
                eq_view(vsig, tt.eterm(eqs[i].0).unwrap(), tt.eterm(eqs[i].1).unwrap()),
            ) by {
                assert(denotes_eq(c, tt, -(ls[i] as int), eqs[i].0, eqs[i].1));
                assert(!lit_true(asg, ls[i] as int));
                assert(lit_true(asg, -(ls[i] as int)));
            }
            lemma_explanation_holds(terms, tt, vsig, eqs, a, b, sig.dt, I);
            let eq = eq_view(vsig, tt.eterm(a).unwrap(), tt.eterm(b).unwrap());
            assert(holds(sig.dt, I, eq));
            let n = ls.len() as int;
            match tail {
                Tail::Eq => {
                    assert(full[n] == ts[0]);
                    assert(lit_true(asg, cl[n]));
                },
                Tail::Lit(l) => {
                    assert(full[n] == ts[0]);
                    assert(!lit_true(asg, l as int));
                    assert(cl[n] == -(l as int));
                    assert(lit_true(asg, cl[n]));
                },
                Tail::Clash => {
                    assert(slot_matches(terms, tt, vsig, a));
                    assert(slot_matches(terms, tt, vsig, b));
                    assert(eview(tt, vsig, a) != eview(tt, vsig, b));
                    lemma_const_lits_differ(sig.dt, I, eview(tt, vsig, a), eview(tt, vsig, b));
                    assert(false);
                },
            }
        }
    }
}

/// `c` without repeated literals, keeping the first occurrence of each (the conflict shrinking
/// of `notify_assignment`).
fn dedup_lits(c: Vec<i32>) -> (r: Vec<i32>)
    ensures
        forall|i: int| #![trigger r@[i]] 0 <= i < r@.len() ==> c@.contains(r@[i]),
        forall|i: int| #![trigger c@[i]] 0 <= i < c@.len() ==> r@.contains(c@[i]),
{
    let mut r: Vec<i32> = Vec::new();
    let mut seen: DeterministicHashSet<i32> = DeterministicHashSet::default();
    let mut i: usize = 0;
    while i < c.len()
        invariant
            i <= c@.len(),
            forall|k: int| #![trigger r@[k]] 0 <= k < r@.len() ==> c@.contains(r@[k]),
            forall|k: int| #![trigger c@[k]] 0 <= k < i ==> r@.contains(c@[k]),
            forall|x: i32| #[trigger] seen@.contains(x) ==> r@.contains(x),
        decreases c@.len() - i,
    {
        let lit = c[i];
        let ghost r0 = r@;
        if !seen.contains(&lit) {
            r.push(lit);
            seen.insert(lit);
            proof {
                assert(r@[r@.len() - 1] == lit);
                assert forall|k: int| #![trigger r@[k]] 0 <= k < r@.len() implies c@.contains(r@[k]) by {
                    if k < r0.len() {
                        assert(r@[k] == r0[k]);
                    } else {
                        assert(c@[i as int] == lit);
                    }
                }
                assert forall|k: int| #![trigger c@[k]] 0 <= k < i + 1 implies r@.contains(c@[k]) by {
                    if k < i {
                        let j = choose|j: int| 0 <= j < r0.len() && r0[j] == c@[k];
                        assert(r@[j] == r0[j]);
                    } else {
                        assert(r@[r@.len() - 1] == c@[k]);
                    }
                }
                assert forall|x: i32| #[trigger] seen@.contains(x) implies r@.contains(x) by {
                    if x != lit {
                        let j = choose|j: int| 0 <= j < r0.len() && r0[j] == x;
                        assert(r@[j] == r0[j]);
                    } else {
                        assert(r@[r@.len() - 1] == x);
                    }
                }
            }
        } else {
            proof {
                assert(r@.contains(lit));
            }
        }
        i = i + 1;
    }
    r
}

/// A valid clause stays valid when its literals are rearranged or repeated: validity depends
/// only on which literals occur.
pub(crate) proof fn lemma_valid_same_lits(sig: Sig, lits: LitMap, c: Seq<i32>, d: Seq<i32>)
    requires
        valid_clause(sig, lits, clause_of(c)),
        forall|i: int| #![trigger d[i]] 0 <= i < d.len() ==> c.contains(d[i]),
        forall|i: int| #![trigger c[i]] 0 <= i < c.len() ==> d.contains(c[i]),
    ensures
        valid_clause(sig, lits, clause_of(d)),
{
    let cc = clause_of(c);
    let dc = clause_of(d);
    assert forall|i: int| #![trigger dc[i]] 0 <= i < dc.len() implies dc[i] != 0 && lits.contains_key(
        var_of(dc[i]),
    ) by {
        let j = choose|j: int| 0 <= j < c.len() && c[j] == d[i];
        assert(cc[j] == dc[i]);
    }
    assert forall|I: Interp| #[trigger] wf_interp(sig, I) implies clause_sat(induced(sig.dt, I, lits), dc) by {
        let asg = induced(sig.dt, I, lits);
        assert(clause_sat(asg, cc));
        let i = choose|i: int| 0 <= i < cc.len() && lit_true(asg, cc[i]);
        let j = choose|j: int| 0 <= j < d.len() && d[j] == c[i];
        assert(dc[j] == cc[i]);
    }
}

/// Clause `j` of the buffer `b` of proved clauses without hypotheses, without repeated
/// literals (the shrinking of `notify_assignment`), as a buffer of one proved clause.
pub(crate) fn dedup_proved(cache: &CNFCache, b: &ClauseBuf, j: usize) -> (r: ClauseBuf)
    requires
        cache.inv(),
        b.wf(),
        b.hyps() == Seq::<STerm>::empty(),
        b.sig() == cache.sig(),
        lits_extend(b.lits(), cache.lits()),
        j < b.view().len(),
        b.proved()[j as int],
    ensures
        r.wf(),
        r.tracks(cache),
        r.hyps() == Seq::<STerm>::empty(),
        r.view().len() == 1,
        r.proved()[0],
{
    let c = crate::verified::clause_buf::clone_clause(b.get(j));
    let ghost cl = clause_of(c@);
    proof {
        b.lemma_proved(j as int);
        sundance_spec::tseitin::lemma_entailed_extend(cache.sig(), Seq::empty(), b.lits(), cache.lits(), cl);
        reveal(models);
        assert(valid_clause(cache.sig(), cache.lits(), cl));
    }
    let d = dedup_lits(c);
    proof {
        lemma_valid_same_lits(cache.sig(), cache.lits(), c@, d@);
    }
    let mut buf = ClauseBuf::new(cache);
    buf.push_valid(cache, d);
    buf
}

/// The clause of an e-graph conflict, proved valid: the negated equations of the explanation
/// (`explanation_lits`), then the tail (`make_eq(a, b)`, `¬l`, or nothing), without repeated
/// literals.
///
/// Call-site obligations (unverified callers `process_assignment` and the Nelson–Oppen
/// probe in `CustomExternalPropagator::cb_check_found_model`): `slots_link` (S6) for the
/// slots the conflict was found in; `claims_ok` (S7) for the e-graph's claims; and that the ids
/// the conflict cites stand for terms of one sort (`pairs_ok`, and `pair_ok(a, b)` for an
/// equation tail), as for `explanation_lits`.
pub(crate) fn conflict_clause(ss: &mut SolverState, c: &EufConflict) -> (r: ClauseBuf)
    requires
        ss_cache(*old(ss)).inv(),
        ss_terms(*old(ss)).inv(),
        c.wf(),
        slots_link(c.slots(), ss_terms(*old(ss)), ss_cache(*old(ss)).vsig()),
        claims_ok(ss_cache(*old(ss)), ss_terms(*old(ss)), c.claims()),
        pairs_ok(*old(ss), c.eqs()),
        c.tail() is Eq ==> pair_ok(*old(ss), c.a(), c.b()),
    ensures
        ss_grows(*old(ss), *final(ss)),
        ss_terms(*old(ss)).grows_to(&ss_terms(*final(ss))),
        r.wf(),
        r.tracks(&ss_cache(*final(ss))),
        r.hyps() == Seq::<STerm>::empty(),
        r.view().len() == 1,
        r.proved()[0],
{
    let ghost s0 = *ss;
    let eqs = c.equalities();
    let mut lits = explanation_lits(ss, eqs.as_slice());
    let ghost s1 = *ss;
    let ghost ls = lits@;
    let (a, b) = c.disequality();
    match c.tail_ref() {
        Tail::Eq => {
            proof {
                ss_terms(s0).lemma_eterm_stable(&ss_terms(s1), a);
                ss_terms(s0).lemma_eterm_stable(&ss_terms(s1), b);
            }
            let l = make_eq(ss, a, b);
            proof {
                ss_cache(*ss).lemma_mapped_lit_ok(l as int);
            }
            lits.push(l);
        },
        Tail::Lit(l) => {
            proof {
                assert(c.claims().contains((*l, a, b)));
                assert(diseq_ok(ss_cache(s0), ss_terms(s0), *l, a, b));
            }
            lits.push(-*l);
        },
        Tail::Clash => {},
    }
    let ghost s2 = *ss;
    proof {
        let c0 = ss_cache(s0);
        let c1 = ss_cache(s1);
        let c2 = ss_cache(s2);
        let t0 = ss_terms(s0);
        let t1 = ss_terms(s1);
        let t2 = ss_terms(s2);
        let ts = lits@.skip(ls.len() as int);
        assert(lits@ =~= ls + ts);
        c1.lemma_grows_refl();
        t1.lemma_grows_refl();
        lemma_ss_grows_trans(s0, s1, s2);
        t0.lemma_grows_trans(&t1, &t2);
        assert(ss_grows(s1, s2));
        assert(t1.grows_to(&t2));
        assert forall|i: int| #![trigger ls[i]] 0 <= i < ls.len() implies ls[i] != i32::MIN && denotes_eq(
            c2,
            t2,
            -(ls[i] as int),
            eqs@[i].0,
            eqs@[i].1,
        ) by {
            lemma_denotes_eq_grow(c1, c2, t1, t2, -(ls[i] as int), eqs@[i].0, eqs@[i].1);
        }
        match c.tail() {
            Tail::Eq => {
                c2.lemma_grows_refl();
                lemma_denotes_eq_grow(c2, c2, t1, t2, ts[0] as int, a, b);
            },
            Tail::Lit(l) => {
                c0.lemma_grows_trans(&c1, &c2);
                lemma_diseq_ok_grow(c0, c2, t0, t2, l, a, b);
            },
            Tail::Clash => {},
        }
        assert(tail_ok(c2, t2, c.slots(), c.tail(), a, b, ts));
        lemma_slots_link_grow(c.slots(), t0, t2, c0.vsig());
        lemma_conflict_valid(c.slots(), c2, t2, eqs@, a, b, c.tail(), ls, ts);
    }
    let clause = dedup_lits(lits);
    proof {
        lemma_valid_same_lits(ss_cache(s2).sig(), ss_cache(s2).lits(), lits@, clause@);
    }
    let cache = ss_cache_ref(ss);
    let mut buf = ClauseBuf::new(cache);
    buf.push_valid(cache, clause);
    buf
}

} // verus!
