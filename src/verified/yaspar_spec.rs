// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The yaspar-ir trust layer.
//!
//! Everything here is **trusted**: Verus takes these specifications on faith. Each item is
//! listed in `VERIFICATION_PLAN.md` ("Trusted assumptions"), and every change here must be
//! reviewed there too.
//!
//! Design:
//! * Hash-consed handles (`Term`, `Sort`, `Str`), the `Context`, `Substitution`, attributes,
//!   and match arms are **opaque** to Verus (dashu numbers too, in `dashu_spec`).
//! * The raw AST data types (`ATerm`, `Constant`, `Identifier`, `Index`,
//!   `QualifiedIdentifier`, `Local`, `VarBinding`, and the raw sort) are **transparent**, so
//!   verified code can `match` on them. Transparent specs add no trust: Verus checks them
//!   against the real definitions.
//! * `repr_of` is the only connection between a handle and its contents. The trusted wrappers
//!   below state, for each yaspar call that verified code uses, how its result relates to
//!   `repr_of`.
//! * The semantic view (`view`, to `sundance_spec::syntax::Term`) will be an *untrusted*,
//!   open spec function over `repr_of`, written in verified code.
//!
//! The wrappers are `#[inline(always)]` one-liners around the yaspar call, so they have no
//! run-time cost.

// `UBig` and its value `ubig_val` (T-D1) live in the dashu trust layer.
#[cfg(verus_only)]
use crate::verified::dashu_spec::ubig_val;
#[cfg(verus_only)]
use crate::verified::view::qid_arith;
use dashu::integer::UBig;
use sundance_spec::syntax::{ArithOp, Sig};
use vstd::prelude::*;
use yaspar_ir::ast::Sort as YSort;
use yaspar_ir::ast::alg;
use yaspar_ir::ast::{
    Context, FetchSort, FreshVar, ObjectAllocatorExt, QualifiedIdentifier, Repr, Str, Substitute,
    Substitution, Term, TermAllocator,
};
use yaspar_ir::ast::{RSort, RTerm};

verus! {

// ---------------------------------------------------------------------------
// Type specifications
// ---------------------------------------------------------------------------

/// Hash-consed handle (`Term`, `Sort`, `Str`): opaque.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExHConsed<T>(hashconsing::HConsed<T>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExContext(Context);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRTerm(RTerm);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRSort(RSort);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSubstitution(Substitution);

/// Constants are opaque (a transparent spec would pull in dashu's float types); they are read
/// through `const_view` (T-Y1).
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(Str)]
pub struct ExConstant<Str>(alg::Constant<Str>);

#[verifier::external_type_specification]
#[verifier::reject_recursive_types(Str)]
pub struct ExIndex<Str>(alg::Index<Str>);

#[verifier::external_type_specification]
#[verifier::reject_recursive_types(Str)]
pub struct ExIdentifier<Str>(alg::Identifier<Str>);

#[verifier::external_type_specification]
#[verifier::reject_recursive_types(Str)]
#[verifier::reject_recursive_types(So)]
pub struct ExQualifiedIdentifier<Str, So>(alg::QualifiedIdentifier<Str, So>);

#[verifier::external_type_specification]
#[verifier::reject_recursive_types(Str)]
#[verifier::reject_recursive_types(So)]
pub struct ExLocal<Str, So>(alg::Local<Str, So>);

#[verifier::external_type_specification]
#[verifier::reject_recursive_types(Str)]
#[verifier::reject_recursive_types(T)]
pub struct ExVarBinding<Str, T>(alg::VarBinding<Str, T>);

/// The raw sort `(Identifier, parameters)`.
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(Str)]
#[verifier::reject_recursive_types(So)]
pub struct ExRawSort<Str, So>(alg::Sort<Str, So>);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(Str)]
#[verifier::reject_recursive_types(T)]
pub struct ExPatternArm<Str, T>(alg::PatternArm<Str, T>);

/// A constructor declaration (name and selector bindings): transparent.
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(Str)]
#[verifier::reject_recursive_types(So)]
pub struct ExConstructorDec<Str, So>(alg::ConstructorDec<Str, So>);

/// A datatype declaration (sort parameters and constructors): transparent.
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(Str)]
#[verifier::reject_recursive_types(So)]
pub struct ExDatatypeDec<Str, So>(alg::DatatypeDec<Str, So>);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(Str)]
#[verifier::reject_recursive_types(T)]
pub struct ExAttribute<Str, T>(alg::Attribute<Str, T>);

/// The raw term enum: transparent, so verified code can match on it.
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(Str)]
#[verifier::reject_recursive_types(So)]
#[verifier::reject_recursive_types(T)]
pub struct ExATerm<Str, So, T>(alg::Term<Str, So, T>);

/// yaspar-ir's `ATerm`, at the concrete instance Sundance uses.
pub type ATerm = alg::Term<Str, YSort, Term>;

/// yaspar-ir's raw sort, at the concrete instance Sundance uses.
pub type ASort = alg::Sort<Str, YSort>;

// ---------------------------------------------------------------------------
// Trusted specifications
// ---------------------------------------------------------------------------

/// TRUSTED (T-Y1): the contents of a hash-consed term handle.
pub uninterp spec fn repr_of(t: Term) -> ATerm;

/// TRUSTED (T-Y1): the contents of a hash-consed sort handle.
pub uninterp spec fn sort_repr_of(s: YSort) -> ASort;

/// TRUSTED (T-Y1): the characters of an interned string.
pub uninterp spec fn str_chars(s: Str) -> Seq<char>;

/// What the view needs to know about a constant.
pub enum ConstView {
    Numeral(nat),
    Bool(bool),
    /// Decimal, string, binary, or hexadecimal: outside the fragment.
    Other,
}

/// TRUSTED (T-Y1): `Constant::Numeral(n)` is `Numeral(ubig_val(n))`, `Constant::Bool(b)` is
/// `Bool(b)`, and every other constant is `Other`.
pub uninterp spec fn const_view(c: alg::Constant<Str>) -> ConstView;

/// TRUSTED (T-Y4): the hash-consing uid of a term handle.
pub uninterp spec fn uid_of(t: Term) -> u64;

/// TRUSTED (T-Y4): within Sundance's single arena, a uid identifies its term.
pub broadcast axiom fn axiom_uid_injective(a: Term, b: Term)
    ensures
        #[trigger] uid_of(a) == #[trigger] uid_of(b) ==> a == b;

/// TRUSTED (T-Y4): hash-consing: equal contents means the same handle.
pub broadcast axiom fn axiom_repr_injective(a: Term, b: Term)
    ensures
        #[trigger] repr_of(a) == #[trigger] repr_of(b) ==> a == b;

/// The immediate subterms of a term (only the cases the view descends into).
pub open spec fn children(a: ATerm) -> Seq<Term> {
    match a {
        ATerm::App(_, args, _) => args@,
        ATerm::Eq(x, y) => seq![x, y],
        ATerm::Distinct(ts) => ts@,
        ATerm::And(ts) => ts@,
        ATerm::Or(ts) => ts@,
        ATerm::Xor(ts) => ts@,
        ATerm::Implies(ts, c) => ts@.push(c),
        ATerm::Not(x) => seq![x],
        ATerm::Ite(c, x, y) => seq![c, x, y],
        ATerm::Exists(_, body) => seq![body],
        ATerm::Forall(_, body) => seq![body],
        ATerm::Annotated(x, _) => seq![x],
        _ => seq![],
    }
}

/// TRUSTED (T-Y5): a measure that decreases from a term to its subterms (terms are finite
/// DAGs). Used to define `view` recursively over opaque handles.
pub uninterp spec fn depth(t: Term) -> nat;

pub broadcast axiom fn axiom_depth(t: Term, i: int)
    ensures
        0 <= i < children(repr_of(t)).len() ==> depth(#[trigger] children(repr_of(t))[i]) < depth(
            t,
        );

/// TRUSTED (T-Y6): the signature the `Context` declares: declared sorts, datatypes (with their
/// constructors, selectors, and testers `(_ is C)`), and declared functions and constants.
/// Theory symbols (`+`, `str.len`, ...) are *not* in it. Skolem constants are not declared in
/// the `Context` either; the ghost signature tracks them.
pub uninterp spec fn ctx_sig(ctx: Context) -> Sig;

/// TRUSTED (T-Y4, the signature anchor): the signature of the run's one `Context`.
/// `CNFCache::new_for(ctx)` and `Glue::new(ctx, ..)` require `ctx_sig(ctx) == input_sig()`; every
/// `Context` that reaches them in one run has the same `ctx_sig`, which this constant stands for.
/// Every signature a `SigAnchor` carries is this one extended by Skolem constants.
pub uninterp spec fn input_sig() -> Sig;

/// TRUSTED (T-Y9): the strings interned in the `Context`'s arena. It only grows.
pub uninterp spec fn interned(ctx: Context) -> Set<Seq<char>>;

/// Allocation does not change the declared signature or the interned strings.
pub open spec fn ctx_frame(old_ctx: Context, new_ctx: Context) -> bool {
    &&& ctx_sig(new_ctx) == ctx_sig(old_ctx)
    &&& interned(new_ctx) == interned(old_ctx)
}

/// TRUSTED (T-Y2): `Term::repr` returns the handle's contents.
#[verifier::external_body]
#[inline(always)]
pub fn term_repr(t: &Term) -> (r: &ATerm)
    ensures
        *r == repr_of(*t),
{
    t.repr()
}

/// TRUSTED (T-Y3): allocating a term returns a handle whose contents are the allocated
/// term. `Context::and` is `allocate_term(Term::And(ts))` (yaspar `allocator/mod.rs`,
/// `gen_ctors!`); hash-consing may return an existing handle, but one with equal contents.
#[verifier::external_body]
#[inline(always)]
pub fn mk_and(ctx: &mut Context, ts: Vec<Term>) -> (r: Term)
    ensures
        repr_of(r) == ATerm::And(ts),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.allocate_term(alg::Term::And(ts))
}

/// TRUSTED (T-Y3), as for `mk_and`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_or(ctx: &mut Context, ts: Vec<Term>) -> (r: Term)
    ensures
        repr_of(r) == ATerm::Or(ts),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.allocate_term(alg::Term::Or(ts))
}

/// TRUSTED (T-Y3), as for `mk_and`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_not(ctx: &mut Context, t: Term) -> (r: Term)
    ensures
        repr_of(r) == ATerm::Not(t),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.allocate_term(alg::Term::Not(t))
}

/// TRUSTED (T-Y2): `Term::repr` for sorts.
#[verifier::external_body]
#[inline(always)]
pub fn sort_repr(s: &YSort) -> (r: &ASort)
    ensures
        *r == sort_repr_of(*s),
{
    s.repr()
}

/// TRUSTED (T-Y4): `Term::uid`.
#[verifier::external_body]
#[inline(always)]
pub fn term_uid(t: &Term) -> (r: u64)
    ensures
        r == uid_of(*t),
{
    t.uid()
}

/// TRUSTED (T-Y4): cloning a handle gives the same handle (`HConsed` is a reference-counted
/// pointer).
#[verifier::external_body]
#[inline(always)]
pub fn term_clone(t: &Term) -> (r: Term)
    ensures
        r == *t,
{
    t.clone()
}

/// TRUSTED (T-Y3), as for `mk_and`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_eq(ctx: &mut Context, a: Term, b: Term) -> (r: Term)
    ensures
        repr_of(r) == ATerm::Eq(a, b),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.allocate_term(alg::Term::Eq(a, b))
}

/// TRUSTED (T-Y3), as for `mk_and`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_ite(ctx: &mut Context, c: Term, a: Term, b: Term) -> (r: Term)
    ensures
        repr_of(r) == ATerm::Ite(c, a, b),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.allocate_term(alg::Term::Ite(c, a, b))
}

/// TRUSTED (T-Y3), as for `mk_and`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_app(
    ctx: &mut Context,
    f: QualifiedIdentifier,
    args: Vec<Term>,
    sort: Option<YSort>,
) -> (r: Term)
    ensures
        repr_of(r) == ATerm::App(f, args, sort),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.allocate_term(alg::Term::App(f, args, sort))
}

/// TRUSTED (T-Y3), as for `mk_and`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_global(ctx: &mut Context, f: QualifiedIdentifier, sort: Option<YSort>) -> (r: Term)
    ensures
        repr_of(r) == ATerm::Global(f, sort),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.allocate_term(alg::Term::Global(f, sort))
}

/// TRUSTED (T-Y3): `Context::bool` (`get_true` / `get_false`) allocates `Constant(Bool(b))`
/// with the `Bool` sort.
#[verifier::external_body]
#[inline(always)]
pub fn mk_bool(ctx: &mut Context, b: bool) -> (r: Term)
    ensures
        repr_of(r) matches ATerm::Constant(c, _) && const_view(c) == ConstView::Bool(b),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.bool(b)
}

/// TRUSTED (T-Y7): `get_sort` returns the sort the typechecker assigned, which is the sort of
/// the term's view. Stated only for closed, well-sorted terms in the fragment: for a term
/// outside it (a `match`, a decimal), the view is a placeholder whose sort need not match, so
/// the condition is what keeps this consistent. (The condition is part of the postcondition
/// rather than a precondition, so that verified code may call `get_sort` on any term, as the
/// NNF does, and use the result only where the condition is known.)
///
/// The claim is made against any signature `sig` that extends the declared one by symbols that
/// are not datatype symbols -- in practice the Skolem constants, which are not declared in the
/// `Context`. That is sound because `get_sort` is a structural computation: a `Global` or `App`
/// node carries its sort annotation, and a declared symbol is looked up in the `Context`;
/// neither reading depends on the extra symbols, and `sort_view` reads only the datatype part
/// of the signature, which the extension leaves unchanged.
#[verifier::external_body]
#[inline(always)]
pub fn term_sort(ctx: &mut Context, t: &Term, sig: Ghost<Sig>) -> (r: YSort)
    requires
        sundance_spec::syntax::sig_extends(ctx_sig(*old(ctx)), sig@),
    ensures
        crate::verified::view::in_fragment(*t) && sundance_spec::typing::sort_of(
            sig@,
            Map::empty(),
            crate::verified::view::view(sig@, *t),
        ) is Some ==> sundance_spec::typing::sort_of(
            sig@,
            Map::empty(),
            crate::verified::view::view(sig@, *t),
        ) == Some(crate::verified::view::sort_view(sig@, r)),
        ctx_frame(*old(ctx), *final(ctx)),
{
    let _ = sig;
    t.get_sort(ctx)
}

/// TRUSTED (T-Y4): cloning an interned string handle gives the same handle (`HConsed` is a
/// reference-counted pointer).
#[verifier::external_body]
#[inline(always)]
pub fn str_clone(s: &Str) -> (r: Str)
    ensures
        r == *s,
{
    s.clone()
}

/// TRUSTED (T-Y4): equal string handles are the same string (`HConsed` equality compares the
/// uids, and one arena gives equal strings one handle).
#[verifier::external_body]
#[inline(always)]
pub fn str_eq(a: &Str, b: &Str) -> (r: bool)
    ensures
        r ==> *a == *b,
{
    a == b
}

/// TRUSTED (T-Y3, T-Y9): the symbol `is` (the head of a tester `(_ is C)`). Interning it may add
/// the string, so the interned strings only grow.
#[verifier::external_body]
#[inline(always)]
pub fn mk_is_symbol(ctx: &mut Context) -> (r: Str)
    ensures
        str_chars(r) == seq!['i', 's'],
        ctx_sig(*final(ctx)) == ctx_sig(*old(ctx)),
        interned(*old(ctx)).subset_of(interned(*final(ctx))),
{
    use yaspar_ir::ast::StrAllocator;
    ctx.allocate_symbol("is")
}

/// The view of a substitution: `LocalId` -> term.
pub uninterp spec fn subst_map(s: Substitution) -> Map<nat, Term>;

/// TRUSTED (T-Y10): `Term::subst` replaces free locals in `subst_map(s)` and renames every
/// bound variable to a fresh one, i.e. it computes `sundance_spec::subst::subst` for some
/// renaming `rho` satisfying `rename_ok`. Stated only when the substituted terms are closed
/// (Sundance substitutes ground terms), which is when yaspar's renaming makes this hold.
/// Substitution also stays in the fragment: it replaces locals by the substituted terms and
/// rebuilds every other node with the same constructor (binders keep their sorts), so if `t`
/// and the substituted terms are in the fragment, so is the result.
#[verifier::external_body]
#[inline(always)]
pub fn term_subst(ctx: &mut Context, t: &Term, s: &Substitution) -> (r: Term)
    requires
        forall|x: nat| #![trigger subst_map(*s)[x]]
            subst_map(*s).contains_key(x) ==> sundance_spec::subst::closed(
                crate::verified::view::view(ctx_sig(*old(ctx)), subst_map(*s)[x]),
            ),
    ensures
        ctx_frame(*old(ctx), *final(ctx)),
        exists|rho: Map<sundance_spec::syntax::Sym, sundance_spec::syntax::Sym>|
            #[trigger] crate::verified::view::subst_result(ctx_sig(*final(ctx)), *t, *s, r, rho),
        crate::verified::view::in_fragment(*t) && (forall|x: nat| #![trigger subst_map(*s)[x]]
            subst_map(*s).contains_key(x) ==> crate::verified::view::in_fragment(subst_map(*s)[x]))
            ==> crate::verified::view::in_fragment(r),
{
    t.subst(s, ctx)
}

/// TRUSTED (T-Y3), as for `mk_and`: a Skolem constant is `Context::global` of the unindexed,
/// unqualified name `name`, annotated with `sort`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_skolem_const(ctx: &mut Context, name: Str, sort: YSort) -> (r: Term)
    ensures
        repr_of(r) matches ATerm::Global(f, _) && f.0.indices@.len() == 0 && str_chars(f.0.symbol)
            == str_chars(name),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.allocate_term(alg::Term::Global(QualifiedIdentifier::simple(name), Some(sort)))
}

/// TRUSTED (T-Y10): `Substitution::empty` maps nothing.
#[verifier::external_body]
#[inline(always)]
pub fn subst_empty() -> (r: Substitution)
    ensures
        subst_map(r) == Map::<nat, Term>::empty(),
{
    Substitution::empty()
}

/// TRUSTED (T-Y10): `Substitution::push` adds one binding, keyed on the bound variable's
/// `LocalId` (`Substitution` is a `HashMap<LocalId, Term>`, and `Local::from(VarBinding)` keeps
/// the id). Pushing the same id twice overwrites, which `insert` also does.
#[verifier::external_body]
#[inline(always)]
pub fn subst_push(s: &mut Substitution, vb: &alg::VarBinding<Str, YSort>, t: Term)
    ensures
        subst_map(*final(s)) == subst_map(*old(s)).insert(vb.1 as nat, t),
{
    s.push(vb.clone().into(), t)
}

/// TRUSTED (T-Y9): `fresh_var` returns a string that was not interned, and interns it
/// (yaspar `raw/instance.rs`: it loops until `!self.string.contains(candidate)`).
#[verifier::external_body]
#[inline(always)]
pub fn fresh_var(ctx: &mut Context, prefix: &str) -> (r: Str)
    ensures
        !interned(*old(ctx)).contains(str_chars(r)),
        interned(*final(ctx)) == interned(*old(ctx)).insert(str_chars(r)),
        ctx_sig(*final(ctx)) == ctx_sig(*old(ctx)),
{
    ctx.fresh_var(prefix)
}

// ---------------------------------------------------------------------------
// The front end (NNF, Tseitin, side constraints)
// ---------------------------------------------------------------------------

/// TRUSTED (T-Y3), as for `mk_and`: `Context::implies`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_implies(ctx: &mut Context, ts: Vec<Term>, c: Term) -> (r: Term)
    ensures
        repr_of(r) == ATerm::Implies(ts, c),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.allocate_term(alg::Term::Implies(ts, c))
}

/// The characters of the unindexed sort name `Bool`.
pub open spec fn is_bool_sort_repr(s: YSort) -> bool {
    &&& sort_repr_of(s).0.indices@.len() == 0
    &&& str_chars(sort_repr_of(s).0.symbol) == seq!['B', 'o', 'o', 'l']
}

/// TRUSTED (T-Y3): `Context::bool_sort` is the sort `Bool` (`simple_sort("Bool")`). Interning
/// `"Bool"` adds nothing: the `Context` interns the core theory's names when it is created.
#[verifier::external_body]
#[inline(always)]
pub fn mk_bool_sort(ctx: &mut Context) -> (r: YSort)
    ensures
        is_bool_sort_repr(r),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.bool_sort()
}

/// The characters of the unindexed sort name `Int`.
pub open spec fn is_int_sort_repr(s: YSort) -> bool {
    &&& sort_repr_of(s).0.indices@.len() == 0
    &&& str_chars(sort_repr_of(s).0.symbol) == seq!['I', 'n', 't']
}

/// TRUSTED (T-Y3): `Context::int_sort` is the sort `Int` (`simple_sort("Int")`). Interning
/// `"Int"` adds nothing: yaspar interns the `Ints` theory's names when the logic is set
/// (`extend_theory_ints`, for a logic with `Ints`, including the default `ALL`), and verified
/// code builds `Int` sorts and operators only once there are `Int` terms (an `abs` application,
/// or a trichotomy pair of the arithmetic model), so only in such a logic: without `Ints`,
/// `theory_check::reject_reserved_names` rejects a sort named `Int`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_int_sort(ctx: &mut Context) -> (r: YSort)
    ensures
        is_int_sort_repr(r),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.int_sort()
}

/// TRUSTED (T-Y4): equal sort handles are the same sort (`HConsed` equality).
#[verifier::external_body]
#[inline(always)]
pub fn sort_eq(a: &YSort, b: &YSort) -> (r: bool)
    ensures
        r ==> *a == *b,
{
    a == b
}

/// TRUSTED (T-Y4): cloning a sort handle gives the same handle.
#[verifier::external_body]
#[inline(always)]
pub fn sort_clone(s: &YSort) -> (r: YSort)
    ensures
        r == *s,
{
    s.clone()
}

/// TRUSTED (T-Y4): cloning a qualified identifier gives an equal one (its parts are
/// hash-consed handles and a vector of indices).
#[verifier::external_body]
#[inline(always)]
pub fn qid_clone(f: &QualifiedIdentifier) -> (r: QualifiedIdentifier)
    ensures
        r == *f,
{
    f.clone()
}

/// TRUSTED (T-Y1): reading a constant: `Constant::Bool(b)` is `Some(b)`.
#[verifier::external_body]
#[inline(always)]
pub fn const_bool(c: &alg::Constant<Str>) -> (r: Option<bool>)
    ensures
        r matches Some(b) ==> const_view(*c) == ConstView::Bool(b),
{
    if let alg::Constant::Bool(b) = c {
        Some(*b)
    } else {
        None
    }
}

/// TRUSTED (T-Y1): reading a constant: `Constant::Numeral(n)` is `Some(n)`.
#[verifier::external_body]
#[inline(always)]
pub fn const_numeral(c: &alg::Constant<Str>) -> (r: Option<&UBig>)
    ensures
        match r {
            Some(n) => const_view(*c) == ConstView::Numeral(ubig_val(*n)),
            None => !(const_view(*c) is Numeral),
        },
{
    if let alg::Constant::Numeral(n) = c {
        Some(n)
    } else {
        None
    }
}

/// TRUSTED (T-Y1): the interpreted `Int` operator an identifier names, if any: an unindexed
/// `+`, `-`, `*`, `div`, `mod`, `abs`, `<=`, `<`, `>=` or `>` (`qid_arith`, the operators that
/// `view` recognises by name).
#[verifier::external_body]
#[inline(always)]
pub fn qid_arith_op(f: &QualifiedIdentifier) -> (r: Option<ArithOp>)
    ensures
        r == qid_arith(*f),
{
    if !f.0.indices.is_empty() {
        return None;
    }
    match f.0.symbol.as_str() {
        "+" => Some(ArithOp::Add),
        "-" => Some(ArithOp::Sub),
        "*" => Some(ArithOp::Mul),
        "div" => Some(ArithOp::Div),
        "mod" => Some(ArithOp::Mod),
        "abs" => Some(ArithOp::Abs),
        "<=" => Some(ArithOp::Le),
        "<" => Some(ArithOp::Lt),
        ">=" => Some(ArithOp::Ge),
        ">" => Some(ArithOp::Gt),
        _ => None,
    }
}

/// `f` is one of the unindexed comparison symbols `<=`, `<`, `>=`, `>`.
pub open spec fn qid_is_cmp(f: QualifiedIdentifier) -> bool {
    &&& f.0.indices@.len() == 0
    &&& {
        let n = str_chars(f.0.symbol);
        n == seq!['<', '='] || n == seq!['<'] || n == seq!['>', '='] || n == seq!['>']
    }
}

/// TRUSTED (T-Y1): yaspar's `get_kind` returns `Lt`, `Le`, `Gt` or `Ge` only for the unindexed
/// symbols `<`, `<=`, `>`, `>=` (`raw/alg.rs`, `Identifier::get_kind`).
#[verifier::external_body]
#[inline(always)]
pub fn qid_cmp(f: &QualifiedIdentifier) -> (r: bool)
    ensures
        r ==> qid_is_cmp(*f),
{
    use yaspar_ir::ast::IdentifierKind;
    use yaspar_ir::ast::alg::CheckIdentifier;
    matches!(
        f.get_kind(),
        Some(IdentifierKind::Lt | IdentifierKind::Le | IdentifierKind::Gt | IdentifierKind::Ge)
    )
}

/// TRUSTED (T-Y1): the identifier is the unindexed symbol `abs`.
#[verifier::external_body]
#[inline(always)]
pub fn qid_is_abs(f: &QualifiedIdentifier) -> (r: bool)
    ensures
        r ==> f.0.indices@.len() == 0 && str_chars(f.0.symbol) == seq!['a', 'b', 's'],
{
    f.id_str().get() == "abs" && f.0.indices.is_empty()
}

/// TRUSTED (T-Y3): the numeral `0` (with the given sort annotation).
#[verifier::external_body]
#[inline(always)]
pub fn mk_zero(ctx: &mut Context, s: YSort) -> (r: Term)
    ensures
        repr_of(r) matches ATerm::Constant(c, _) && const_view(c) == ConstView::Numeral(0),
        ctx_frame(*old(ctx), *final(ctx)),
{
    ctx.constant(alg::Constant::Numeral(UBig::ZERO), Some(s))
}

/// TRUSTED (T-Y3, T-Y9): the unindexed, unqualified identifier `>=`. Interning `">="` adds
/// nothing, as for `mk_int_sort`: the logic has the `Ints` theory, whose names yaspar interns
/// when the logic is set.
#[verifier::external_body]
#[inline(always)]
pub fn mk_qid_ge(ctx: &mut Context) -> (r: QualifiedIdentifier)
    ensures
        r.0.indices@.len() == 0,
        str_chars(r.0.symbol) == seq!['>', '='],
        ctx_frame(*old(ctx), *final(ctx)),
{
    use yaspar_ir::ast::StrAllocator;
    QualifiedIdentifier::simple(ctx.allocate_symbol(">="))
}

/// TRUSTED (T-Y3, T-Y9), as for `mk_qid_ge`: the identifier `<`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_qid_lt(ctx: &mut Context) -> (r: QualifiedIdentifier)
    ensures
        r.0.indices@.len() == 0,
        str_chars(r.0.symbol) == seq!['<'],
        ctx_frame(*old(ctx), *final(ctx)),
{
    use yaspar_ir::ast::StrAllocator;
    QualifiedIdentifier::simple(ctx.allocate_symbol("<"))
}

/// TRUSTED (T-Y3, T-Y9), as for `mk_qid_ge`: the identifier `>`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_qid_gt(ctx: &mut Context) -> (r: QualifiedIdentifier)
    ensures
        r.0.indices@.len() == 0,
        str_chars(r.0.symbol) == seq!['>'],
        ctx_frame(*old(ctx), *final(ctx)),
{
    use yaspar_ir::ast::StrAllocator;
    QualifiedIdentifier::simple(ctx.allocate_symbol(">"))
}

/// TRUSTED (T-Y3, T-Y9), as for `mk_qid_ge`: the identifier `-`.
#[verifier::external_body]
#[inline(always)]
pub fn mk_qid_minus(ctx: &mut Context) -> (r: QualifiedIdentifier)
    ensures
        r.0.indices@.len() == 0,
        str_chars(r.0.symbol) == seq!['-'],
        ctx_frame(*old(ctx), *final(ctx)),
{
    use yaspar_ir::ast::StrAllocator;
    QualifiedIdentifier::simple(ctx.allocate_symbol("-"))
}

} // verus!
