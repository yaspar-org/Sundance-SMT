// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Abstract syntax of the SMT-LIB fragment Sundance accepts.
//!
//! This is the *spec-level* view of a `yaspar_ir::ast::Term` after
//! let-elimination and `define-fun` inlining (both trusted). Annotations
//! (`:pattern`, `:named`, ...) are semantically irrelevant and are dropped by the
//! view.
//!
//! Symbols mirror yaspar-ir identifiers *structurally* (P1.3): a global
//! identifier is its symbol's characters plus its indices, for example
//! `(_ is Cons)` is `Id("is", [Sym("Cons")])`. A bound variable is its yaspar
//! `LocalId`. So distinct identifiers are distinct symbols by construction, and
//! no trusted encoding is needed. Sort qualifications (`(as nil L)`) are not
//! part of the symbol, which is sound only because parametric datatypes are
//! outside the verified fragment.

use vstd::prelude::*;

verus! {

/// An identifier index (yaspar `alg::Index`).
pub enum IndexV {
    Num(nat),
    Sym(Seq<char>),
    Hex(Seq<u8>, nat),
}

pub enum Sym {
    /// A global identifier (function, constant, constructor, selector, tester,
    /// or sort name): its symbol's characters and its indices.
    Id(Seq<char>, Seq<IndexV>),
    /// A variable bound by a quantifier, identified by its yaspar `LocalId`.
    Local(nat),
}

/// Sorts of the supported fragment. `Real`, bit-vectors, arrays, strings, ...
/// are rejected up front (`theory_check.rs`) and therefore have no counterpart.
/// Parametric sorts are assumed monomorphized by yaspar-ir.
pub enum Sort {
    Bool,
    Int,
    /// An uninterpreted sort introduced by `declare-sort`.
    Uninterp(Sym),
    /// A datatype introduced by `declare-datatype(s)`.
    Datatype(Sym),
}

/// Interpreted integer operators. SMT-LIB arities are kept: `+`, `*` and `-`
/// are n-ary (unary `-` is negation), `div`/`mod` are left-associative, and
/// the comparisons are chainable.
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Abs,
    Le,
    Lt,
    Ge,
    Gt,
}

pub enum Term {
    BoolLit(bool),
    IntLit(int),
    /// A variable bound by an enclosing quantifier (yaspar `Local`).
    Var(Sym),
    /// Application of a global symbol: an uninterpreted function or constant
    /// (including Skolem constants created during search), or a datatype
    /// constructor, selector, or tester. Which one is decided by the signature.
    App(Sym, Seq<Term>),
    Arith(ArithOp, Seq<Term>),
    Eq(Box<Term>, Box<Term>),
    Distinct(Seq<Term>),
    Not(Box<Term>),
    And(Seq<Term>),
    Or(Seq<Term>),
    Xor(Seq<Term>),
    /// `(=> h1 ... hn c)`
    Implies(Seq<Term>, Box<Term>),
    Ite(Box<Term>, Box<Term>, Box<Term>),
    Forall(Seq<(Sym, Sort)>, Box<Term>),
    Exists(Seq<(Sym, Sort)>, Box<Term>),
}

/// A constructor declaration: its symbol, plus one selector symbol and one sort
/// per field.
pub struct CtorDecl {
    pub name: Sym,
    pub tester: Sym,
    pub selectors: Seq<Sym>,
    pub fields: Seq<Sort>,
}

/// The role a datatype symbol plays. `ctor` / `field` are indices into the
/// datatype's constructor list / the constructor's field list.
pub enum DtFun {
    Ctor { dt: Sym, ctor: nat },
    Sel { dt: Sym, ctor: nat, field: nat },
    Test { dt: Sym, ctor: nat },
}

/// The datatype part of a signature. It is fixed for the whole run: search
/// never declares new datatypes.
pub struct DtSig {
    pub dts: Map<Sym, Seq<CtorDecl>>,
    pub funs: Map<Sym, DtFun>,
}

/// Declaration of an uninterpreted function symbol (arity 0 = constant).
pub struct FunDecl {
    pub args: Seq<Sort>,
    pub ret: Sort,
}

/// A signature. Only `funs` grows during search (Skolem symbols); `dt` and
/// `usorts` are fixed. Evaluation depends only on `dt`, so growing `funs`
/// never changes the meaning of an existing term.
pub struct Sig {
    pub dt: DtSig,
    pub usorts: Set<Sym>,
    pub funs: Map<Sym, FunDecl>,
}

/// `sig2` extends `sig1` with fresh uninterpreted symbols only.
pub open spec fn sig_extends(sig1: Sig, sig2: Sig) -> bool {
    &&& sig2.dt == sig1.dt
    &&& sig2.usorts == sig1.usorts
    &&& sig1.funs.submap_of(sig2.funs)
}

} // verus!
