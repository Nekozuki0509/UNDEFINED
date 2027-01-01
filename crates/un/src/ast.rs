//! 構文木。書かれたものをそのまま表し、型や変数の解決はまだしない。

use crate::diag::Span;

#[derive(Clone, Debug)]
pub struct TyExpr {
    pub k: TyK,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TyK {
    /// `u64`、`String`、`Vec<T>` など
    Name(String, Vec<TyExpr>),
    /// `usize<1..=n>`。最後の値は `..=` かどうか
    Ranged(String, Box<Expr>, Box<Expr>, bool),
    /// `[T; n]` と `[T]`
    Arr(Box<TyExpr>, Option<Box<Expr>>),
    Ref(Box<TyExpr>, bool),
    Tup(Vec<TyExpr>),
    /// `read` の中だけで使う `usize - 1`
    Minus(Box<TyExpr>, Box<Expr>),
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub k: E,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StrPart {
    Lit(String),
    Expr(Expr),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    /// `+%` `-%` `*%`: あふれたら一周する
    WAdd,
    WSub,
    WMul,
    /// `+|`: 上限で止まる
    SAdd,
    /// `++`: 結合
    Cat,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

#[derive(Clone, Debug)]
pub enum E {
    Int(i128, Option<String>),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(Vec<StrPart>),
    Var(String),
    /// `u64::MAX`
    Path(String, String),
    Tup(Vec<Expr>),
    /// `[a, b]` と `Vec[a, b]`。名前が空なら固定長の配列
    List(String, Vec<Expr>),
    /// `[v; n]`
    Fill(Box<Expr>, Box<Expr>),
    /// `[|i| i * i; n]`
    FillFn(String, Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Ref(Box<Expr>, bool),
    Bin(Op, Box<Expr>, Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    /// `t.0`
    Field(Box<Expr>, usize),
    /// `v.len`
    Member(Box<Expr>, String),
    Method(Box<Expr>, String, Vec<TyExpr>, Vec<Expr>),
    /// `f(x)`、`Vec::new<T>()`。前が型の名前(無ければ空)
    Call(String, String, Vec<TyExpr>, Vec<Expr>),
    /// `if c |p| { .. } else { .. }`
    If(Box<Expr>, Option<Pat>, Block, Option<Box<Expr>>),
    /// `if { c => e, else => e }`
    Cond(Vec<(Expr, Expr)>, Option<Box<Expr>>),
    Match(Box<Expr>, Vec<Arm>),
    While(Box<Expr>, Option<Pat>, Block, Option<Box<Expr>>, Option<String>),
    For(Box<Expr>, Pat, Block, Option<String>),
    Loop(Block, Option<String>),
    Block(Block),
    /// `e else { .. }`
    Else(Box<Expr>, Block),
    /// `e as T`。最後が true なら、ビットをそのまま読み替える `as%`
    As(Box<Expr>, TyExpr, bool),
    Is(Box<Expr>, Pat),
    Range(Box<Expr>, Option<Box<Expr>>, bool),
    Break(Option<String>, Option<Box<Expr>>),
    Continue(Option<String>),
    Return(Option<Box<Expr>>),
}

#[derive(Clone, Debug)]
pub struct Arm {
    /// `None` は `else`
    pub pat: Option<Pat>,
    /// `if c =>` だけの腕は、`pat` が `Wild`
    pub guard: Option<Expr>,
    /// `else |x| =>`
    pub bind: Option<Pat>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Pat {
    pub k: P,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum P {
    Wild,
    /// 名前と、`mut` かどうか
    Bind(String, bool),
    Lit(Box<Expr>),
    Range(Box<Expr>, Box<Expr>, bool),
    Tup(Vec<Pat>),
    Some(Box<Pat>),
    None,
    Or(Vec<Pat>),
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    /// `;` の付かない最後の式
    pub last: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub k: S,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum S {
    Let(Pat, Option<TyExpr>, Option<Expr>),
    Assign(Expr, Option<Op>, Expr),
    /// 名前、`mut` かどうか、位置、型
    Read(Vec<(String, bool, Span, TyExpr)>, Option<Block>),
    Assert(Expr),
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    pub span: Span,
    /// 名前、`mut` かどうか、型
    pub params: Vec<(String, bool, TyExpr)>,
    pub ret: Option<TyExpr>,
    pub body: Block,
}

#[derive(Clone, Debug, Default)]
pub struct File {
    /// `@file allow(..)` で許可したもの
    pub allow: Vec<(String, Span)>,
    pub funcs: Vec<Func>,
}
