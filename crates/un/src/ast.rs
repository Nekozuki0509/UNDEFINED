//! 構文木。書かれたものをそのまま表し、型や変数の解決はまだしない。

use crate::diag::Span;
use std::rc::Rc;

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
    /// `u64 | String`
    Union(Vec<TyExpr>),
    /// 数の引数。`Matrix<2, 3>` の 2 と 3
    Num(Box<Expr>),
    /// `fn(u64) -> u64 fails E`
    Fn(Vec<TyExpr>, Box<TyExpr>, Option<Fails>),
    /// `dyn Animal`
    Dyn(Box<TyExpr>),
    /// `read` の中だけで使う `usize - 1`
    Minus(Box<TyExpr>, Box<Expr>),
}

/// 型の後ろに書く、失敗するときのエラー
/// `fails _ | DataLoss` なら、`any` が true で、`of` に DataLoss。`fails !` なら、どちらも無い
#[derive(Clone, Debug)]
pub struct Fails {
    pub any: bool,
    /// `@critical` か `@minor` が付いていれば、大事かどうか
    pub of: Vec<(Option<bool>, TyExpr)>,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub k: E,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StrPart {
    Lit(String),
    /// 式と、`{x:>8.2}` のような表示の指定
    Expr(Expr, Option<crate::builtin::Spec>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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
    /// `+|` `-|` `*|`: 上限や下限で止まる
    SAdd,
    SSub,
    SMul,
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
    /// `User { name, age: 20, ..v }`。1つ目は enum の名前(`.Vote { .. }` なら空)
    New(Option<String>, String, Vec<TyExpr>, Vec<(String, Span, Expr)>, Option<Box<Expr>>),
    /// `.Wolf` と `.Meter(1.5)`。enum の名前は、求められた型から決まる
    Dot(String, Vec<Expr>),
    /// `|x| x + 1`。最後が true なら `move`
    Closure(Vec<(Pat, Option<TyExpr>)>, Box<Expr>, bool),
    /// `make(3)(4)`、`(self.f)(x)`
    CallV(Box<Expr>, Vec<Expr>),
    /// 呼び出しの引数の中だけにある、`tls: true` と `...list`
    Named(String, Box<Expr>),
    Spread(Box<Expr>),
    /// `Map["a": 1]`
    MapLit(String, Vec<(Expr, Expr)>),
    /// `u64::MAX`
    Path(String, String),
    Tup(Vec<Expr>),
    /// `[a, b]` と `Vec[a, b]`。名前が空なら固定長の配列
    List(String, Vec<Expr>),
    /// `[v; n]`
    Fill(String, Box<Expr>, Box<Expr>),
    /// `[|i| i * i; n]`
    FillFn(String, String, Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Ref(Box<Expr>, bool),
    Bin(Op, Box<Expr>, Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    /// `t.0`
    Field(Box<Expr>, usize),
    /// `v.len`
    Member(Box<Expr>, String),
    /// メソッドの名前は `show` か `Show::show`
    Method(Box<Expr>, String, Vec<TyExpr>, Vec<Expr>),
    /// `f(x)`、`Vec::new<T>()`。前が型の名前(無ければ空)
    Call(String, String, Vec<TyExpr>, Vec<Expr>),
    /// `if c |p| { .. } else { .. }`
    If(Box<Expr>, Option<Pat>, Block, Option<Box<Expr>>),
    /// `if { c => e, else => e }`
    Cond(Vec<(Expr, Expr)>, Option<Box<Expr>>),
    Match(Box<Expr>, Vec<Arm>),
    /// `any => { .. }` の中の、対象の無い `match { .. }`。腕は、外の `match` に並べてある
    Rest,
    While(Box<Expr>, Option<Pat>, Block, Option<Box<Expr>>, Option<String>),
    For(Box<Expr>, Pat, Block, Option<String>),
    Loop(Block, Option<String>),
    Block(Block),
    /// `e else { .. }`
    Else(Box<Expr>, Block),
    /// `f() else match { NotFound e => .. }`。`else |e| { .. }` もこの形にする
    ElseMatch(Box<Expr>, Vec<Arm>),
    /// `e as T`。最後が true なら、ビットをそのまま読み替える `as%`
    As(Box<Expr>, TyExpr, bool),
    Is(Box<Expr>, Pat),
    Range(Box<Expr>, Option<Box<Expr>>, bool),
    Break(Option<String>, Option<Box<Expr>>),
    Continue(Option<String>),
    Return(Option<Box<Expr>>),
    /// `f()?`
    Try(Box<Expr>),
    /// `fail NoUser { id }`
    /// 後ろは、`@critical` か `@minor` を付けたときの、大事かどうか
    Fail(Box<Expr>, Option<bool>),
    /// `unreachable()`
    Unreachable,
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
    /// 入っている `any => { .. }` の共通処理。外側から順に
    pub any: Vec<Rc<Expr>>,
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
    /// 端を省くと、そちらは終わりが無い
    Range(Option<Box<Expr>>, Option<Box<Expr>>, bool),
    Tup(Vec<Pat>),
    /// `[a, .., z]`
    Row(Vec<Pat>),
    /// 組や配列の中の `..`
    Rest,
    /// `x @ 1..5`、`rest @ ..`
    At(String, bool, Box<Pat>),
    Some(Box<Pat>),
    None,
    /// `Werewolf w`、`u64 _`。型だけなら中は `Wild`
    Ty(TyExpr, Box<Pat>),
    /// `User { name, .. }`、`Length::Meter(x)`、`.Wolf`。1つ目は enum の名前(省いたら空)
    Con(Option<String>, String, PArgs),
    Or(Vec<Pat>),
}

impl Pat {
    /// 当てはまらないことがある形か。型を見ないとわからないものは `false`
    pub fn refutable(&self) -> bool {
        match &self.k {
            P::Wild | P::Bind(..) | P::Rest => false,
            P::Tup(v) => v.iter().any(Pat::refutable),
            P::At(_, _, p) => p.refutable(),
            _ => true,
        }
    }
    /// 配列のパターンを含むか
    pub fn has_row(&self) -> bool {
        match &self.k {
            P::Row(_) => true,
            P::Tup(v) | P::Or(v) | P::Con(_, _, PArgs::Tup(v)) => v.iter().any(Pat::has_row),
            P::Con(_, _, PArgs::Named(v, _)) => v.iter().any(|x| x.2.has_row()),
            P::At(_, _, p) | P::Some(p) => p.has_row(),
            _ => false,
        }
    }
    fn is_rest(&self) -> bool {
        matches!(&self.k, P::Rest) || matches!(&self.k, P::At(_, _, p) if matches!(p.k, P::Rest))
    }
    /// `(a, .., z)` を、長さ `n` に広げる
    pub fn spread(v: &[Pat], n: usize) -> Vec<Pat> {
        let Some((a, r, z)) = Pat::split(v) else { return v.to_vec() };
        let wild = Pat { k: P::Wild, span: r.span };
        a.iter().cloned().chain(std::iter::repeat_n(wild, n.saturating_sub(v.len() - 1))).chain(z.iter().cloned()).collect()
    }
    /// `..` の前と、`..` と、後ろ
    pub fn split(v: &[Pat]) -> Option<(&[Pat], &Pat, &[Pat])> {
        let k = v.iter().position(Pat::is_rest)?;
        Some((&v[..k], &v[k], &v[k + 1..]))
    }
}

#[derive(Clone, Debug)]
pub enum PArgs {
    Unit,
    Tup(Vec<Pat>),
    /// 最後の値は、`..` で残りを無視しているか
    Named(Vec<(String, Span, Pat)>, bool),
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
    Assert(Expr),
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    pub span: Span,
    pub tps: Vec<TParam>,
    /// 名前、`mut` かどうか、型
    pub params: Vec<(String, bool, TyExpr)>,
    /// 引数ごとの、名前の位置
    pub at: Vec<Span>,
    /// 引数ごとの既定値。並びは `params` と同じ
    pub defs: Vec<Option<Expr>>,
    /// 最後の引数が `xs: ...T` か。型は `Vec<T>` にしてある
    pub many: bool,
    /// `fn send { .. }` の何番目か。1つだけの関数なら `None`
    pub alt: Option<usize>,
    pub ret: Option<TyExpr>,
    pub fails: Option<Fails>,
    /// 本体の無い関数は、子や実装する側で書く
    pub body: Option<Block>,
    pub attrs: Attrs,
}

/// 型の引数。`T: Animal has Show + Ord`、`const n: usize`
#[derive(Clone, Debug)]
pub struct TParam {
    pub name: String,
    pub span: Span,
    /// 数の引数なら、その型
    pub num: Option<TyExpr>,
    pub sup: Option<TyExpr>,
    pub has: Vec<TraitRef>,
}

/// 宣言の前に付ける印。
#[derive(Clone, Debug, Default)]
pub struct Attrs {
    pub sealed: bool,
    pub final_: bool,
    pub override_: bool,
    pub pri: bool,
    /// `pub` か `sub`。パッケージの外からも呼べる
    pub open: bool,
    pub implicit: bool,
    /// 名前を書かないと受けられない error
    pub critical: bool,
    /// `@with("ユーザー {id} の保存")`。失敗したときに付ける説明
    pub with: Option<Expr>,
    /// `@try(|e| ..)`。全部の `?` に入れる処理
    pub hook: Option<Hook>,
    /// `@from(Account)` と `@into(Theirs)`。フィールドに付けたときは、相手のフィールドの名前
    pub from: Vec<(String, Span)>,
    pub into: Vec<(String, Span)>,
}

/// `@try(|e| ..)`。中が `e match { .. }` なら、その腕
#[derive(Clone, Debug)]
pub struct Hook {
    pub span: Span,
    pub arms: Vec<Arm>,
}

/// trait の名前と、型の引数
pub type TraitRef = (String, Span, Vec<TyExpr>);

#[derive(Clone, Debug)]
pub struct Const {
    pub name: String,
    pub span: Span,
    pub ty: TyExpr,
    /// trait の中では省ける
    pub val: Option<Expr>,
    pub attrs: Attrs,
}

#[derive(Clone, Debug)]
pub struct Field {
    pub name: String,
    pub span: Span,
    pub ty: TyExpr,
    pub default: Option<Expr>,
    pub attrs: Attrs,
}

#[derive(Clone, Debug)]
pub struct Variant {
    pub name: String,
    pub span: Span,
    pub fields: Vec<Field>,
    /// `{ .. }` で書いたか。`( .. )` なら名前は `0`、`1`
    pub named: bool,
}

/// `struct` と `enum`。
#[derive(Clone, Debug)]
pub struct TypeDecl {
    pub name: String,
    pub span: Span,
    pub is_enum: bool,
    /// `error` で宣言したもの
    pub is_error: bool,
    pub attrs: Attrs,
    pub tps: Vec<TParam>,
    pub parent: Option<TyExpr>,
    pub has: Vec<TraitRef>,
    pub fields: Vec<Field>,
    pub variants: Vec<Variant>,
    pub consts: Vec<Const>,
    pub funcs: Vec<Func>,
}

#[derive(Clone, Debug)]
pub struct TraitDecl {
    pub name: String,
    pub span: Span,
    pub tps: Vec<TParam>,
    pub consts: Vec<Const>,
    pub funcs: Vec<Func>,
}

/// `impl Show for Animal { .. }`
#[derive(Clone, Debug)]
pub struct Impl {
    pub tps: Vec<TParam>,
    pub tr: TraitRef,
    /// `@implicit` が付いているか
    pub implicit: bool,
    /// 型の名前と、その引数
    pub target: (String, Span, Vec<TyExpr>),
    pub consts: Vec<Const>,
    pub funcs: Vec<Func>,
}

/// `@suppress(unused)`。名前と、その位置と、効く範囲
#[derive(Clone, Debug)]
pub struct Suppress {
    pub name: String,
    pub span: Span,
    pub range: Span,
}
/// 使われているかを調べる、型や定数。名前、その位置、全体の範囲
pub type Item = (String, Span, Span);

#[derive(Clone, Debug, Default)]
pub struct File {
    pub sups: Vec<Suppress>,
    pub items: Vec<Item>,
    /// `@file allow(..)` で許可したもの
    pub allow: Vec<(String, Span)>,
    /// `@file critical(NetError)` なら true、`@file minor(..)` なら false
    pub marks: Vec<(bool, String, Span)>,
    /// `@file try(|e| ..)`。自分の `@try` が無い関数で使う
    pub hook: Option<Hook>,
    /// `@file prove_steps(10000)`
    pub steps: Option<usize>,
    pub funcs: Vec<Func>,
    pub types: Vec<TypeDecl>,
    pub traits: Vec<TraitDecl>,
    pub impls: Vec<Impl>,
    pub consts: Vec<Const>,
    /// `union Id = u64 | String;`
    pub unions: Vec<(String, Span, TyExpr)>,
}
