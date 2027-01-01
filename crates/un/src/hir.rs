//! 型の検査が終わった後の木。変数は番号になり、暗黙の変換は全部書き出してある。
//! 実行部分はこれだけを見ればよく、型のことはほとんど知らなくてよい。

use crate::ast::Op;
use crate::diag::Span;
use crate::run::Value;
use std::collections::HashMap;
use std::rc::Rc;

/// 検査が終わってから決まる型への参照。`Program::ints` などの番号。
pub type TyId = usize;

#[derive(Debug)]
pub enum H {
    Const(Value),
    /// 場所から読む(複製か借用)
    Read(Place),
    /// 変数から移動する。複製できる型だったときは、ただ読む
    Take(usize, TyId, Span),
    /// `&mut` の参照を作る
    RefMut(Place),
    Len(Place),
    Bin(Op, Box<H>, Box<H>, Span),
    /// 一周する計算(`+%` など)と、上限で止まる `+|`
    Wrap(Op, Box<H>, Box<H>, TyId),
    /// ビットの結合。最後は右側の型
    BitCat(Box<H>, Box<H>, TyId),
    BitNot(Box<H>, TyId),
    Not(Box<H>),
    Neg(Box<H>),
    /// 型に収まるかを調べる
    Fit(Box<H>, TyId, Span),
    /// `usize<1..=n>` の範囲に入るかを調べる
    InRange(Box<H>, Box<H>, Box<H>, bool, Span),
    /// 型の幅に切り詰めて、ビットを読み替える (`as%`)
    Reinterpret(Box<H>, TyId, Span),
    /// 配列の長さが合うかを調べる。`[[T; 2]; 3]` なら `[3, 2]`
    HasLen(Box<H>, Vec<H>, Span),
    ToF(Box<H>),
    /// 小数を整数に切り捨てる
    ToInt(Box<H>, Span),
    Some(Box<H>),
    /// `Option` の中身を取り出す。無ければ失敗
    Unwrap(Box<H>, Span),
    /// 中で失敗したら、代わりを使う
    Else(Box<H>, Box<H>),
    Tup(Vec<H>),
    /// 値を作る。フィールドの番号と値を、書いた順に並べる
    /// 1つ目は `Program::objs` の番号
    Obj(usize, Vec<(usize, H)>),
    /// 実行時の型を見て、呼ぶ関数を選ぶ。1つ目はメソッドの番号
    Virt(usize, Vec<H>, Span),
    /// union の中身を取り出す。違う型なら失敗
    Case(Box<H>, usize, Span),
    /// 子の型として見る。違えば失敗。最後は型の名前
    Down(Box<H>, Vec<usize>, Span, String),
    /// `filter(|x| ..)` など
    Hof(F, Box<H>, PatH, Box<H>, Span),
    /// `fold(0, |a, x| ..)`
    Fold(Box<H>, Box<H>, PatH, PatH, Box<H>, Span),
    /// `sort_by_key(|x| ..)`
    SortKey(Place, PatH, Box<H>),
    List(Vec<H>),
    Fill(Box<H>, Box<H>, Span),
    FillFn(usize, Box<H>, Box<H>, Span),
    Range(Box<H>, Option<Box<H>>, bool),
    Fmt(Vec<H>),
    Method(M, Vec<H>, Span),
    /// 最初の場所を書き換えるメソッド
    MutMethod(M, Place, Vec<H>, Span),
    /// 1つ目は `Program::calls` の番号
    Call(usize, Vec<H>, Span),
    /// 変数などに入っている関数を呼ぶ
    CallV(Box<H>, Vec<H>, Span),
    /// 関数を値にする。`Program::calls` の番号
    FnVal(usize),
    /// クロージャを作る。`Program::lambdas` の番号
    Lambda(usize),
    /// キーと値を並べて Map を作る。1つ目が true なら Set で、値は無い
    MapNew(bool, Vec<(H, Option<H>)>),
    Print(Vec<H>),
    Block(Vec<H>),
    Store(Place, Box<H>),
    /// 今入っている値と同じ型のときだけ書き込む。違えば失敗
    StoreSame(Place, Box<H>, Span),
    Bind(PatH, Box<H>),
    Is(Box<H>, PatH),
    If(Box<H>, Box<H>, Box<H>),
    /// 取り出せたら束縛して実行する。1つ目の bool は `Option` かどうか
    IfBind(Box<H>, bool, PatH, Box<H>, Box<H>),
    Match(Box<H>, Vec<(Option<PatH>, Option<H>, H)>, Span),
    While(Box<H>, Box<H>, Box<H>, usize),
    /// `while q.pop() |x|`
    WhileBind(Box<H>, bool, PatH, Box<H>, Box<H>, usize),
    For(Vec<H>, PatH, Box<H>, usize),
    Break(usize, Box<H>),
    Continue(usize),
    Return(Box<H>),
    Assert(Box<H>, Span),
    /// 変数の番号、型、読み方
    ReadVar(usize, ReadTy, Span),
}

/// 変数から始まる場所。`a[i].0` なら `a` に `[i]` と `.0` が続く。
#[derive(Debug)]
pub struct Place {
    pub root: Root,
    pub proj: Vec<Proj>,
}

#[derive(Debug)]
pub enum Root {
    Slot(usize, Span),
    /// 式の結果。読むだけ
    Temp(Box<H>),
}

#[derive(Debug)]
pub enum Proj {
    Index(H, Span),
    Field(usize),
    /// Map のキー
    Key(H, Span),
    /// `entry(k).or_insert(v)`。無ければ v を足してから、その場所
    Entry(H, H),
}

#[derive(Debug)]
pub enum PatH {
    Wild,
    Bind(usize),
    Lit(Value),
    Range(i128, i128),
    Tup(Vec<PatH>),
    Some(Box<PatH>),
    None,
    Or(Vec<PatH>),
    /// この中のどれかの型なら、値を全体として中のパターンに当てる
    Is(Vec<usize>, Box<PatH>),
    /// この中のどれかの型なら、フィールドを当てる
    Obj(Vec<usize>, Vec<(usize, PatH)>),
}

/// 実行時に決まる、型の引数の数。`Dsu<n>` の n など。
/// 関数には普通の引数の後に、値にはフィールドの後に付ける
pub type Nums = Vec<usize>;

/// 値の作り方。struct は1つ、enum は値ごと、union は中に入る型ごとに1つ。
#[derive(Debug)]
pub struct Con {
    pub id: usize,
    /// 型の引数ごとの、型の番号。union なら使わない
    pub adt: usize,
    pub name: String,
    pub shape: Shape,
    /// フィールドの後に付いている、型の引数の数の個数
    pub nums: usize,
}
#[derive(Debug)]
pub enum Shape {
    Named(Vec<String>),
    Tuple,
    Unit,
    /// union の包み。表示や比較では中身だけが見える
    Case,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum F {
    Filter,
    Map,
    Any,
    All,
    Position,
}

/// `read` の型。
#[derive(Debug)]
pub enum ReadTy {
    /// 型、`<lo..hi>` の範囲、`- 1` で引く数
    Int(TyId, Option<Box<(H, H, bool)>>, Option<Box<H>>),
    F64,
    Char,
    Str,
    /// 1語を文字の並びとして読む `[char]`
    Chars,
    Tup(Vec<ReadTy>),
    Arr(Box<ReadTy>, Box<H>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum M {
    // 読むだけ
    Abs,
    Pow,
    Min,
    Max,
    Sqrt,
    Floor,
    Ceil,
    Round,
    ToString,
    ToDigit,
    Code,
    Chars,
    Bytes,
    Split,
    Trim,
    Parse,
    StartsWith,
    Contains,
    Find,
    Get,
    First,
    Last,
    Sum,
    Join,
    Rev,
    Pad,
    Slice,
    Cat,
    Keys,
    Values,
    // 書き換える
    Push,
    PushFront,
    Pop,
    PopFront,
    Insert,
    Remove,
    Clear,
    Truncate,
    Swap,
    Sort,
    Reverse,
}

#[derive(Debug)]
pub struct FuncH {
    pub name: String,
    pub slots: usize,
    pub params: usize,
    pub body: H,
}

/// クロージャ。本体は、作った関数と同じ変数の番号を使う。
#[derive(Debug)]
pub struct Lambda {
    /// 外から持ってくる変数
    pub caps: Vec<usize>,
    /// 外の変数のうち、型の引数に使っているもの
    pub nums: Nums,
    pub params: Vec<PatH>,
    pub slots: usize,
    pub body: H,
}

#[derive(Clone, Copy, Debug)]
pub struct IntRange {
    pub lo: i128,
    pub hi: i128,
    pub bits: u32,
    pub signed: bool,
}

#[derive(Debug)]
pub struct Program {
    pub funcs: Vec<FuncH>,
    pub main: usize,
    /// `TyId` から、整数の範囲と名前
    pub ints: Vec<Option<(IntRange, String)>>,
    /// `TyId` から、複製できる型かどうか
    pub copy: Vec<bool>,
    /// 呼び出しごとの、関数の番号と、値の作り方
    /// `Nums` は、型の引数として渡す数の入った変数
    pub calls: Vec<(usize, Nums)>,
    pub objs: Vec<Option<(Rc<Con>, Nums)>>,
    pub lambdas: Vec<Lambda>,
    /// 型ごとの、メソッドの番号から関数の番号。`Nums` は、値の中に持っている数のうちどれを渡すか
    pub vts: Vec<HashMap<usize, (usize, Nums)>>,
}
