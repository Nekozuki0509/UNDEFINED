//! 型の検査が終わった後の木。変数は番号になり、暗黙の変換は全部書き出してある。
//! 実行部分はこれだけを見ればよく、型のことはほとんど知らなくてよい。

use crate::ast::{Item, Op, Suppress};
use crate::diag::Span;
use crate::run::Value;
use crate::types::Ty;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// 検査が終わってから決まる型への参照。`Program::ints` などの番号。
pub type TyId = usize;

#[derive(Clone, Debug)]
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
    /// 一周する計算(`+%` など)と、端で止まる計算(`+|` など)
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
    /// 中の整数が、全部範囲に入るかを調べる。範囲を書いたフィールドに入れる値に付ける
    AllIn(Box<H>, Ranges, Span),
    /// 配列の長さが合うかを調べる。`[[T; 2]; 3]` なら `[3, 2]`
    HasLen(Box<H>, Vec<H>, Span),
    ToF(Box<H>),
    /// 小数を整数に切り捨てる
    ToInt(Box<H>, Span),
    Some(Box<H>),
    /// `Option` の中身を取り出す。無ければ失敗
    Unwrap(Box<H>, Span),
    /// 中で失敗したら、代わりを使う
    /// 最後は `else { .. }` の位置。コンパイラが作ったものなら空
    Else(Box<H>, Box<H>, Span),
    /// 中で起きたエラーを、この関数の外へ伝える (`?`)。後ろは、失敗した呼び出しの位置
    Pass(Box<H>, Span),
    /// エラーの値を作って、この関数を抜ける (`fail`)
    /// 最後は、大事かどうか。投げ直しただけなら `None`。受け方は検査で決まるので、実行時には照合にだけ使う
    Fail(Box<H>, Span, Option<bool>),
    /// 中で失敗したら、`message` を持つエラーにする。番号は `Program::objs`
    OrErr(Box<H>, usize, Span),
    /// エラーが起きたら、腕で受ける。どの腕にも合わなければ、そのまま外へ
    Sift(Box<H>, Vec<(Option<PatH>, Option<H>, H)>, Errs, Span),
    /// 名前を書いていない大事なエラー (error の値の番号) を、すぐ外の `else` などに受けさせず、`Cool` まで運ぶ
    Hot(Box<H>, Vec<usize>),
    Cool(Box<H>),
    /// 関数に渡すもの。ここで計算が失敗しても、呼び出しに付けた `else` では受けない
    Arg(Box<H>),
    /// うまくいけば `Ok`、エラーが起きれば `Err` の値にする
    Catch(Box<H>, Catch),
    /// 人が書いた条件。いつも同じ結果になるなら警告する
    Cond(Box<H>, Span),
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
    /// 初め、終わり、終わりを含むか、整数の型
    Range(Box<H>, Option<Box<H>>, bool, TyId, Span),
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
    /// `any => { .. }` の中の、腕が入る所。検査が終わるまでに `fill` で消える
    Rest,
    /// 配列の長さが、どのパターンとも合わないとき。来ないことを示せなければエラーにする
    Stuck(Span),
    While(Box<H>, Box<H>, Box<H>, usize),
    /// `while q.pop() |x|`
    WhileBind(Box<H>, bool, PatH, Box<H>, Box<H>, usize),
    For(Vec<H>, PatH, Box<H>, usize),
    Break(usize, Box<H>),
    Continue(usize),
    Return(Box<H>),
    Assert(Box<H>, Span),
    /// 変数の番号、型、読み方
    Input(ReadTy, Span),
    /// `(|| { .. })()`。中の `?` と `fail` は、ここまでしか抜けない
    Inner(Box<H>, Span),
}

/// `[(usize<0..n>, u64); m]` のような型の、範囲を書いた所
#[derive(Clone, Debug)]
pub enum Ranges {
    /// 範囲を書いていない
    Free,
    /// 初め、終わり、終わりを含むか
    Int(Box<H>, Box<H>, bool),
    /// 配列の、どの要素も
    Each(Box<Ranges>),
    Tup(Vec<Ranges>),
}
#[derive(Clone, Debug)]
pub struct Catch {
    /// `Ok` と `Err` の作り方
    pub ok: usize,
    pub err: usize,
    pub errs: Errs,
}
/// 受けるエラー
#[derive(Clone, Debug)]
pub struct Errs {
    /// エラーの種類が2つ以上なら、種類ごとの、値の番号と union の包み
    pub cases: Vec<(usize, usize)>,
    /// 全体の型
    pub ty: TyId,
    /// 名前を書かずに、全部を受けるか。照合用
    pub any: bool,
    /// `@try` の処理か。腕が終わったら、同じエラーをそのまま外へ伝える
    pub hook: bool,
}

/// 変数から始まる場所。`a[i].0` なら `a` に `[i]` と `.0` が続く。
#[derive(Clone, Debug)]
pub struct Place {
    pub root: Root,
    pub proj: Vec<Proj>,
}

#[derive(Clone, Debug)]
pub enum Root {
    Slot(usize, Span),
    /// 式の結果。読むだけ
    Temp(Box<H>),
}

#[derive(Clone, Debug)]
pub enum Proj {
    Index(H, Span),
    Field(usize),
    /// Map のキー
    Key(H, Span),
    /// `entry(k).or_insert(v)`。無ければ v を足してから、その場所
    Entry(H, H),
}

#[derive(Clone, Debug)]
pub enum PatH {
    Wild,
    Bind(usize),
    Lit(Value),
    Range(i128, i128),
    Tup(Vec<PatH>),
    Some(Box<PatH>),
    None,
    Or(Vec<PatH>),
    /// 同じ値を、全部に当てる
    And(Vec<PatH>),
    /// 配列の初めと終わり。間があれば、残りを受けるパターン。無ければ、長さがちょうど合うときだけ
    Row(Vec<PatH>, Option<Box<PatH>>, Vec<PatH>),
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
    /// struct なら、その型。型の引数に使った変数は、出てきた順の番号にしてある
    pub ty: Option<Ty>,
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
#[derive(Clone, Debug)]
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
    /// 自分で `impl Read` を書いた型。読む関数の呼び出しと、型
    Own(Box<H>, Ty),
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
    /// 自分で書いた `cmp` を使うかもしれない、大小の比較
    Order(Op),
    /// `builtin` の表にあるもの
    Ext(crate::builtin::X),
    /// `{x:>8}`
    Fmt(crate::builtin::Spec),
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
    pub span: Span,
    pub slots: usize,
    pub params: usize,
    pub body: H,
    /// 変数ごとの型と名前、戻り値の型。証明に使う。処理の都合で作った変数は、名前が空か、空白で始まる
    pub tys: Vec<Ty>,
    pub names: Vec<String>,
    /// 人が書いた変数の、宣言した位置と、`mut` かどうか
    pub at: Vec<Option<(Span, bool)>>,
    pub ret: Ty,
    /// 本体の初めにある、引数の条件を調べる所の数
    pub pre: usize,
    /// `@with` の説明。引数は、呼ばれたときの値を使う
    pub with: Option<H>,
}

/// 型の中身。証明に使う
#[derive(Debug)]
pub struct Layout {
    pub is_enum: bool,
    /// 書いた所だけで作られる struct か。最初からあるエラーや enum は違う
    pub plain: bool,
    pub parent: Option<(usize, Vec<Ty>)>,
    pub has_kids: bool,
    pub con: usize,
    pub fields: Vec<Ty>,
    pub names: Vec<String>,
    /// 値の番号と、中身の型
    pub variants: Vec<(usize, Vec<Ty>)>,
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
    /// `TyId` から、型そのもの
    pub tys: Vec<Ty>,
    pub lambdas: Vec<Lambda>,
    /// 型ごとの、メソッドの番号から関数の番号。`Nums` は、値の中に持っている数のうちどれを渡すか
    pub vts: Vec<HashMap<usize, (usize, Nums)>>,
    pub adts: Vec<Layout>,
    /// `@file prove_steps(..)`。証明に使ってよい手数
    pub steps: usize,
    /// `@file allow(panic)`。示せない所は、実行時に調べる
    pub allow_panic: bool,
    /// `Ord` の `cmp` と、`Show` の `show` の番号。自分で書いた型が無ければ `None`
    pub cmp: Option<usize>,
    pub show: Option<usize>,
    /// 呼び出しを書かなくても、比べたり表示したりする所から呼ばれる関数
    pub implied: Vec<usize>,
    /// 人が書いた関数
    pub written: Vec<Written>,
    /// 値を捨てている文
    pub dropped: Vec<Span>,
    /// 来ない文のまとまり
    pub dead: Vec<Span>,
    /// 失敗しないのに付いている `?`
    pub tries: Vec<Span>,
    /// 効き目の無い `@file critical(..)` や `@try` などと、その理由
    pub marks: Vec<(Span, &'static str)>,
    /// 失敗するかもしれない呼び出し
    pub throwing: HashSet<Span>,
    pub sups: Vec<Suppress>,
    pub items: Vec<Item>,
    /// `@file allow(panic)` の位置
    pub allow_at: Option<Span>,
    /// 警告の照合用。条件と `assert` なら決まっているはずの結果。`else` と代入なら、使われないはずの所
    pub claims: Claims,
}

pub type Claims = HashMap<Span, Option<bool>>;

#[derive(Clone, Debug)]
pub struct Written {
    pub name: String,
    pub span: Span,
    pub body: Span,
    /// `pub` か `sub` が付いていて、パッケージの外からも呼べるか
    pub open: bool,
    /// 引数の並びを、自分だけでは変えられないか。trait の関数や、引数の型で呼び分ける関数など
    pub fixed: bool,
}

/// すぐ下にある式を、順に渡す。読むだけの `kids` と、書き換える `kids_mut` を、同じ並びから作る
macro_rules! walk {
    ($name:ident, $iter:ident, $($life:lifetime)?, $($m:tt)?) => {
impl H {
    /// すぐ下にある式を、順に渡す。
    pub fn $name$(<$life>)?(&$($life)? $($m)? self, f: &mut dyn FnMut(&$($life)? $($m)? H)) {
        match self {
            H::Const(_) | H::Rest | H::Stuck(_) | H::Take(..) | H::FnVal(_) | H::Lambda(_) | H::Continue(_) => {}
            H::Read(p) | H::RefMut(p) | H::Len(p) => p.$name(f),
            H::Bin(_, a, z, _) | H::Wrap(_, a, z, _) | H::BitCat(a, z, _) | H::Else(a, z, _) | H::Fill(a, z, _) | H::FillFn(_, a, z, _) => {
                f(a);
                f(z);
            }
            H::BitNot(a, _) | H::Not(a) | H::Neg(a) | H::Fit(a, ..) | H::Reinterpret(a, ..) | H::ToF(a) | H::ToInt(a, _) | H::Some(a) => f(a),
            H::Unwrap(a, _) | H::Case(a, ..) | H::Down(a, ..) | H::Bind(_, a) | H::Is(a, _) | H::Break(_, a) | H::Return(a) | H::Assert(a, _) | H::Cond(a, _) | H::Pass(a, _) | H::Fail(a, ..) | H::OrErr(a, ..) | H::Catch(a, _) | H::Arg(a) | H::Hot(a, _) | H::Cool(a) => f(a),
            H::InRange(a, l, h, ..) => [a, l, h].into_iter().for_each(|h| f(h)),
            H::AllIn(a, r, _) => {
                f(a);
                r.$name(f);
            }
            H::HasLen(a, v, _) | H::CallV(a, v, _) => {
                f(a);
                v.$iter().for_each(f);
            }
            H::Tup(v) | H::List(v) | H::Fmt(v) | H::Print(v) | H::Block(v) | H::Virt(_, v, _) | H::Call(_, v, _) | H::Method(_, v, _) => v.$iter().for_each(f),
            H::Obj(_, v) => v.$iter().for_each(|x| f(&$($m)? x.1)),
            H::Hof(_, a, _, z, _) => [a, z].into_iter().for_each(|h| f(h)),
            H::Fold(a, i, _, _, z, _) => [a, i, z].into_iter().for_each(|h| f(h)),
            H::SortKey(p, _, h) => {
                p.$name(f);
                f(h);
            }
            H::Range(a, z, ..) => {
                f(a);
                z.$iter().for_each(|h| f(h));
            }
            H::MutMethod(_, p, v, _) => {
                v.$iter().for_each(&mut *f);
                p.$name(f);
            }
            H::MapNew(_, v) => {
                for (k, v) in v.$iter() {
                    f(k);
                    v.$iter().for_each(&mut *f);
                }
            }
            H::Store(p, h) | H::StoreSame(p, h, _) => {
                f(h);
                p.$name(f);
            }
            H::If(a, t, e) | H::While(a, t, e, _) | H::IfBind(a, _, _, t, e) | H::WhileBind(a, _, _, t, e, _) => [a, t, e].into_iter().for_each(|h| f(h)),
            H::Match(s, arms, _) | H::Sift(s, arms, ..) => {
                f(s);
                for (_, g, h) in arms.$iter() {
                    g.$iter().for_each(&mut *f);
                    f(h);
                }
            }
            H::For(v, _, h, _) => {
                v.$iter().for_each(&mut *f);
                f(h);
            }
            H::Input(t, _) => t.$name(f),
            H::Inner(a, _) => f(a),
        }
    }
}
impl Place {
    fn $name$(<$life>)?(&$($life)? $($m)? self, f: &mut dyn FnMut(&$($life)? $($m)? H)) {
        if let Root::Temp(h) = &$($m)? self.root {
            f(h);
        }
        for x in self.proj.$iter() {
            match x {
                Proj::Index(h, _) | Proj::Key(h, _) => f(h),
                Proj::Entry(k, v) => {
                    f(k);
                    f(v);
                }
                Proj::Field(_) => {}
            }
        }
    }
}
impl ReadTy {
    fn $name$(<$life>)?(&$($life)? $($m)? self, f: &mut dyn FnMut(&$($life)? $($m)? H)) {
        match self {
            ReadTy::Int(_, r, m) => {
                if let Some(r) = r {
                    f(&$($m)? r.0);
                    f(&$($m)? r.1);
                }
                m.$iter().for_each(|h| f(h));
            }
            ReadTy::Tup(v) => v.$iter().for_each(|t| t.$name(f)),
            ReadTy::Arr(t, n) => {
                f(n);
                t.$name(f);
            }
            ReadTy::Own(h, _) => f(h),
            _ => {}
        }
    }
}
impl Ranges {
    fn $name$(<$life>)?(&$($life)? $($m)? self, f: &mut dyn FnMut(&$($life)? $($m)? H)) {
        match self {
            Ranges::Free => {}
            Ranges::Int(a, z, _) => {
                f(a);
                f(z);
            }
            Ranges::Each(r) => r.$name(f),
            Ranges::Tup(v) => v.$iter().for_each(|r| r.$name(f)),
        }
    }
}
    };
}
walk!(kids, iter, 'a,);
walk!(kids_mut, iter_mut, , mut);

impl H {
    /// `H::Rest` を、選ばれた腕に置き換える
    pub fn fill(&mut self, arm: &H) {
        if let H::Rest = self {
            *self = arm.clone();
        } else {
            self.kids_mut(&mut |h| h.fill(arm));
        }
    }
    /// 自分で束縛するパターン
    pub fn pats(&self) -> Vec<&PatH> {
        match self {
            H::Hof(_, _, p, ..) | H::SortKey(_, p, _) | H::Bind(p, _) | H::Is(_, p) | H::IfBind(_, _, p, ..) | H::WhileBind(_, _, p, ..) | H::For(_, p, ..) => vec![p],
            H::Fold(_, _, p, q, ..) => vec![p, q],
            H::Match(_, arms, _) | H::Sift(_, arms, ..) => arms.iter().filter_map(|a| a.0.as_ref()).collect(),
            _ => vec![],
        }
    }
}
impl PatH {
    /// 変数の番号を付け替える
    pub fn rename(&mut self, f: &dyn Fn(usize) -> usize) {
        match self {
            PatH::Bind(i) => *i = f(*i),
            PatH::Tup(v) | PatH::Or(v) | PatH::And(v) => v.iter_mut().for_each(|p| p.rename(f)),
            PatH::Row(a, m, z) => a.iter_mut().chain(m.iter_mut().map(|m| &mut **m)).chain(z).for_each(|p| p.rename(f)),
            PatH::Some(p) | PatH::Is(_, p) => p.rename(f),
            PatH::Obj(_, v) => v.iter_mut().for_each(|p| p.1.rename(f)),
            PatH::Wild | PatH::Lit(_) | PatH::Range(..) | PatH::None => {}
        }
    }
    /// 束縛する変数
    pub fn slots(&self, out: &mut Vec<usize>) {
        match self {
            PatH::Bind(i) => out.push(*i),
            PatH::Tup(v) | PatH::Or(v) | PatH::And(v) => v.iter().for_each(|p| p.slots(out)),
            PatH::Row(a, m, z) => a.iter().chain(m.iter().map(|m| &**m)).chain(z).for_each(|p| p.slots(out)),
            PatH::Some(p) | PatH::Is(_, p) => p.slots(out),
            PatH::Obj(_, v) => v.iter().for_each(|p| p.1.slots(out)),
            _ => {}
        }
    }
}
