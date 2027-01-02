//! 型の検査。構文木(`ast`)を読み、型を推論しながら `hir` に直す。
//!
//! 中心になるのは次の3つ。
//! - `expr`: 式を読み、「値」か「場所」(`R`) を返す
//! - `value`: 場所から値を取り出す。複製・移動・借用のどれになるかをここで決める
//! - `coerce`: 求められた型に合わせる。暗黙の型変換は全部ここにある

use crate::ast::*;
use crate::diag::{Res, Span, err, err_help};
use crate::expand::unmark;
use crate::hir::*;
use crate::parse::{on_err, while_err};
use crate::run::Value;
use crate::types::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

mod adt;
mod decl;
mod fail;
mod func;
mod inst;
mod pick;
mod prim;
mod useful;

use decl::{Bound, Named, Tp};

/// 長さの決まった配列を含む型か
fn holds_arr(inf: &Infer, t: &Ty) -> bool {
    match inf.get(t) {
        Ty::Arr(_) => true,
        Ty::Ref(t) | Ty::Mut(t) | Ty::Opt(t) => holds_arr(inf, &t),
        Ty::Tup(v) => v.iter().any(|t| holds_arr(inf, t)),
        _ => false,
    }
}
/// `any => { .. }` の腕と、パターンで取り出した変数
type Head<'a> = (&'a Arm, HashMap<String, usize>);
/// 何もしない `{ }`
fn nothing(span: Span) -> Expr {
    Expr { k: E::Block(Block { stmts: vec![], last: None, span }), span }
}
use fail::{cool, warm};
use pick::Cand;

/// `lint` が true なら、警告に使う印も付ける。実行するだけなら要らない。
/// 関数がどのエラーで失敗するかは、読んでみないとわからない。わかったものを使って、増えなくなるまで読み直す
pub fn check(f: &File, lint: bool) -> Res<Program> {
    let f = &fail::with_prelude(f);
    let mut known = fail::Known::default();
    loop {
        let (r, more) = check_once(f, lint, &mut known);
        if !more {
            return r;
        }
    }
}
/// 1回読む。2つ目は、呼んだ関数のエラーが、`known` よりも多かったか
fn check_once(f: &File, lint: bool, known: &mut fail::Known) -> (Res<Program>, bool) {
    let mut c = match Checker::new(f, lint) {
        Ok(c) => c,
        Err(e) => return (Err(e), false),
    };
    (c.fails, c.inf.slots, c.made, c.raised) = (std::mem::take(&mut known.fails), known.slots.clone(), std::mem::take(&mut known.made), known.raised.clone());
    let r = c.program(f);
    let size = |k: &Rc<HashMap<usize, BTreeSet<usize>>>| k.values().map(BTreeSet::len).sum::<usize>();
    let more = c.learn() | (size(&c.inf.slots) > size(&known.slots)) | (c.raised.len() > known.raised.len());
    *known = fail::Known { fails: std::mem::take(&mut c.fails), slots: c.inf.slots.clone(), made: std::mem::take(&mut c.made), raised: std::mem::take(&mut c.raised) };
    (r, more)
}
impl Checker {
    fn new(f: &File, lint: bool) -> Res<Checker> {
        let (mut allow_clone, mut allow_into, mut allow_at) = (false, false, None);
        for (a, s) in &f.allow {
            match a.as_str() {
                "clone" => allow_clone = true,
                "into" => allow_into = true,
                "panic" => allow_at = Some(*s),
                _ => return err(*s, format!("{a} は許可できるものの中にありません (今あるのは panic、clone、into)")),
            }
        }
        Ok(Checker {
            inf: Infer::default(),
            ts: decl::Types::default(),
            ins: inst::Insts::default(),
            tps: Rc::default(),
            targs: vec![],
            bounds: Rc::default(),
            infer_args: false,
            outer: 0,
            rts: vec![],
            caps: BTreeSet::new(),
            funcs: HashMap::new(),
            sigs: vec![],
            scopes: vec![],
            vars: vec![],
            loops: vec![],
            uninit: BTreeSet::new(),
            ret: unit(),
            can_return: true,
            self_ty: None,
            prims: vec![],
            owner: None,
            tys: vec![],
            allow_clone,
            allow_into,
            reading: (0, false),
            picked: HashMap::new(),
            trying: 0,
            tried: HashMap::new(),
            fixed: vec![],
            lint,
            dropped: vec![],
            dead: vec![],
            allow_at,
            fails: vec![],
            found: vec![],
            asked: BTreeSet::new(),
            now: BTreeSet::new(),
            direct: false,
            open_call: None,
            negs: vec![],
            rests: vec![],
            pending: vec![],
            can_fail: true,
            passed: vec![],
            shut: false,
            over: vec![],
            impls: HashMap::new(),
            made: HashMap::new(),
            cause: None,
            last_fx: None,
            wide: HashMap::new(),
            throwing: HashSet::new(),
            tries: vec![],
            first_error: None,
            late: vec![],
            soft: None,
            origin: None,
            hook: None,
            aliases: HashMap::new(),
            file_hook: f.hook.clone().map(Rc::new),
            hooks: BTreeMap::new(),
            marks: vec![],
            seen: BTreeSet::new(),
            raised: BTreeSet::new(),
        })
    }
    fn program(&mut self, f: &File) -> Res<Program> {
        let c = self;
        let allow_at = c.allow_at;
        c.declare_types(f)?;
        for g in &f.funcs {
            if ["read", "Some"].contains(&g.name.as_str()) {
                return err(g.span, format!("{} は最初からある関数なので、定義できません", g.name));
            }
            if g.params.first().is_some_and(|p| p.0 == "self") {
                return err(g.span, "self を取れるのは、型の { } の中の関数だけです");
            }
            let id = c.add_fn(g, None, None, false)?;
            let v = c.funcs.entry(g.name.clone()).or_default();
            if !v.is_empty() && !matches!(g.alt, Some(k) if k > 0) {
                return err_help(g.span, format!("{} は2回定義されています", g.name), format!("引数の型で呼び分けるなら、fn {} {{ (..) {{ .. }} (..) {{ .. }} }} とまとめます", g.name));
            }
            v.push(id);
        }
        c.infer_args = true;
        let main = c.check_all()?;
        c.check_over()?;
        let (mut ints, mut copy) = (vec![], vec![]);
        for (t, _) in &c.tys {
            copy.push(c.inf.copy(t).unwrap_or(false));
            ints.push(match t {
                Ty::Int(i) => {
                    let (lo, hi) = i.range();
                    Some((IntRange { lo, hi, bits: i.bits as u32, signed: i.signed }, i.name()))
                }
                _ => None,
            });
        }
        for (t, n, span) in &c.negs {
            if let Some((r, name)) = &ints[*t]
                && *n < r.lo
            {
                return err_help(*span, format!("{n} は {name} に収まりません"), format!("この数の型は、使う所から {name} に決まりました。違うなら {n}i64 のように型を付けます"));
            }
        }
        let written = c.written();
        let (i, dropped) = (std::mem::take(&mut c.ins), std::mem::take(&mut c.dropped));
        let tys = c.tys.iter().map(|t| t.0.clone()).collect();
        let funcs = i.funcs.into_iter().map(|f| f.expect("読み終えた関数")).collect();
        let adts = (c.ts.adts.iter())
            .enumerate()
            .map(|(i, a)| {
                let tys = |f: &[decl::FieldT]| f.iter().map(|f| f.ty.clone()).collect();
                Layout { is_enum: a.is_enum, plain: i > fail::ORDER && !a.is_enum, parent: a.parent.clone(), has_kids: !a.kids.is_empty(), con: a.con, fields: tys(&a.fields), names: a.fields.iter().map(|f| f.name.clone()).collect(), variants: a.variants.iter().map(|v| (v.con, tys(&v.fields))).collect() }
            })
            .collect();
        let steps = f.steps.unwrap_or(crate::prove::STEPS);
        let used = |n: &str| c.sel_of(n).filter(|s| i.vts.iter().any(|v| v.contains_key(s)));
        let (cmp, show) = (used("Ord"), used("Show"));
        let implied = [cmp, show].into_iter().flatten().flat_map(|s| i.vts.iter().filter_map(move |v| v.get(&s).map(|f| f.0))).collect::<BTreeSet<_>>().into_iter().collect();
        Ok(Program { implied, cmp, show, allow_panic: allow_at.is_some(), allow_at, dropped, dead: std::mem::take(&mut c.dead), sups: f.sups.clone(), items: f.items.clone(), claims: HashMap::new(), written, steps, adts, funcs, main, ints, copy, vts: i.vts, calls: i.calls, objs: i.objs, tys, tries: c.useless_tries(), marks: c.useless_marks(), throwing: std::mem::take(&mut c.throwing), lambdas: i.lambdas })
    }
}

struct Checker {
    inf: Infer,
    ts: decl::Types,
    ins: inst::Insts,
    /// 組み込みの型に足した trait
    prims: Vec<prim::Prim>,
    /// 今読んでいる宣言の、型の引数と、その中身と、条件
    tps: Rc<Vec<Tp>>,
    targs: Vec<Ty>,
    bounds: Rc<Vec<Bound>>,
    /// 関数の中では、型の引数を省いて推論に任せられる
    infer_args: bool,
    /// クロージャの中なら、外の変数の数と、そのうち使ったもの
    outer: usize,
    /// 型の引数として使っている変数
    rts: Nums,
    caps: BTreeSet<usize>,
    funcs: HashMap<String, Vec<usize>>,
    /// 関数ごとの、引数と戻り値の型
    sigs: Vec<(Vec<Ty>, Ty)>,
    /// 名前から変数の番号。内側ほど後ろ
    scopes: Vec<HashMap<String, usize>>,
    vars: Vec<Var>,
    loops: Vec<Loop>,
    /// 宣言だけして、まだ値を入れていないかもしれない変数
    uninit: BTreeSet<usize>,
    ret: Ty,
    /// 定数や `|x| ..` の中では false
    can_return: bool,
    /// 今読んでいる関数の `Self` と、どの型の関数か
    self_ty: Option<Ty>,
    owner: Option<usize>,
    /// 検査の終わりに確定させる型
    tys: Vec<(Ty, Span)>,
    allow_clone: bool,
    allow_into: bool,
    /// 今読んでいる関数の番号と、`T` のまま読んでいる途中か
    reading: (usize, bool),
    /// `T` のまま読んだときに選んだもの。実際の型で読み直すときも、同じものを使う
    picked: HashMap<(usize, Span), usize>,
    /// 試しに読んでいる深さと、その間に選んだもの。`f(f(f(..)))` で、内側を何度も選び直さないため
    trying: usize,
    tried: HashMap<Span, Vec<pick::Tried>>,
    /// `From<Celsius>` のような trait を作っている間の、決まった型の引数
    fixed: Vec<Ty>,
    /// 人が書いた条件に印を付けるか。`assert` の中では付けない
    lint: bool,
    /// 値を捨てている文
    dropped: Vec<Span>,
    /// 来ない文のまとまり
    dead: Vec<Span>,
    /// `@file allow(panic)` の位置
    allow_at: Option<Span>,
    /// 関数ごとの、前に読んだときにわかったエラー
    fails: Vec<BTreeSet<usize>>,
    /// 今回わかったエラー
    found: Vec<BTreeSet<usize>>,
    /// 呼んだ関数
    asked: BTreeSet<usize>,
    /// 今読んでいる関数のエラー
    now: BTreeSet<usize>,
    /// 次に読む式が呼び出しなら、そのエラーは `?` が受ける
    direct: bool,
    /// 最後に読んだ、失敗するかもしれない関数の値の呼び出し
    open_call: Option<Span>,
    /// 型を後で決めた負の数。符号の無い型になったら、そこで知らせる
    negs: Vec<(TyId, i128, Span)>,
    /// 読んでいる途中の `any => { .. }` の腕と、そのパターンの変数、深さ、読み終えた中身
    #[allow(clippy::type_complexity)]
    rests: Vec<(Vec<(Arm, HashMap<String, usize>)>, usize, Vec<H>)>,
    /// まだ誰も受けていないエラーと、その場所と、関数の名前
    pending: Vec<fail::Pending>,
    /// `?` と `fail` を使えるか。定数や既定値の中では false
    can_fail: bool,
    /// 今読んだ呼び出しに渡した関数の、引数の番号とエラー
    passed: Vec<(usize, BTreeSet<usize>)>,
    /// 外から見える宣言を読んでいるか。`fails` を書いていない関数の型は、失敗しないものだけを受け取る
    shut: bool,
    /// 上書きで `fails` を書いたもの。元の型の代わりに使えるかを、最後に調べる
    over: Vec<(usize, (Vec<Ty>, Ty))>,
    /// trait や親の関数ごとの、合わせて書いた関数
    impls: HashMap<usize, Vec<usize>>,
    /// `slot` のうち、関数を作った所と、その関数のエラー
    made: HashMap<usize, BTreeSet<usize>>,
    /// 次に `raise` するエラーを起こす実装
    cause: Option<usize>,
    /// 最後に、関数の型に合わせた値のエラー
    last_fx: Option<Fx>,
    /// `T` のまま読んだときのエラー。実際の型で読み直すときも、同じだけ起きることにする
    wide: HashMap<(usize, Span), BTreeSet<usize>>,
    /// 失敗するかもしれない呼び出し
    throwing: HashSet<Span>,
    /// `?` の位置と、受けるものがあったか
    tries: Vec<(Span, bool)>,
    /// 最初に見つけた間違い。ほかの関数のエラーの種類も知りたいので、最後まで読んでから返す
    first_error: Option<Box<crate::diag::Error>>,
    /// エラーの種類がまだ揃っていないだけかもしれない間違い。読み直しても残れば、知らせる
    late: Vec<Box<crate::diag::Error>>,
    /// 次に読む腕は、起きたエラーを受けるものか
    soft: Option<Rc<BTreeSet<usize>>>,
    /// 次に読む腕の対象が、受けたエラーの入った変数なら、そのエラー
    origin: Option<Rc<BTreeSet<usize>>>,
    /// `a[f(x)] += 1` の途中で、場所を入れた変数。元の場所に範囲が書いてあれば、その型
    aliases: HashMap<usize, (TyExpr, (Rc<Vec<Tp>>, Vec<Ty>))>,
    /// 今の関数の `?` に入れる処理と、その中から見える名前
    hook: Option<(Rc<Hook>, HashMap<String, usize>)>,
    file_hook: Option<Rc<Hook>>,
    /// `@try` とその腕、`@with` の位置。効き目があったか
    hooks: BTreeMap<Span, (bool, &'static str)>,
    /// `@file critical(..)` などに書いた error と、その位置
    marks: Vec<(usize, Span)>,
    /// どこかで起きるエラー
    seen: BTreeSet<usize>,
    /// どこかで、大事なものとして投げたエラー
    raised: BTreeSet<usize>,
}

#[derive(Clone)]
struct Var {
    /// 見えない変数なら空
    name: String,
    ty: Ty,
    mutable: bool,
    /// 人が書いた変数なら、宣言した位置
    at: Option<Span>,
    /// 受けたエラーなら、その種類。投げ直したときに、大事かどうかを引き継ぐ
    errs: Option<Rc<BTreeSet<usize>>>,
    /// 型に書いた範囲。入れるたびに調べる。両端は、宣言したときの値を入れた変数にしてある
    range: Option<TyExpr>,
}

#[derive(Clone)]
struct Loop {
    label: Option<String>,
    /// `break 値` の型。値を返せないループなら `None`
    ty: Option<Ty>,
    broke: bool,
}

/// 場所の持ち方。
#[derive(Clone, Copy, PartialEq, Debug)]
enum Via {
    Own,
    Shared,
    Mut,
}

/// 式を読んだ結果。
enum R {
    /// 値。`wild` は、型からはみ出しているかもしれない計算の結果
    Val { h: H, ty: Ty, wild: bool, lit: bool },
    Pl { p: Place, ty: Ty, via: Via, mutable: bool, name: String },
}

fn val(h: H, ty: Ty) -> R {
    R::Val { h, ty, wild: false, lit: false }
}
/// 関数に渡すもの。失敗しないものは、そのままにする
fn sealed(h: H) -> H {
    let easy = match &h {
        H::Const(_) | H::Take(..) | H::RefMut(_) | H::FnVal(_) | H::Lambda(_) | H::Arg(_) => true,
        H::Read(p) | H::Len(p) => matches!(p.root, Root::Slot(..)) && p.proj.iter().all(|x| matches!(x, Proj::Field(_))),
        _ => false,
    };
    if easy { h } else { H::Arg(b(h)) }
}
/// 型を書いていない `read()` に、型を入れる。`read()?` や `read() else { .. }` でもよい
fn read_as(e: &Expr, t: &TyExpr) -> Option<Expr> {
    let into = |a: &Expr| read_as(a, t).map(Box::new);
    let k = match &e.k {
        E::Call(q, f, ts, args) if q.is_empty() && unmark(f) == "read" && ts.is_empty() => E::Call(q.clone(), f.clone(), vec![t.clone()], args.clone()),
        E::Try(a) => E::Try(into(a)?),
        E::Else(a, b) => E::Else(into(a)?, b.clone()),
        E::ElseMatch(a, v) => E::ElseMatch(into(a)?, v.clone()),
        _ => return None,
    };
    Some(Expr { k, span: e.span })
}
/// 型に書いた範囲の、両端を入れた変数の名前
const END: &str = " end";
/// `x` に入る値を `read<T>()` で読んでいれば、その `T`。`@read` は、`(|| { let x = read<T>()?; .. x })()` になる
fn read_range<'a>(e: &'a Expr, x: &str) -> Option<&'a TyExpr> {
    match &e.k {
        E::Call(q, f, ts, _) if q.is_empty() && unmark(f) == "read" => ts.first(),
        E::Try(a) | E::Else(a, _) | E::ElseMatch(a, _) => read_range(a, x),
        E::CallV(f, _) => {
            let E::Closure(_, body, _) = &f.k else { return None };
            let E::Block(z) = &body.k else { return None };
            z.stmts.iter().rev().find_map(|s| match &s.k {
                S::Let(Pat { k: P::Bind(y, false), .. }, None, Some(e)) if y == x => Some(read_range(e, x)),
                _ => None,
            })?
        }
        _ => None,
    }
}
/// `[..]` `Vec[..]` `Deque[..]` の型
fn row(name: &str, t: Ty) -> Ty {
    match name {
        "Vec" => Ty::Vec(rc(t)),
        "Deque" => Ty::Deque(rc(t)),
        _ => Ty::Arr(rc(t)),
    }
}
fn b(h: H) -> Box<H> {
    Box::new(h)
}
fn unit_h() -> H {
    H::Const(Value::unit())
}
fn is_unit(t: &Ty) -> bool {
    matches!(t, Ty::Tup(v) if v.is_empty())
}

impl Checker {
    // ---- 型の名前を読む ----
    fn ty(&mut self, t: &TyExpr) -> Res<Ty> {
        let span = t.span;
        Ok(match &t.k {
            TyK::Name(n, a) => {
                let args = a.iter().map(|t| self.ty(t)).collect::<Res<Vec<_>>>()?;
                let one = |v: Vec<Ty>| -> Res<Rc<Ty>> {
                    match <[Ty; 1]>::try_from(v) {
                        Ok([t]) => Ok(rc(t)),
                        Err(_) => err(t.span, format!("{n} には型を1つ書きます: {n}<T>")),
                    }
                };
                if let Some(k) = self.tps.iter().position(|t| t.name == *n) {
                    if !args.is_empty() {
                        return err(t.span, format!("{n} は型の引数なので、さらに引数は付けられません"));
                    }
                    return Ok(self.targs[k].clone());
                }
                match n.as_str() {
                    "Map" => match <[Ty; 2]>::try_from(args) {
                        Ok([k, v]) => {
                            self.need(&k, "Hash", t.span, "Map のキーにできない型です");
                            Ty::Map(rc(k), rc(v))
                        }
                        Err(_) => return err(t.span, "Map には型を2つ書きます: Map<K, V>"),
                    },
                    "Set" => {
                        let e = one(args)?;
                        self.need(&e, "Hash", t.span, "Set に入れられない型です");
                        Ty::Set(e)
                    }
                    "Vec" => Ty::Vec(one(args)?),
                    "Deque" => Ty::Deque(one(args)?),
                    "Option" => Ty::Opt(one(args)?),
                    _ if matches!(self.ts.names.get(n), Some(Named::Adt(_) | Named::Union(_))) => self.named(n, args, t.span)?.unwrap(),
                    _ if !args.is_empty() => return err(t.span, format!("{n} に型の引数は付けられません")),
                    "f64" => Ty::F64,
                    "bool" => Ty::Bool,
                    "char" => Ty::Char,
                    "String" => Ty::String,
                    "str" => Ty::Str,
                    "int" => return err_help(t.span, "int という型はありません", "i64 や usize のように、大きさを書きます"),
                    "Self" => match &self.self_ty {
                        Some(t) => t.clone(),
                        None => return err(t.span, "Self は、型の { } の中だけで使えます"),
                    },
                    _ => match (IntTy::parse(n), self.ts.consts.get(n).cloned()) {
                        (Some(i), _) => Ty::Int(i),
                        // 変数の名前を、数の引数として書いたとき
                        _ if let Some(i) = self.lookup(n) => {
                            let v = &self.vars[i];
                            if !matches!(self.inf.get(&v.ty), Ty::Int(_) | Ty::IVar(_)) {
                                return err_help(t.span, format!("{n} は整数とは限らないので、型の引数に使えません"), format!("let {n}: usize のように型を書きます"));
                            }
                            if v.mutable {
                                return err_help(t.span, format!("{n} は mut なので、型の引数に使えません"), "後から変わらない変数に入れてから使います");
                            }
                            if self.uninit.contains(&i) {
                                return err(t.span, format!("{n} にまだ値が入っていないかもしれません"));
                            }
                            self.inf.rts.insert(i, n.clone());
                            if !self.rts.contains(&i) {
                                self.rts.push(i);
                            }
                            Ty::Rt(i)
                        }
                        // 定数の名前を、数の引数として書いたとき
                        (_, Some(c)) => match self.use_const(&c, Default::default(), t.span)? {
                            R::Val { h: H::Const(Value::Int(n)), .. } => Ty::N(n),
                            _ => return err(t.span, format!("{n} は、数の引数に使えません")),
                        },
                        _ => match self.named(n, args, t.span)? {
                            Some(t) => t,
                            None => return err(t.span, format!("{n} という型はありません")),
                        },
                    },
                }
            }
            TyK::Ranged(n, ..) => Ty::Int(IntTy::parse(n).unwrap()),
            TyK::Arr(e, n) => {
                let e = rc(self.ty(e)?);
                if n.is_some() { Ty::Arr(e) } else { Ty::Slice(e) }
            }
            TyK::Ref(t, m) => {
                let t = rc(self.ty(t)?);
                if has_mut(&t) {
                    return err(span, "&mut を他の型の中に入れるのは、まだできません");
                }
                if *m { Ty::Mut(t) } else { Ty::Ref(t) }
            }
            TyK::Tup(v) => Ty::Tup(v.iter().map(|t| self.ty(t)).collect::<Res<_>>()?),
            TyK::Num(e) => match self.to(e, &Ty::Int(IntTy::parse("i128").unwrap()))? {
                H::Const(Value::Int(n)) => Ty::N(n),
                _ => return err(t.span, "型の引数に書ける数は、決まった値だけです"),
            },
            TyK::Fn(ps, r, e) => {
                let ps = ps.iter().map(|t| self.ty(t)).collect::<Res<_>>()?;
                let r = rc(self.ty(r)?);
                self.inf.fns = true;
                let e = match e {
                    Some(e) => self.fails_ty(e)?,
                    None if self.shut => BTreeSet::new(),
                    None => BTreeSet::from([slot(span)]),
                };
                Ty::Fn(Rc::new(ps), r, Fx::new(e))
            }
            TyK::Dyn(t) => self.dyn_ty(t)?,
            TyK::Union(v) => self.union_ty(v, span)?,
            TyK::Minus(..) => return err(t.span, "- は read の中の型だけに書けます"),
        })
    }
    /// 型に書いた `<1..=n>` と配列の長さを、値の検査に直す。
    fn ranged(&mut self, t: &TyExpr, h: H) -> Res<H> {
        match &t.k {
            TyK::Ranged(_, lo, hi, incl) => {
                let (lo, hi) = (self.int(lo)?, self.int(hi)?);
                Ok(H::InRange(b(h), b(lo), b(hi), *incl, t.span))
            }
            _ if has_range(t) && decl::rangeable(t) => {
                let h = self.lens(t, h)?;
                self.all_in(t, h, t.span)
            }
            _ if has_range(t) => err(t.span, "範囲を書けるのは、整数と、その配列と組だけです"),
            _ => self.lens(t, h),
        }
    }
    /// 変数の型に書いた範囲を覚えて、後で入れる値も調べる。両端の値は、ここで変数に取っておく
    fn keep_range(&mut self, i: usize, t: &TyExpr, out: &mut Vec<H>) -> Res<()> {
        let mut t = t.clone();
        self.fix_ends(&mut t, out)?;
        self.vars[i].range = Some(t);
        Ok(())
    }
    fn fix_ends(&mut self, t: &mut TyExpr, out: &mut Vec<H>) -> Res<()> {
        if let TyK::Minus(a, n) = &t.k
            && let TyK::Ranged(name, lo, hi, incl) = &a.k
        {
            let less = |e: &Expr| Expr { k: E::Bin(Op::Sub, Box::new(e.clone()), n.clone()), span: e.span };
            t.k = TyK::Ranged(name.clone(), Box::new(less(lo)), Box::new(less(hi)), *incl);
        }
        match &mut t.k {
            TyK::Ranged(_, lo, hi, _) => {
                for e in [lo, hi] {
                    if matches!(e.k, E::Int(..)) {
                        continue;
                    }
                    let ty = Ty::Int(IntTy { signed: true, bits: 128, size: false });
                    let h = self.to(e, &ty)?;
                    self.id(&ty, e.span);
                    let n = self.vars.len();
                    self.vars.push(Var { name: format!("{END}{n}"), ty, mutable: false, at: None, errs: None, range: None });
                    out.push(H::Bind(PatH::Bind(n), b(h)));
                    e.k = E::Var(format!("{END}{n}"));
                }
            }
            TyK::Arr(e, _) => self.fix_ends(e, out)?,
            TyK::Name(_, v) | TyK::Tup(v) => v.iter_mut().try_for_each(|t| self.fix_ends(t, out))?,
            _ => {}
        }
        Ok(())
    }
    /// `let` で宣言した `mut` の変数のうち、範囲を書いたもの
    fn keep_ranges(&mut self, p: &Pat, t: Option<&TyExpr>, e: &Expr, h: H) -> Res<H> {
        let ps = if let P::Tup(v) = &p.k { v.iter().collect() } else { vec![p] };
        let ts = match t {
            Some(TyExpr { k: TyK::Tup(v), .. }) if v.len() == ps.len() => v.iter().map(Some).collect(),
            Some(t) if ps.len() == 1 => vec![Some(t)],
            _ => vec![None; ps.len()],
        };
        let mut out = vec![h];
        for (p, t) in ps.into_iter().zip(ts) {
            let P::Bind(x, true) = &p.k else { continue };
            // `let mut n = read<usize<0..5>>()?;` と `@read { mut n: usize<0..5> }` も、読んだ型の範囲を守る
            if let (Some(t), Some(i)) = (t.or_else(|| read_range(e, x)).filter(|t| has_range(t)), self.lookup(x)) {
                self.keep_range(i, t, &mut out)?;
            }
        }
        Ok(if out.len() == 1 { out.remove(0) } else {
            out.push(unit_h());
            H::Block(out)
        })
    }
    /// `[[T; 2]; n]` の長さが合うかを調べる
    fn lens(&mut self, t: &TyExpr, h: H) -> Res<H> {
        let mut dims = vec![];
        let mut t = if let TyK::Ref(t, _) = &t.k { t } else { t };
        while let TyK::Arr(e, Some(n)) = &t.k {
            dims.push(self.int(n)?);
            t = e;
        }
        Ok(if dims.is_empty() { h } else { H::HasLen(b(h), dims, t.span) })
    }
    /// 型に書いた範囲に、`h` の中の整数が全部入るかを調べる
    fn all_in(&mut self, t: &TyExpr, h: H, span: Span) -> Res<H> {
        Ok(match self.ranges(t)? {
            Ranges::Free => h,
            Ranges::Int(lo, hi, incl) => H::InRange(b(h), lo, hi, incl, span),
            r => H::AllIn(b(h), r, span),
        })
    }
    fn ranges(&mut self, t: &TyExpr) -> Res<Ranges> {
        Ok(match &t.k {
            _ if !has_range(t) => Ranges::Free,
            TyK::Ranged(_, lo, hi, incl) => {
                let mut end = |e: &Expr| {
                    self.int(e).map(b).map_err(|mut e| {
                        if e.msg.ends_with("見つかりません") {
                            e.help = Some("フィールドの範囲には、定数と、const の型の引数を使えます。ほかのフィールドとの大小は、書かなくても調べます".into());
                        }
                        e
                    })
                };
                Ranges::Int(end(lo)?, end(hi)?, *incl)
            }
            TyK::Arr(e, _) => Ranges::Each(Box::new(self.ranges(e)?)),
            TyK::Name(_, v) => Ranges::Each(Box::new(self.ranges(&v[0])?)),
            TyK::Tup(v) => Ranges::Tup(v.iter().map(|t| self.ranges(t)).collect::<Res<_>>()?),
            _ => Ranges::Free,
        })
    }
    /// この場所の型として、フィールドか変数の宣言に書いてあるもの。範囲が無ければ `None`。後ろは、読むときの型の引数
    #[allow(clippy::type_complexity)]
    fn written_at(&self, p: &Place) -> Option<(TyExpr, (Rc<Vec<Tp>>, Vec<Ty>))> {
        let Root::Slot(i, _) = p.root else { return None };
        let mut t = self.unref(&self.vars[i].ty);
        // `self.a[f(x)] += 1` の途中なら、元の場所のもの
        let mut w = self.aliases.get(&i).filter(|_| self.vars[i].name.is_empty() && self.vars[i].at.is_none()).cloned().or_else(|| Some((self.vars[i].range.clone()?, Default::default())));
        for x in &p.proj {
            let (up, now) = (w.take(), self.inf.full(&t));
            match (x, &now) {
                (Proj::Field(k), Ty::Adt(i, a) | Ty::Dyn(i, a)) => {
                    let f = self.ts.adts[*i].fields.get(*k)?;
                    w = Some((f.expr.clone(), self.field_env(f, *i, a)));
                    t = f.ty.subst(a);
                }
                (Proj::Field(k), Ty::Tup(v)) => {
                    t = v.get(*k)?.clone();
                    w = up.and_then(|(e, env)| if let TyK::Tup(v) = e.k { Some((v.get(*k)?.clone(), env)) } else { None });
                }
                (Proj::Field(_), _) => return None,
                (_, now) => {
                    t = if let Ty::Map(_, v) = now { (**v).clone() } else { self.elem(now)? };
                    w = up.and_then(|(e, env)| match e.k {
                        TyK::Arr(e, _) => Some((*e, env)),
                        TyK::Name(_, v) => Some((v.first()?.clone(), env)),
                        _ => None,
                    });
                }
            }
            t = self.unref(&t);
        }
        w.filter(|w| has_range(&w.0))
    }
    /// 範囲を書いたフィールドに入れる値を、調べる形にする。`each` なら、配列に足す要素
    fn guard(&mut self, p: &Place, h: H, each: bool, span: Span) -> Res<H> {
        let Some((t, env)) = self.written_at(p) else { return Ok(h) };
        let t = match t.k {
            TyK::Arr(e, _) if each => *e,
            TyK::Name(_, v) if each => v[0].clone(),
            _ => t,
        };
        let ends: Vec<(String, usize)> = self.vars.iter().enumerate().filter(|v| v.1.name.starts_with(END)).map(|(i, v)| (v.name.clone(), i)).collect();
        self.outside(span, env, |s| {
            s.scopes[0].extend(ends);
            s.all_in(&t, h, span)
        })
    }
    /// `&mut` で渡すと、範囲から外れた値を入れられても気づけない
    fn no_range(&self, p: &Place, span: Span) -> Res<()> {
        if self.written_at(p).is_some() { self.ranged_lent(span) } else { Ok(()) }
    }
    fn ranged_lent<T>(&self, span: Span) -> Res<T> {
        err_help(span, "範囲を書いた変数やフィールドは、&mut で借りられません", "k = .. や s.v[i] = .. のように、名前から直接書き換えます")
    }
    fn id(&mut self, t: &Ty, span: Span) -> TyId {
        self.tys.push((t.clone(), span));
        self.tys.len() - 1
    }
    fn negative(&mut self, h: &H, id: TyId, span: Span) {
        if let H::Const(Value::Int(n @ ..0)) = h {
            self.negs.push((id, *n, span));
        }
    }
    fn show(&self, t: &Ty) -> String {
        self.inf.show(t)
    }

    // ---- 変数 ----
    fn declare(&mut self, name: &str, ty: Ty, mutable: bool, span: Span) -> usize {
        // 型が決まったことを、検査の終わりに確かめる
        self.id(&ty, span);
        self.vars.push(Var { name: name.into(), ty, mutable, at: Some(span), errs: None, range: None });
        let i = self.vars.len() - 1;
        self.scopes.last_mut().unwrap().insert(name.into(), i);
        i
    }
    fn lookup(&self, name: &str) -> Option<usize> {
        self.scopes.iter().rev().find_map(|s| s.get(name)).copied()
    }
    fn scoped<X>(&mut self, f: impl FnOnce(&mut Self) -> Res<X>) -> Res<X> {
        self.scopes.push(HashMap::new());
        let r = f(self);
        self.scopes.pop();
        r
    }

    // ---- 値・場所・変換 ----

    /// 場所なら、値を取り出す。型からはみ出しうる計算は、まだそのまま。
    fn raw(&mut self, r: R, span: Span) -> Res<(H, Ty)> {
        let (p, ty, via, name) = match r {
            R::Val { h, ty, .. } => return Ok((h, ty)),
            R::Pl { p, ty, via, name, .. } => (p, ty, via, name),
        };
        let copy = self.inf.copy(&ty);
        if copy == Some(true) {
            return Ok((H::Read(p), ty));
        }
        match via {
            Via::Shared => Ok((H::Read(p), Ty::Ref(rc(ty)))),
            Via::Mut => {
                self.no_range(&p, span)?;
                Ok((H::RefMut(p), Ty::Mut(rc(ty))))
            }
            Via::Own if self.allow_clone => Ok((H::Read(p), ty)),
            Via::Own => match p {
                Place { root: Root::Slot(i, _), proj } if proj.is_empty() => {
                    let id = self.id(&ty, span);
                    Ok((H::Take(i, id, span), ty))
                }
                // その場で作った値なら、中身だけもらえる
                p @ Place { root: Root::Temp(_), .. } => Ok((H::Read(p), ty)),
                _ if copy.is_none() => err_help(span, "型が決まりません", "先に型を書いてください"),
                _ => err_help(
                    span,
                    format!("{name} の要素は移動できません ({})", self.show(&ty)),
                    "借りるなら & を、複製するなら .clone() を付けます",
                ),
            },
        }
    }
    /// 型に収まることも確かめた値。
    fn value(&mut self, r: R, span: Span) -> Res<(H, Ty)> {
        let wild = matches!(r, R::Val { wild: true, .. });
        let (h, t) = self.raw(r, span)?;
        if !wild {
            return Ok((h, t));
        }
        if let Ty::Math = self.inf.get(&t) {
            return err_help(span, "型の違う整数の計算なので、結果の型を書いてください", "let x: i64 = .. のように書きます");
        }
        let id = self.id(&t, span);
        self.negative(&h, id, span);
        Ok((H::Fit(b(h), id, span), t))
    }

    fn mismatch<X>(&self, span: Span, want: &Ty, got: &Ty) -> Res<X> {
        let m = format!("{} が必要ですが、{} です", self.show(want), self.show(got));
        match (self.inf.get(want), self.inf.get(got)) {
            (Ty::String, Ty::Ref(t)) if self.inf.get(&t) == Ty::Str => err_help(span, m, ".to_string() を付けるか、@file allow(clone); を書きます"),
            (w, Ty::Ref(t)) if self.inf.get(&t) == w => err_help(span, m, "複製するなら .clone() を付けます"),
            (Ty::Adt(p, a), t @ Ty::Adt(..)) if self.sub(&t, &Ty::Dyn(p, a.clone())) => err_help(span, m, format!("子の分が切り捨てられてしまいます。dyn {} と書くと入ります", self.show(want))),
            (Ty::Mut(_), _) => err_help(span, m, "書き換えてもらうときは &mut を付けます"),
            (w, Ty::Opt(t)) if self.inf.get(&t) == w => err_help(span, m, "無い場合を else { .. } で書きます"),
            (Ty::Int(_), Ty::F64) => err_help(span, m, "切り捨てるなら as で変換します"),
            (_, t) if is_unit(&t) => err_help(span, m, "ブロックの最後の式に ; が付いていると、値は返りません"),
            (Ty::Ref(w), t) if matches!(self.inf.get(&w), Ty::DynT(_)) && !Self::has_methods(&self.unref(&t)) => err_help(span, m, "dyn で受けられるのは、自分で宣言した struct と enum だけです。型の引数 <T has ..> なら、どの型でも受けられます"),
            _ => err(span, m),
        }
    }

    /// 求められた型に合わせる。暗黙の型変換はここだけにある。
    fn coerce(&mut self, r: R, want: &Ty, span: Span) -> Res<H> {
        let want = self.inf.get(want);
        // &T がほしいとき: 場所なら、移動せずに借りる
        if let Ty::Ref(inner) = &want {
            return match r {
                R::Pl { p, ty, .. } => {
                    // &T を持つ変数は、中身の型 ty で見えている
                    if self.view_ref(&ty, inner) { Ok(H::Read(p)) } else { self.mismatch(span, &want, &ty) }
                }
                r => {
                    let (h, t) = self.value(r, span)?;
                    let t2 = match self.inf.get(&t) {
                        Ty::Ref(t) | Ty::Mut(t) => (*t).clone(),
                        t => t,
                    };
                    if self.view_ref(&t2, inner) { Ok(h) } else { self.mismatch(span, &want, &t) }
                }
            };
        }
        if let Ty::Mut(inner) = &want {
            return match r {
                R::Pl { p, ty, via: Via::Mut, .. } if self.view_mut(&ty, inner) => {
                    self.no_range(&p, span)?;
                    Ok(H::RefMut(p))
                }
                R::Pl { ty, .. } => self.mismatch(span, &want, &ty),
                r => {
                    let (h, t) = self.value(r, span)?;
                    match self.inf.get(&t) {
                        Ty::Mut(t2) if self.view_mut(&t2, inner) => Ok(h),
                        t => self.mismatch(span, &want, &t),
                    }
                }
            };
        }
        let (R::Val { ty, .. } | R::Pl { ty, .. }) = &r;
        if let (Ty::Union(ms), true) = (&want, self.inf.get(ty) != Ty::Never) {
            return match self.into_union(r, ms, span)? {
                Ok(h) => Ok(h),
                Err(R::Val { ty, .. } | R::Pl { ty, .. }) => self.mismatch(span, &want, &ty),
            };
        }
        let (wild, lit) = match &r {
            R::Val { wild, lit, .. } => (*wild, *lit),
            _ => (false, false),
        };
        let (h, got) = self.raw(r, span)?;
        let got = self.inf.get(&got);
        // &u64 は u64 として読める
        let got = match &got {
            Ty::Ref(t) | Ty::Mut(t) if !matches!(want, Ty::Var(_)) && self.inf.copy(t) == Some(true) => self.inf.get(t),
            _ => got,
        };
        self.match_up(&got, &want);
        if let (Ty::Fn(..), Ty::Fn(_, _, e)) = (&want, &got) {
            self.last_fx = Some(e.clone());
        }
        match (&want, &got) {
            (_, Ty::Never) => return Ok(h),
            (Ty::Int(w), Ty::Int(g)) => {
                if !wild && w.contains(*g) {
                    return Ok(h);
                }
                let id = self.id(&want, span);
                return Ok(H::Fit(b(h), id, span));
            }
            (Ty::Int(_) | Ty::IVar(_), Ty::Math | Ty::IVar(_)) | (Ty::IVar(_), Ty::Int(_)) => {
                if got != Ty::Math {
                    self.inf.unify(&want, &got);
                }
                if !wild && !matches!(h, H::Const(_)) {
                    return Ok(h);
                }
                let id = self.id(&want, span);
                return Ok(H::Fit(b(h), id, span));
            }
            (Ty::F64, Ty::Int(g)) if g.bits <= 53 => return Ok(H::ToF(b(h))),
            (Ty::F64, Ty::IVar(_)) if matches!(h, H::Const(_)) => return Ok(H::ToF(b(h))),
            (Ty::String, Ty::Ref(t)) if (lit || self.allow_clone) && matches!(self.inf.get(t), Ty::Str | Ty::String) => return Ok(h),
            (w, g) if self.sub(g, w) => return Ok(h),
            (Ty::Opt(w), g) if !matches!(g, Ty::Opt(_) | Ty::Var(_)) => {
                let w = w.clone();
                let h = self.coerce(R::Val { h, ty: got, wild, lit }, &w, span)?;
                return Ok(H::Some(b(h)));
            }
            (w, Ty::Ref(t)) if self.allow_clone && self.inf.get(t) == *w => return Ok(h),
            _ => {}
        }
        // 型が決まっていない所に入れるときは、収まることを確かめてから
        let (h, got) = self.value(R::Val { h, ty: got, wild, lit }, span)?;
        if self.fits(&got, &want) {
            return Ok(h);
        }
        // 許可してあれば、From の変換を自動で使う
        match self.auto_from(&got, &want) {
            Some((id, a, t)) => {
                let h = self.coerce(val(h, got), &t, span)?;
                Ok(self.call_h(id, a, vec![h], span))
            }
            None => self.mismatch(span, &want, &got),
        }
    }
    /// 同じ型にできるか。`&u64` と `u64` のように、写せる型の参照は中身と同じものとして扱う。
    fn fits(&mut self, got: &Ty, want: &Ty) -> bool {
        fn bare(c: &Infer, t: &Ty) -> Ty {
            match c.get(t) {
                Ty::Ref(t) if c.copy(&t) == Some(true) => bare(c, &t),
                t => t.map(&mut |t| bare(c, t)),
            }
        }
        let got = &self.inf.relax(got, want);
        if self.inf.unify(got, want) {
            return true;
        }
        let (g, w) = (bare(&self.inf, got), bare(&self.inf, want));
        !matches!(g, Ty::Var(_)) && self.inf.unify(&g, &w)
    }
    /// `&mut got` を `&mut want` として渡せるか。別の子に入れ替えられると困るので、親の型としては渡せない。
    fn view_mut(&mut self, got: &Ty, want: &Ty) -> bool {
        let (g, w) = (self.inf.get(got), self.inf.get(want));
        !(matches!(w, Ty::Adt(..)) && self.sub(&g, &w)) && matches!(g, Ty::Ref(_)) == matches!(w, Ty::Ref(_)) && self.view(&g, &w)
    }
    /// 借りるだけなら、失敗の少ない関数を、失敗の多い関数として見てよい
    fn view_ref(&mut self, got: &Ty, want: &Ty) -> bool {
        let got = self.inf.relax(got, want);
        self.view(&got, want)
    }
    /// `&got` を `&want` として見られるか。
    fn view(&mut self, got: &Ty, want: &Ty) -> bool {
        let (g, w) = (self.inf.get(got), self.inf.get(want));
        self.match_up(&g, &w);
        match (&g, &w) {
            (Ty::String, Ty::Str) => true,
            _ if self.sub(&g, &w) => true,
            (Ty::Arr(a) | Ty::Vec(a) | Ty::Deque(a) | Ty::Slice(a), Ty::Slice(c)) => self.inf.unify(a, c),
            (Ty::Ref(a), _) if !matches!(w, Ty::Ref(_) | Ty::Var(_)) => self.view(a, &w),
            (_, Ty::Ref(a)) if !matches!(g, Ty::Ref(_) | Ty::Var(_)) => self.view(&g, a),
            _ => self.inf.unify(&g, &w),
        }
    }

    /// 式を読み、`want` があればその型に合わせた値にする。
    fn val(&mut self, e: &Expr, want: Option<&Ty>) -> Res<(H, Ty)> {
        let r = self.expr(e, want)?;
        match want {
            Some(w) => {
                let never = matches!(&r, R::Val { ty, .. } if self.inf.get(ty) == Ty::Never);
                let h = self.coerce(r, w, e.span)?;
                Ok((h, if never { Ty::Never } else { w.clone() }))
            }
            None => self.value(r, e.span),
        }
    }
    /// 要素の型を書いていない並び。親が同じ struct が混ざっていれば、その親として扱う
    fn mixed(&mut self, v: &[Expr]) -> Res<(Vec<H>, Ty)> {
        let mut t = self.inf.var();
        let mut hs = vec![];
        for e in v {
            let r = self.expr(e, Some(&t))?;
            let (R::Val { ty, .. } | R::Pl { ty, .. }) = &r;
            let (got, now) = (self.inf.get(ty), self.inf.get(&t));
            if let Some(up) = self.family_of(&now, &got) {
                t = up;
            }
            hs.push(self.coerce(r, &t, e.span)?);
        }
        Ok((hs, t))
    }
    /// 違う struct `a` と `c` の、いちばん近い共通の親
    fn family_of(&self, a: &Ty, c: &Ty) -> Option<Ty> {
        let (Ty::Adt(i, x) | Ty::Dyn(i, x), Ty::Adt(j, _)) = (a, c) else { return None };
        if i == j || self.sub(c, a) {
            return None;
        }
        let mut at = Some(*i);
        while let Some(k) = at {
            if self.is_child(*j, k) {
                let args = self.lift(*i, x, k)?;
                return Some(if self.ts.adts[k].sealed { Ty::Adt(k, Rc::new(args)) } else { Ty::Dyn(k, Rc::new(args)) });
            }
            at = self.ts.adts[k].parent.as_ref().map(|p| p.0);
        }
        None
    }
    fn to(&mut self, e: &Expr, want: &Ty) -> Res<H> {
        Ok(self.val(e, Some(want))?.0)
    }
    /// 何かの整数。添字や長さに使う。途中の計算があふれていてもよい
    fn int(&mut self, e: &Expr) -> Res<H> {
        let r = self.expr(e, None)?;
        let (h, t) = self.num(r, e.span)?;
        if t == Ty::F64 {
            return err(e.span, "整数が必要ですが、f64 です");
        }
        Ok(h)
    }
    /// 数値。参照は外す
    fn num(&mut self, r: R, span: Span) -> Res<(H, Ty)> {
        let (h, t) = self.raw(r, span)?;
        let t = match self.inf.get(&t) {
            Ty::Ref(t) | Ty::Mut(t) => self.inf.get(&t),
            t => t,
        };
        match t {
            Ty::Int(_) | Ty::IVar(_) | Ty::Math | Ty::F64 | Ty::Never => Ok((h, t)),
            Ty::Var(_) => {
                let i = self.inf.ivar();
                self.inf.unify(&t, &i);
                Ok((h, i))
            }
            t => err(span, format!("数が必要ですが、{} です", self.show(&t))),
        }
    }

    // ---- 場所 ----
    fn place(&mut self, e: &Expr) -> Res<R> {
        self.expr(e, None)
    }
    /// 書き換える場所。
    fn place_mut(&mut self, e: &Expr) -> Res<(Place, Ty)> {
        match self.place(e)? {
            R::Pl { p, ty, mutable: true, .. } => Ok((p, ty)),
            R::Pl { name, .. } if name.starts_with("外の変数") => err(e.span, format!("{name} は、クロージャの中からはまだ書き換えられません")),
            R::Pl { via: Via::Shared, name, .. } => err_help(e.span, format!("{name} は借りているだけなので、書き換えられません"), "&mut で受け取ります"),
            R::Pl { name, .. } => err_help(e.span, format!("{name} は書き換えられません"), format!("let mut {name} と書くと書き換えられます")),
            _ => err(e.span, "ここには書き込めません"),
        }
    }
    /// 読むための場所。値なら、一時的な場所に置く。
    fn place_of(&mut self, e: &Expr) -> Res<(Place, Ty, Via, bool, String)> {
        match self.place(e)? {
            R::Pl { p, ty, via, mutable, name } => Ok((p, ty, via, mutable, name)),
            r => {
                let (h, t) = self.value(r, e.span)?;
                let (t, via) = match self.inf.get(&t) {
                    Ty::Ref(t) => ((*t).clone(), Via::Shared),
                    t => (t, Via::Own),
                };
                Ok((Place { root: Root::Temp(b(h)), proj: vec![] }, t, via, false, "この値".into()))
            }
        }
    }
    fn push_proj(&self, p: &mut Place, x: Proj, span: Span) -> Res<()> {
        if p.proj.len() == crate::run::MAX_PROJ {
            return err_help(span, "[ ] や .0 が続きすぎています", "途中を let で変数に入れます");
        }
        p.proj.push(x);
        Ok(())
    }
    fn elem(&self, t: &Ty) -> Option<Ty> {
        match self.inf.get(t) {
            Ty::Arr(t) | Ty::Vec(t) | Ty::Deque(t) | Ty::Slice(t) => Some((*t).clone()),
            _ => None,
        }
    }
    /// 場所の型が `&T` や `&mut T` なら、中身の場所として見る。
    fn peel(&self, p: Place, ty: Ty, via: Via, mutable: bool, name: String) -> R {
        match self.inf.get(&ty) {
            // `&&T` も、中身まで見る
            Ty::Ref(t) => self.peel(p, (*t).clone(), Via::Shared, false, name),
            Ty::Mut(t) => R::Pl { p, ty: (*t).clone(), via: Via::Mut, mutable: true, name },
            _ => R::Pl { p, ty, via, mutable, name },
        }
    }
    /// 要素を返すメソッドの型。複製できなければ参照になる
    fn lent(&self, t: Ty) -> Ty {
        if self.inf.copy(&t) == Some(false) { Ty::Ref(rc(t)) } else { t }
    }

    // ---- 式 ----
    fn expr(&mut self, e: &Expr, want: Option<&Ty>) -> Res<R> {
        let (direct, mark) = (std::mem::take(&mut self.direct), self.pending.len());
        let r = self.expr_in(e, want)?;
        if !direct {
            self.settle(mark)?;
        }
        Ok(r)
    }
    fn expr_in(&mut self, e: &Expr, want: Option<&Ty>) -> Res<R> {
        let span = e.span;
        let want = want.map(|w| self.inf.get(w));
        Ok(match &e.k {
            E::Int(n, s) => {
                let t = match s {
                    Some(s) => Ty::Int(IntTy::parse(s).unwrap()),
                    None => match &want {
                        Some(t @ Ty::Int(_)) => t.clone(),
                        _ => self.inf.ivar(),
                    },
                };
                if let Ty::Int(i) = &t {
                    let (lo, hi) = i.range();
                    if *n < lo || *n > hi {
                        return err(span, format!("{n} は {} に収まりません ({lo}〜{hi})", i.name()));
                    }
                }
                val(H::Const(Value::Int(*n)), t)
            }
            E::Float(x) => val(H::Const(Value::F64(*x)), Ty::F64),
            E::Bool(x) => val(H::Const(Value::Bool(*x)), Ty::Bool),
            E::Char(x) => val(H::Const(Value::Char(*x)), Ty::Char),
            E::Str(ps) => match ps.as_slice() {
                [StrPart::Lit(s)] => R::Val { h: H::Const(Value::str(s)), ty: str_ref(), wild: false, lit: true },
                _ => {
                    let mut v = vec![];
                    for p in ps {
                        v.push(match p {
                            StrPart::Lit(s) => H::Const(Value::str(s)),
                            StrPart::Expr(e, None) => self.shown(e)?,
                            StrPart::Expr(e, Some(f)) => {
                                let t = self.attempt(|c| {
                                    let (R::Val { ty, .. } | R::Pl { ty, .. }) = c.expr(e, None)?;
                                    Ok(c.unref(&ty))
                                });
                                let (int, float) = match &t {
                                    Ok(t) => (matches!(t, Ty::Int(_) | Ty::IVar(_) | Ty::Math), *t == Ty::F64),
                                    Err(_) => (true, true),
                                };
                                let t = || t.as_ref().map_or(String::new(), |t| self.show(t));
                                if f.digits.is_some() && !float {
                                    return err(e.span, format!("小数の桁数は f64 に使います。これは {} です", t()));
                                }
                                if f.radix.is_some() && !int {
                                    return err(e.span, format!("16進などの表示は整数に使います。これは {} です", t()));
                                }
                                if f.zero && !int && !float {
                                    return err(e.span, format!("0 で埋められるのは数だけです。これは {} です", t()));
                                }
                                H::Method(M::Fmt(*f), vec![self.shown(e)?], e.span)
                            }
                        });
                    }
                    val(H::Fmt(v), Ty::String)
                }
            },
            E::Var(_) if let Some(w) = &want
                && let Some(c) = self.cast(e)
                && let E::Var(n) = &c.k
                && self.unref(&self.vars[self.lookup(n).unwrap()].ty) == self.unref(w) =>
            {
                return self.expr_in(&c, want.as_ref());
            }
            E::Var(x) => {
                let Some(i) = self.lookup(x) else {
                    // 展開の中の名前で、変数でなければ、外の関数や定数
                    let x = &unmark(x).to_string();
                    if x == "None" {
                        let t = self.inf.var();
                        return Ok(val(H::Const(Value::None), Ty::Opt(rc(t))));
                    }
                    if let Some(k) = self.tps.iter().position(|t| t.name == *x && t.num.is_some()) {
                        // 型の引数に書いた数
                        let t = self.tps[k].num.clone().unwrap();
                        return match self.inf.get(&self.targs[k]) {
                            Ty::N(n) => Ok(val(H::Const(Value::Int(n)), t)),
                            Ty::Param(_) => Ok(val(unit_h(), t)),
                            Ty::Rt(i) => Ok(val(H::Read(Place { root: Root::Slot(i, span), proj: vec![] }), t)),
                            _ => err_help(span, format!("{x} の値が決まりません"), "型の引数を書きます"),
                        };
                    }
                    if let Some(c) = self.ts.consts.get(x).cloned() {
                        return self.use_const(&c, Default::default(), span);
                    }
                    if let (false, "print" | "min" | "max") = (self.funcs.contains_key(x), x.as_str()) {
                        // 値として渡すときは、|a| print(a) や |a, b| min(a, b) と同じ
                        let names: &[&str] = if x == "print" { &[" a"] } else { &[" a", " b"] };
                        let ps: Vec<_> = names.iter().map(|n| (Pat { k: P::Bind(n.to_string(), false), span }, None)).collect();
                        let args = names.iter().map(|n| Expr { k: E::Var(n.to_string()), span }).collect();
                        let body = Expr { k: E::Call(String::new(), x.clone(), vec![], args), span };
                        return self.closure(&ps, &body, span, want.as_ref());
                    }
                    if let Some(v) = self.funcs.get(x) {
                        if v.len() > 1 {
                            return err_help(span, format!("{x} は引数の型で呼び分けるので、そのままでは値にできません"), format!("|x| {x}(x) のように包みます"));
                        }
                        return self.fn_value(v[0], span);
                    }
                    // フィールドの無い型の値は、名前だけ書く
                    let ty = match self.ts.names.get(x) {
                        Some(Named::Adt(i)) => !self.ts.adts[*i].is_enum,
                        _ => x == "Self",
                    };
                    if ty {
                        return self.new_value(None, x, &[], &[], None, span, want.as_ref());
                    }
                    return err(span, format!("{x} が見つかりません"));
                };
                if self.uninit.contains(&i) {
                    return err_help(span, format!("{x} にまだ値が入っていないかもしれません"), "どの経路を通っても、使う前に入れておきます");
                }
                let v = self.vars[i].clone();
                if i < self.outer {
                    // クロージャの外の変数は、借りて読むだけ
                    self.caps.insert(i);
                    let p = Place { root: Root::Slot(i, span), proj: vec![] };
                    let R::Pl { p, ty, .. } = self.peel(p, v.ty, Via::Shared, false, String::new()) else { unreachable!() };
                    return Ok(R::Pl { p, ty, via: Via::Shared, mutable: false, name: format!("外の変数 {x}") });
                }
                self.peel(Place { root: Root::Slot(i, span), proj: vec![] }, v.ty, Via::Own, v.mutable, x.clone())
            }
            E::New(q, n, ts, inits, base) => self.new_value(q.as_deref(), n, ts, inits, base.as_deref(), span, want.as_ref())?,
            E::Dot(n, args) => self.dot(n, args, span, want.as_ref())?,
            E::Closure(ps, body, _) => self.closure(ps, body, span, want.as_ref())?,
            E::Named(..) | E::Spread(_) => return err(span, "この書き方は、関数の引数の中だけで使えます"),
            E::CallV(f, args) => self.call_value(f, args, span)?,
            E::MapLit(n, v) if n == "Map" => self.map_lit(v, span, want.as_ref())?,
            E::MapLit(n, v) => {
                let v = v.iter().map(|(k, x)| Expr { span: k.span.to(x.span), k: E::Tup(vec![k.clone(), x.clone()]) }).collect();
                self.from_list(n, "FromPairs", "from_pairs", E::List("Vec".into(), v), span)?
            }
            E::Path(t, m) => match (IntTy::parse(t), m.as_str()) {
                (None, _) if t == "f64" && let Some(x) = crate::builtin::float(m) => val(H::Const(Value::F64(x)), Ty::F64),
                (None, _) if let Some(r) = self.path_value(t, m, span)? => r,
                (Some(i), "MAX") => val(H::Const(Value::Int(i.range().1)), Ty::Int(i)),
                (Some(i), "MIN") => val(H::Const(Value::Int(i.range().0)), Ty::Int(i)),
                _ if let Some(r) = self.path_value(t, m, span)? => r,
                _ => return err(span, format!("{t}::{m} が見つかりません")),
            },
            E::Tup(v) => {
                let ws = match &want {
                    Some(Ty::Tup(w)) if w.len() == v.len() => Some(w.clone()),
                    _ => None,
                };
                let (mut hs, mut ts) = (vec![], vec![]);
                for (i, e) in v.iter().enumerate() {
                    let (h, t) = self.val(e, ws.as_ref().map(|w| &w[i]))?;
                    hs.push(h);
                    ts.push(t);
                }
                val(if hs.is_empty() { unit_h() } else { H::Tup(hs) }, Ty::Tup(ts))
            }
            E::Fill(n, v, z) if !matches!(n.as_str(), "" | "Vec" | "Deque" | "Set") => self.from_list(n, "FromList", "from_list", E::Fill("Vec".into(), v.clone(), z.clone()), span)?,
            E::FillFn(n, x, v, z) if !matches!(n.as_str(), "" | "Vec" | "Deque" | "Set") => self.from_list(n, "FromList", "from_list", E::FillFn("Vec".into(), x.clone(), v.clone(), z.clone()), span)?,
            E::Index(a, i) if matches!(&a.k, E::Var(x) if self.lookup(x).is_none() && !self.ts.consts.contains_key(x) && self.ts.names.contains_key(x)) => {
                let E::Var(x) = &a.k else { unreachable!() };
                self.from_list(x, "FromList", "from_list", E::List("Vec".into(), vec![(**i).clone()]), span)?
            }
            E::List(n, v) if !matches!(n.as_str(), "" | "Vec" | "Deque" | "Set") => self.from_list(n, "FromList", "from_list", E::List("Vec".into(), v.clone()), span)?,
            E::List(n, v) if n == "Set" => self.set_lit(v, span, want.as_ref())?,
            E::List(n, v) => {
                let t = match &want {
                    Some(w) => self.elem(w),
                    None => None,
                };
                let (hs, t) = match t {
                    Some(t) => (v.iter().map(|e| self.to(e, &t)).collect::<Res<_>>()?, t),
                    None => self.mixed(v)?,
                };
                val(H::List(hs), row(n, t))
            }
            E::Fill(name, v, n) => {
                let w = want.as_ref().and_then(|w| self.elem(w));
                let (h, t) = self.val(v, w.as_ref())?;
                let n = self.int(n)?;
                val(H::Fill(b(h), b(n), span), row(name, t))
            }
            E::FillFn(name, x, v, n) => {
                let n = self.int(n)?;
                let w = want.as_ref().and_then(|w| self.elem(w));
                let (r, s) = self.inner(|c| {
                    let i = c.declare(x, USIZE, false, span);
                    let (h, t) = c.val(v, w.as_ref())?;
                    Ok(val(H::FillFn(i, b(h), b(n), span), row(name, t)))
                })?;
                self.raise(s, "[|x| .. ; n]", span);
                r
            }
            E::Neg(a) => {
                if let E::Int(n, s) = &a.k {
                    // -128i8 のように、符号を付けて初めて収まる値
                    let t = match (s, &want) {
                        (Some(s), _) => Ty::Int(IntTy::parse(s).unwrap()),
                        (None, Some(t @ Ty::Int(_))) => t.clone(),
                        _ => self.inf.ivar(),
                    };
                    return Ok(R::Val { h: H::Const(Value::Int(-n)), ty: t, wild: true, lit: false });
                }
                let r = self.expr(a, want.as_ref())?;
                let r = match self.operator("neg", "Neg", r, &[], span)? {
                    Ok(r) => return Ok(r),
                    Err(r) => r,
                };
                let (h, t) = self.num(r, a.span)?;
                let wild = t != Ty::F64;
                R::Val { h: H::Neg(b(h)), ty: t, wild, lit: false }
            }
            E::Not(a) => {
                let r = self.expr(a, want.as_ref())?;
                let r = match self.operator("not", "Not", r, &[], span)? {
                    Ok(r) => return Ok(r),
                    Err(r) => r,
                };
                let (h, t) = self.raw(r, a.span)?;
                let t = self.unref(&t);
                match t {
                    Ty::Bool | Ty::Never => val(H::Not(b(h)), Ty::Bool),
                    Ty::Int(_) | Ty::IVar(_) => {
                        let id = self.id(&t, span);
                        val(H::BitNot(b(h), id), t)
                    }
                    t => return err(a.span, format!("! は bool か整数に使います。これは {} です", self.show(&t))),
                }
            }
            E::Ref(a, false) => match self.expr(a, want.as_ref().and_then(|w| match (w, &a.k) {
                // `&["a", "b"]` の中身も、求められた型に合わせる
                (Ty::Ref(t), E::List(..) | E::Fill(..) | E::FillFn(..) | E::MapLit(..) | E::Tup(_)) => Some(if let Ty::Slice(e) = self.inf.get(t) { Ty::Arr(e) } else { (**t).clone() }),
                _ => None,
            }).as_ref())? {
                R::Pl { p, ty, .. } => {
                    if let (E::Index(_, i), true) = (&a.k, self.elem(&ty).is_some())
                        && matches!(i.k, E::Range(..)) {
                            return Ok(val(H::Read(p), Ty::Ref(rc(ty))));
                        }
                    val(H::Read(p), Ty::Ref(rc(ty)))
                }
                r => {
                    let (h, t) = self.value(r, a.span)?;
                    match self.inf.get(&t) {
                        t @ Ty::Ref(_) => val(h, t),
                        t => val(h, Ty::Ref(rc(t))),
                    }
                }
            },
            E::Ref(a, true) => {
                let (p, t) = self.place_mut(a)?;
                self.no_range(&p, span)?;
                val(H::RefMut(p), Ty::Mut(rc(t)))
            }
            E::Bin(op, x, y) => self.bin(*op, x, y, span, want.as_ref())?,
            E::Index(a, i) => {
                let (mut p, t, via, mutable, name) = self.place_of(a)?;
                if let Ty::Map(k, v) = self.inf.get(&t) {
                    let k = self.map_index(&k, i)?;
                    self.push_proj(&mut p, k, span)?;
                    return Ok(self.peel(p, (*v).clone(), via, mutable, name));
                }
                if self.has_base(&t, "Index") {
                    let t = self.inf.get(&t);
                    return self.user_method(R::Pl { p, ty: t.clone(), via, mutable, name }, &t, "index", &[], std::slice::from_ref(i), span, false);
                }
                let Some(el) = self.elem(&t) else {
                    if Self::has_methods(&self.inf.get(&t)) {
                        return err_help(span, format!("{} に [ ] は使えません", self.show(&t)), "has Index<添字の型, 中身の型> を付けて、index を書きます");
                    }
                    let help = if matches!(self.inf.get(&t), Ty::String | Ty::Str) { "文字列は .chars() か .bytes() で配列にしてから使います" } else { "添字を使えるのは配列です" };
                    return err_help(span, format!("{} に [ ] は使えません", self.show(&t)), help);
                };
                if let E::Range(lo, hi, incl) = &i.k {
                    let lo = self.int(lo)?;
                    let hi = match hi {
                        Some(h) => self.int(h)?,
                        None => H::Const(Value::None),
                    };
                    let r = H::Method(M::Slice, vec![H::Read(p), lo, hi, H::Const(Value::Bool(*incl))], span);
                    return Ok(val(r, Ty::Ref(rc(Ty::Slice(rc(el))))));
                }
                let i = self.int(i)?;
                self.push_proj(&mut p, Proj::Index(i, span), span)?;
                self.peel(p, el, via, mutable, name)
            }
            E::Field(a, i) => {
                let (mut p, t, via, mutable, name) = self.place_of(a)?;
                let Ty::Tup(v) = self.inf.get(&t) else {
                    return err(span, format!("{} に .{i} はありません", self.show(&t)));
                };
                let Some(t) = v.get(*i) else { return err(span, format!("組の要素は {} 個なので、.{i} はありません", v.len())) };
                self.push_proj(&mut p, Proj::Field(*i), span)?;
                self.peel(p, t.clone(), via, mutable, name)
            }
            E::Member(a, m) => {
                let (mut p, t, via, mutable, name) = self.place_of(a)?;
                let t = self.inf.get(&t);
                if let Some(c) = self.cast(a)
                    && !matches!(self.attempt(|s| s.field(&t, m, span)), Ok(Some(_)))
                {
                    return self.expr_in(&Expr { k: E::Member(Box::new(c), m.clone()), span }, want.as_ref());
                }
                if let Some((k, ft)) = self.field(&t, m, span)? {
                    self.push_proj(&mut p, Proj::Field(k), span)?;
                    return Ok(self.peel(p, ft, via, mutable, name));
                }
                if m == "len" {
                    if self.elem(&t).is_none() && !matches!(self.inf.get(&t), Ty::String | Ty::Str | Ty::Map(..) | Ty::Set(_)) {
                        return err(span, format!("{} に len はありません", self.show(&t)));
                    }
                    return Ok(val(H::Len(p), USIZE));
                }
                return err_help(span, format!("{} に {m} はありません", self.show(&t)), format!("メソッドなら {m}() と書きます"));
            }
            E::Method(a, m, ts, args) => match self.cast(a) {
                Some(c) if self.attempt(|s| s.method(a, m, ts, args, span, want.as_ref())).is_err() => self.method(&c, m, ts, args, span, want.as_ref())?,
                _ => self.method(a, m, ts, args, span, want.as_ref())?,
            },
            E::Call(q, f, ts, args) => self.call(q, f, ts, args, span, want.as_ref())?,
            // `if f() |Ok(x)| { .. }` は、失敗を無視すると書いたことになるので、else を省ける
            E::If(c, Some(Pat { k: P::Con(None, n, PArgs::Tup(v)), .. }), t, f) if n == "Ok" && v.len() == 1 => {
                let t = Expr { k: E::Block(t.clone()), span: t.span };
                let f = f.as_ref().map_or_else(|| nothing(span), |f| (**f).clone());
                let k = on_err(c, v[0].clone(), t, None, f);
                return self.expr_in(&Expr { k, span }, want.as_ref());
            }
            E::While(c, Some(Pat { k: P::Con(None, n, PArgs::Tup(v)), .. }), body, f, label) if n == "Ok" && v.len() == 1 => {
                let t = Expr { k: E::Block(body.clone()), span: body.span };
                let f = f.as_ref().map_or_else(|| nothing(span), |f| (**f).clone());
                let e = while_err(c, v[0].clone(), t, None, f, label.clone(), span);
                return self.expr_in(&e, want.as_ref());
            }
            E::If(_, Some(_), _, Some(f)) | E::While(_, Some(_), _, Some(f), _) if matches!(&f.k, E::Block(b) if b.stmts.is_empty() && b.last.is_none()) => {
                return err_help(f.span, "中身の無い else { } は要りません", "Option ならそのまま消します。失敗を無視するなら |Ok(x)| のように受けます");
            }
            E::If(c, Some(p), t, Some(f)) if self.only_fails(c) => {
                let t = Expr { k: E::Block(t.clone()), span: t.span };
                let k = on_err(c, p.clone(), t, Some(Pat { k: P::Wild, span: f.span }), (**f).clone());
                return self.expr_in(&Expr { k, span }, want.as_ref());
            }
            E::While(c, Some(p), body, Some(f), label) if self.only_fails(c) => {
                let t = Expr { k: E::Block(body.clone()), span: body.span };
                let e = while_err(c, p.clone(), t, Some(Pat { k: P::Wild, span: f.span }), (**f).clone(), label.clone(), span);
                return self.expr_in(&e, want.as_ref());
            }
            E::If(c, p, t, f) => {
                let ((head, patb), names) = self.head(c, p.as_ref())?;
                let before = self.uninit.clone();
                let Some(f) = f else {
                    let t = self.scoped(|s| {
                        s.scopes.last_mut().unwrap().extend(names);
                        Ok((s.bind_head(patb)?, s.block(t, Some(&unit()))?.0))
                    })?;
                    self.uninit = before;
                    return Ok(val(if_h(head, t, unit_h()), unit()));
                };
                let ((ph, th), tt) = self.scoped(|s| {
                    s.scopes.last_mut().unwrap().extend(names);
                    let p = s.bind_head(patb)?;
                    let (h, tt) = s.block(t, want.as_ref())?;
                    Ok(((p, h), tt))
                })?;
                let after_t = std::mem::replace(&mut self.uninit, before);
                let t1 = self.inf.get(&tt);
                let w = want.clone().or_else(|| (t1 != Ty::Never).then(|| t1.clone()));
                let (fh, ft) = self.val(f, w.as_ref())?;
                let ft = self.inf.get(&ft);
                self.merge(after_t, t1 == Ty::Never, ft == Ty::Never);
                val(if_h(head, (ph, th), fh), if t1 == Ty::Never { ft } else { t1 })
            }
            E::Cond(cs, els) => {
                let Some(els) = els else { return err_help(span, "else がありません", "どれにも当てはまらない場合を else => で書きます") };
                let mut arms = vec![];
                let mut ty = want.clone();
                let (mut all, mut before) = (vec![], self.uninit.clone());
                for (c, e) in cs {
                    arms.push(self.scoped(|s| {
                        let c = s.test(c)?;
                        before = s.uninit.clone();
                        Ok((Some(c), s.arm(e, &mut ty, &mut all)?))
                    })?);
                    self.uninit = before.clone();
                }
                let mut h = self.arm(els, &mut ty, &mut all)?;
                self.merge_all(all, before);
                for (c, e) in arms.into_iter().rev() {
                    h = H::If(b(c.unwrap()), b(e), b(h));
                }
                val(h, ty.unwrap_or(Ty::Never))
            }
            E::Match(s, arms) => self.match_(s, arms, span, want)?,
            E::Rest => self.rest(want)?,
            E::Block(bl) => {
                let (h, t) = self.block(bl, want.as_ref())?;
                val(h, t)
            }
            E::While(c, p, body, els, label) => {
                let before = self.uninit.clone();
                let ((head, patb), names) = self.head(c, p.as_ref())?;
                let after_cond = self.uninit.clone();
                let bt = els.as_ref().map(|_| want.clone().unwrap_or_else(|| self.inf.var()));
                let id = self.loops.len();
                self.loops.push(Loop { label: label.clone(), ty: bt.clone(), broke: false });
                let (ph, bh) = self.scoped(|s| {
                    s.scopes.last_mut().unwrap().extend(names);
                    let p = s.bind_head(patb)?;
                    Ok((p, s.block(body, Some(&unit()))?.0))
                })?;
                let broke = self.loops.pop().unwrap().broke;
                self.uninit = if matches!(c.k, E::Bool(true)) && !broke { after_cond } else { before };
                let eh = match (els, &bt) {
                    (Some(e), Some(t)) => self.to(e, t)?,
                    _ => unit_h(),
                };
                let ty = bt.unwrap_or_else(unit);
                let ty = if matches!(c.k, E::Bool(true)) && !broke { Ty::Never } else { ty };
                val(
                    match ph {
                        Some((opt, p)) => H::WhileBind(b(head), opt, p, b(bh), b(eh), id),
                        None => H::While(b(head), b(bh), b(eh), id),
                    },
                    ty,
                )
            }
            E::Loop(body, label) => {
                let t = want.clone().unwrap_or_else(|| self.inf.var());
                let id = self.loops.len();
                self.loops.push(Loop { label: label.clone(), ty: Some(t.clone()), broke: false });
                let before = self.uninit.clone();
                let (bh, _) = self.block(body, Some(&unit()))?;
                self.uninit = before;
                let broke = self.loops.pop().unwrap().broke;
                val(H::While(b(H::Const(Value::Bool(true))), b(bh), b(unit_h()), id), if broke { t } else { Ty::Never })
            }
            E::For(it, p, body, label) => {
                if let Some(e) = self.for_own(it, p, body, label)? {
                    return self.expr_in(&e, want.as_ref());
                }
                let its: Vec<&Expr> = if let E::Tup(v) = &it.k { v.iter().collect() } else { vec![it] };
                let (mut hs, mut ts) = (vec![], vec![]);
                for e in &its {
                    let (h, t) = self.iter(e)?;
                    hs.push(h);
                    ts.push(t);
                }
                if its.len() > 1 && its.iter().all(|e| matches!(e.k, E::Range(_, None, _))) {
                    return err(it.span, "終わりの無い範囲だけなので、止まりません");
                }
                let before = self.uninit.clone();
                let id = self.loops.len();
                self.loops.push(Loop { label: label.clone(), ty: None, broke: false });
                let t = if ts.len() == 1 { ts.pop().unwrap() } else { Ty::Tup(ts) };
                let (ph, bh) = self.scoped(|s| {
                    let p = s.pat(p, &t, false)?;
                    Ok((p, s.block(body, Some(&unit()))?.0))
                })?;
                self.loops.pop();
                self.uninit = before;
                val(H::For(hs, ph, b(bh), id), unit())
            }
            E::Else(a, bl) => {
                // 失敗しうる式の全体を包む。`Option` なら中身を取り出すところまで
                let (r, mut pend) = self.catching(a)?;
                // `f() else { .. }` は、失敗も、返ってきた値の中身が無いことも、まとめて受ける
                let r = if pend.is_empty() { r } else {
                    let mark = self.pending.len();
                    let r = self.opened(r, a.span)?;
                    pend.extend(self.pending.drain(mark..));
                    r
                };
                let (_, hot) = self.part(pend, &BTreeSet::new());
                let r = self.unwrap_r(r, a.span)?;
                let (h, t) = match &want {
                    Some(w) => (self.coerce(r, w, a.span)?, w.clone()),
                    None => self.value(r, a.span)?,
                };
                let before = self.uninit.clone();
                let (eh, et) = self.block(bl, Some(&t))?;
                self.uninit = before;
                if self.inf.get(&et) != Ty::Never && !self.inf.unify(&et, &t) {
                    return self.mismatch(bl.span, &t, &et);
                }
                val(cool(H::Else(b(warm(h, &hot)), b(eh), bl.span), &hot), t)
            }
            E::ElseMatch(a, arms) => self.else_match(a, arms, span, want.as_ref())?,
            E::As(a, t, wrap) => {
                let to = self.ty(t)?;
                let r = match self.expr(a, None)? {
                    // 読むだけで済むなら、移動しない
                    R::Pl { p, ty, via, mutable, name } if via == Via::Mut || self.inf.copy(&to) == Some(true) => R::Pl { p, ty, via: Via::Shared, mutable, name },
                    r => r,
                };
                let (h, from0) = self.raw(r, a.span)?;
                let from = self.unref(&from0);
                if let (false, Ty::Union(_) | Ty::Adt(..) | Ty::Dyn(..) | Ty::DynT(_)) = (*wrap, &from) {
                    let Some(h) = self.narrow(h, &from, &to, span) else {
                        return err(span, format!("{} が {} になることはありません", self.show(&from), self.show(&to)));
                    };
                    let borrowed = matches!(self.inf.get(&from0), Ty::Ref(_));
                    return Ok(val(h, if borrowed { self.lent(to) } else { to }));
                }
                match (&from, &to) {
                    (Ty::Int(_) | Ty::IVar(_) | Ty::Math, Ty::Int(_)) if *wrap => {
                        let id = self.id(&to, span);
                        val(H::Reinterpret(b(h), id, span), to)
                    }
                    _ if *wrap => return err_help(span, format!("as% は整数どうしだけです。これは {} から {} です", self.show(&from), self.show(&to)), "小数との変換は as を使います"),
                    (Ty::Int(_) | Ty::IVar(_) | Ty::Math, Ty::F64) => val(H::ToF(b(h)), Ty::F64),
                    (Ty::F64, Ty::Int(_)) => {
                        let id = self.id(&to, span);
                        val(H::Fit(b(H::ToInt(b(h), a.span)), id, span), to)
                    }
                    (Ty::Int(_) | Ty::IVar(_) | Ty::Math, Ty::Int(_)) => {
                        let id = self.id(&to, span);
                        val(H::Fit(b(h), id, span), to)
                    }
                    (Ty::F64, Ty::F64) => val(h, to),
                    (Ty::Char, Ty::Int(_)) => {
                        let id = self.id(&to, span);
                        val(H::Fit(b(H::Method(M::Code, vec![h], span)), id, span), to)
                    }
                    (Ty::Int(IntTy { signed: false, bits: ..=8, .. }), Ty::Char) => val(H::Method(M::Ext(crate::builtin::X::ToChar), vec![h], span), to),
                    (Ty::Int(_) | Ty::IVar(_), Ty::Char) => return err_help(span, format!("{} には、文字にならない番号もあります", self.show(&from)), "char::from_u32(n) を使うと、Option<char> で受けられます"),
                    _ => return err(span, format!("{} は {} に変換できません", self.show(&from), self.show(&to))),
                }
            }
            E::Is(a, p) => val(self.scoped(|s| s.is_(a, p, span))?, Ty::Bool),
            E::Range(lo, hi, incl) => {
                let (lr, hr) = (self.expr(lo, None)?, hi.as_ref().map(|h| self.expr(h, None)).transpose()?);
                let (l, lt) = self.num(lr, lo.span)?;
                let (h, t) = match (hr, hi) {
                    (Some(r), Some(e)) => {
                        let (h, ht) = self.num(r, e.span)?;
                        (Some(b(h)), self.join(&lt, &ht))
                    }
                    _ => (None, lt),
                };
                if t == Ty::F64 || t == Ty::Math {
                    return err(span, "範囲の両端は、同じ整数の型にします");
                }
                let id = self.id(&t, span);
                self.negative(&l, id, lo.span);
                val(H::Range(b(l), h, *incl, id, span), Ty::Range(rc(t)))
            }
            E::Break(l, v) => {
                let i = self.find_loop(l.as_deref(), span)?;
                self.loops[i].broke = true;
                let h = match (v, self.loops[i].ty.clone()) {
                    (Some(v), Some(t)) => self.to(v, &t)?,
                    (Some(v), None) => return err_help(v.span, "このループは値を返せません", "while なら else { .. } を付けると返せます"),
                    (None, Some(t)) => {
                        if !self.inf.unify(&t, &unit()) {
                            return self.mismatch(span, &t, &unit());
                        }
                        unit_h()
                    }
                    (None, None) => unit_h(),
                };
                val(H::Break(i, b(h)), Ty::Never)
            }
            E::Continue(l) => val(H::Continue(self.find_loop(l.as_deref(), span)?), Ty::Never),
            E::Return(v) => {
                if !self.can_return {
                    return err(span, "ここでは return を使えません");
                }
                let r = self.ret.clone();
                let h = match v {
                    Some(v) => self.to(v, &r)?,
                    None if is_unit(&self.inf.get(&r)) => unit_h(),
                    None => return err(span, format!("{} を返す関数なので、値が要ります", self.show(&r))),
                };
                val(H::Return(b(h)), Ty::Never)
            }
            E::Try(a) => self.try_(a, span)?,
            E::Fail(a, mark) => {
                let (h, t) = self.val(a, None)?;
                let t = self.inf.get(&t);
                let many = if let Ty::Union(v) = &t { v.to_vec() } else { vec![t.clone()] };
                if many.iter().all(|t| matches!(t, Ty::Adt(i, _) if self.ts.adts[*i].is_error)) {
                    self.leaves(span, "fail")?;
                    let many: Vec<usize> = many.iter().filter_map(|t| if let Ty::Adt(i, _) = t { Some(*i) } else { None }).collect();
                    let level = self.throw(a, &h, &many, *mark);
                    return Ok(val(H::Fail(b(h), span, level), Ty::Never));
                }
                let Ty::Adt(..) = t else { return err_help(a.span, format!("fail で返せるのは error の値だけです。これは {} です", self.show(&t)), "error NotFound { .. } のように宣言します") };
                return err_help(a.span, format!("{} は error ではありません", self.show(&t)), format!("struct ではなく error {} {{ .. }} と宣言します", self.show(&t)));
            }
            E::Unreachable => val(H::Assert(b(H::Const(Value::Bool(false))), span), Ty::Never),
        })
    }
    fn unref(&self, t: &Ty) -> Ty {
        match self.inf.get(t) {
            Ty::Ref(t) | Ty::Mut(t) => self.unref(&t),
            t => t,
        }
    }
    fn unwrap_r(&mut self, r: R, span: Span) -> Res<R> {
        let wild = matches!(r, R::Val { wild: true, .. });
        let (h, t) = self.raw(r, span)?;
        Ok(match self.inf.get(&t) {
            Ty::Opt(t) => val(H::Unwrap(b(h), span), (*t).clone()),
            t => R::Val { h, ty: t, wild, lit: false },
        })
    }
    fn find_loop(&self, l: Option<&str>, span: Span) -> Res<usize> {
        if self.loops.is_empty() {
            return err(span, "ループの外では使えません");
        }
        match l {
            None => Ok(self.loops.len() - 1),
            Some(l) => match self.loops.iter().rposition(|x| x.label.as_deref() == Some(l)) {
                Some(i) => Ok(i),
                None => err(span, format!("{l} という名前のループはありません")),
            },
        }
    }

    /// 自作の型の `B[1, 2]` と `B["a": 1]`。`B::from_list(Vec[1, 2])` などと同じ
    fn from_list(&mut self, n: &str, tr: &str, f: &str, list: E, span: Span) -> Res<R> {
        let has = match self.ts.names.get(n) {
            Some(Named::Adt(i)) => self.has_base(&Ty::Adt(*i, Rc::default()), tr),
            _ => false,
        };
        if !has {
            let of = if tr == "FromList" { "<中身の型>" } else { "<キーの型, 値の型>" };
            return err_help(span, format!("{n} は [ ] の形では作れません"), format!("has {tr}{of} を付けて、{f} を書きます"));
        }
        self.expr(&Expr { k: E::Call(n.into(), f.into(), vec![], vec![Expr { k: list, span }]), span }, None)
    }
    /// 文字列に直せる値。
    fn shown(&mut self, e: &Expr) -> Res<H> {
        let (h, t) = match self.expr(e, None)? {
            R::Pl { p, ty, .. } => (H::Read(p), ty),
            r => self.raw(r, e.span)?,
        };
        // 型の引数なら、実際の型が決まってからもう一度読むので、そのときに調べる
        let t = self.inf.full(&t);
        if self.sel_of("Show").is_some() && Self::has_methods(&self.unref(&t)) && !t.any(&|t| matches!(t, Ty::Param(_))) {
            self.need(&t, "Show", e.span, "文字列にできない型です");
        }
        Ok(h)
    }
    /// 大小を比べるときに、自分で書いた `cmp` を呼ぶかもしれない型か
    fn ordered(&self, t: &Ty) -> bool {
        let plain = matches!(self.inf.get(t), Ty::Int(_) | Ty::IVar(_) | Ty::Math | Ty::F64 | Ty::Bool | Ty::Char | Ty::String | Ty::Str);
        !plain && (0..self.ts.adts.len()).any(|i| self.own_order(i))
    }

    /// `if` などの条件。`&&` と `||` は、片側ずつ印を付ける
    fn test(&mut self, e: &Expr) -> Res<H> {
        // `a is Some(x) && x > 2` の x は、右側と、条件が成り立った先で使える
        if let E::Bin(Op::And, x, y) = &e.k {
            return Ok(H::Bin(Op::And, b(self.test(x)?), b(self.test(y)?), e.span));
        }
        if let E::Is(a, p) = &e.k {
            let h = self.is_(a, p, e.span)?;
            return Ok(if self.lint { H::Cond(b(h), e.span) } else { h });
        }
        let h = self.to(e, &Ty::Bool)?;
        Ok(if self.lint && !matches!(e.k, E::Bin(Op::And | Op::Or, ..)) { H::Cond(b(h), e.span) } else { h })
    }
    /// `a is p`。取り出した変数は、今の `{ }` に入れる
    fn is_(&mut self, a: &Expr, p: &Pat, span: Span) -> Res<H> {
        if let P::Con(None, n, PArgs::Tup(_)) = &p.k
            && (n == "Ok" || n == "Err")
        {
            let arm = |pat, is| Arm { pat, guard: None, bind: None, body: Expr { k: E::Bool(is), span }, span, any: vec![] };
            let arms = [arm(Some(p.clone()), true), arm(None, false)];
            let n = self.vars.len();
            let all = Expr { k: E::Match(Box::new(a.clone()), arms.to_vec()), span };
            let plain = self.attempt(|s| {
                s.expr_in(&all, None)?;
                Ok(!s.vars[n..].iter().any(|v| v.at.is_some_and(|s| p.span.lo <= s.lo && s.hi <= p.span.hi)))
            });
            if !matches!(plain, Ok(false)) {
                // 変数を取り出していなければ、`match` と同じ
                let r = self.expr_in(&all, None)?;
                return Ok(self.value(r, span)?.0);
            }
            let (r, _, _) = self.subject(a, &arms)?;
            let from = self.soft.take();
            let (h, t) = self.value(r, a.span)?;
            let t = self.unref(&t);
            let q = self.pat_via(p, &t, true, Via::Own)?;
            for k in n..self.vars.len() {
                if self.holds_error(&self.vars[k].ty.clone()) {
                    self.vars[k].errs = from.clone();
                }
            }
            return Ok(H::Is(b(h), q));
        }
        // `x is B` と確かめた先では、x を B としても使える。入れ替えられる変数は、後で変わるかもしれないので除く
        let mut p = p.clone();
        let mut own = None;
        if let (E::Var(x), P::Ty(te, q)) = (&a.k, &p.k)
            && matches!(q.k, P::Wild)
            && self.const_pat(&p).is_none()
            && let Some(i) = self.lookup(x)
            && (!self.vars[i].mutable || matches!(self.inf.get(&self.vars[i].ty), Ty::Ref(_) | Ty::Mut(_)))
        {
            own = Some(format!(" is {i}"));
            p.k = P::Ty(te.clone(), Box::new(Pat { k: P::Bind(own.clone().unwrap(), false), span: q.span }));
        }
        let (pl, t, via, ..) = self.place_of(a)?;
        let n = self.vars.len();
        let via = if via == Via::Mut { Via::Mut } else { Via::Shared };
        let q = self.pat_via(&p, &t, true, via)?;
        if own.is_some() {
            self.vars[n..].iter_mut().for_each(|v| v.at = None);
        }
        let h = if via == Via::Mut && self.vars[n..].iter().any(|v| matches!(v.ty, Ty::Mut(_))) { H::RefMut(pl) } else { H::Read(pl) };
        Ok(H::Is(b(h), q))
    }
    /// `x is B` と確かめた後なら、B としての x
    fn cast(&self, e: &Expr) -> Option<Expr> {
        let E::Var(x) = &e.k else { return None };
        let n = format!(" is {}", self.lookup(x)?);
        self.lookup(&n).map(|_| Expr { k: E::Var(n), span: e.span })
    }
    /// エラーで失敗する式か。`else { .. }` は、`else |_| { .. }` と同じになる
    fn only_fails(&mut self, c: &Expr) -> bool {
        self.attempt(|s| Ok(!s.catching(c)?.1.is_empty())).unwrap_or(false)
    }
    /// 条件と、そこで取り出した変数
    #[allow(clippy::type_complexity)]
    fn head(&mut self, c: &Expr, p: Option<&Pat>) -> Res<((H, Option<(bool, Pat, Ty)>), HashMap<String, usize>)> {
        self.scoped(|s| {
            let h = s.cond(c, p)?;
            Ok((h, s.scopes.last().unwrap().clone()))
        })
    }
    /// 条件。`|x|` が付くときは、取り出す前の値と、`Option` かどうかと、中身の型を返す。
    fn cond(&mut self, c: &Expr, p: Option<&Pat>) -> Res<(H, Option<(bool, Pat, Ty)>)> {
        let Some(p) = p else { return Ok((self.test(c)?, None)) };
        let r = self.expr(c, None)?;
        let r = self.opened(r, c.span)?;
        let (h, t) = self.value(r, c.span)?;
        // `if o |x|` は移動して取り出す。`if &o |x|` なら借りるので、中身は参照になる
        let t = match self.inf.get(&t) {
            Ty::Ref(x) => match self.inf.get(&x) {
                Ty::Opt(x) => Ty::Opt(rc(self.lent((*x).clone()))),
                _ => t,
            },
            Ty::Mut(x) => match self.inf.get(&x) {
                Ty::Opt(x) => Ty::Opt(rc(Ty::Mut(x))),
                _ => t,
            },
            t => t,
        };
        Ok(match self.inf.get(&t) {
            Ty::Opt(t) => (h, Some((true, p.clone(), (*t).clone()))),
            Ty::Bool => return err_help(p.span, "bool には取り出す中身がありません", "|..| を外します"),
            t => (h, Some((false, p.clone(), t))),
        })
    }

    /// `cond` が返したパターンを、今の範囲に宣言する。
    fn bind_head(&mut self, p: Option<(bool, Pat, Ty)>) -> Res<Option<(bool, PatH)>> {
        let Some((opt, p, t)) = p else { return Ok(None) };
        Ok(Some((opt, self.pat(&p, &t, true)?)))
    }

    /// `has Iter<T>` の型の `for`。`while it.next() |x| { .. }` に直す
    fn for_own(&mut self, it: &Expr, p: &Pat, body: &Block, label: &Option<String>) -> Res<Option<Expr>> {
        if let E::Tup(_) | E::Range(..) = it.k {
            return Ok(None);
        }
        let Ok(t) = self.attempt(|c| {
            let r = c.expr(it, None)?;
            Ok(c.value(r, it.span)?.1)
        }) else { return Ok(None) };
        if matches!(self.inf.get(&t), Ty::Ref(_)) || !self.has_base(&self.unref(&t), "Iter") {
            return Ok(None);
        }
        let (span, own) = (it.span, !matches!(self.inf.get(&t), Ty::Mut(_)));
        let name = |s: &str| Expr { k: E::Var(s.into()), span };
        let bind = |p: Pat, e: Expr| Stmt { span: p.span, k: S::Let(p, None, Some(e)) };
        let mut inner = body.clone();
        inner.stmts.insert(0, bind(p.clone(), name(" item")));
        let next = Expr { k: E::Method(Box::new(name(" iter")), "next".into(), vec![], vec![]), span };
        let item = Pat { k: P::Bind(" item".into(), false), span: p.span };
        let all = Expr { k: E::While(Box::new(next), Some(item), inner, None, label.clone()), span: span.to(body.span) };
        let first = bind(Pat { k: P::Bind(" iter".into(), own), span }, it.clone());
        Ok(Some(Expr { span: all.span, k: E::Block(Block { span: all.span, stmts: vec![first, Stmt { span: all.span, k: S::Expr(all) }], last: None }) }))
    }
    /// `for` で回すもの。所有権の扱いは、書いた人が選ぶ。
    /// `xs` は移動して中身をもらい、`&xs` は借り、`&mut xs` は中身を書き換えられる。
    fn iter(&mut self, e: &Expr) -> Res<(H, Ty)> {
        let r = self.expr(e, None)?;
        let (h, t) = self.value(r, e.span)?;
        let t = self.inf.get(&t);
        let (inner, via) = match &t {
            Ty::Ref(x) => (self.inf.get(x), Via::Shared),
            Ty::Mut(x) => (self.inf.get(x), Via::Mut),
            _ => (t.clone(), Via::Own),
        };
        match &inner {
            Ty::Range(x) | Ty::Pad(x) if via != Via::Mut => return Ok((h, (**x).clone())),
            Ty::String | Ty::Str => return err_help(e.span, "文字列はそのままでは繰り返せません", ".chars() か .bytes() を使います"),
            _ => {}
        }
        if let Ty::Map(k, v) = &inner {
            let (k, v) = ((**k).clone(), (**v).clone());
            return Ok((h, Ty::Tup(match via {
                Via::Own => vec![k, v],
                Via::Shared => vec![self.lent(k), self.lent(v)],
                Via::Mut => vec![self.lent(k), Ty::Mut(rc(v))],
            })));
        }
        if let (Ty::Set(k), true) = (&inner, via != Via::Mut) {
            let k = (**k).clone();
            return Ok((h, if via == Via::Own { k } else { self.lent(k) }));
        }
        let Some(el) = self.elem(&inner) else {
            return if self.has_base(&inner, "Iter") {
                err_help(e.span, format!("ここでは {} を回せません", self.show(&t)), "has Iter の型は、1つだけを、そのままか &mut を付けて for に渡します")
            } else if Self::has_methods(&inner) {
                err_help(e.span, format!("{} は for で回せません", self.show(&t)), "has Iter<中身の型> を付けて、next を書きます")
            } else {
                err(e.span, format!("{} は for で回せません", self.show(&t)))
            };
        };
        Ok((h, match via {
            Via::Own => el,
            Via::Shared => self.lent(el),
            Via::Mut => Ty::Mut(rc(el)),
        }))
    }

    // ---- 分岐 ----
    /// 分岐の1つを読む。最初に決まった型に、後の腕を合わせる。
    fn arm(&mut self, e: &Expr, ty: &mut Option<Ty>, all: &mut Vec<BTreeSet<usize>>) -> Res<H> {
        let (h, t) = self.val(e, ty.as_ref())?;
        let t = self.inf.get(&t);
        if t != Ty::Never {
            all.push(self.uninit.clone());
            ty.get_or_insert(t);
        }
        Ok(h)
    }
    fn merge(&mut self, other: BTreeSet<usize>, other_never: bool, this_never: bool) {
        match (other_never, this_never) {
            (true, _) => {}
            (false, true) => self.uninit = other,
            _ => self.uninit.extend(other),
        }
    }
    fn merge_all(&mut self, all: Vec<BTreeSet<usize>>, before: BTreeSet<usize>) {
        self.uninit = if all.is_empty() { before } else { all.into_iter().flatten().collect() };
    }

    /// 腕を読む。`whole` があれば、受けきれていない場合をそこでのエラーにする。2つ目は、対象から移動するものがあるか
    #[allow(clippy::type_complexity)]
    fn rows(&mut self, arms: &[Arm], t: &Ty, via: Via, ty: &mut Option<Ty>, all: &mut Vec<BTreeSet<usize>>, whole: Option<Span>) -> Res<(Vec<(Option<PatH>, Option<H>, H)>, bool)> {
        let mut moves = false;
        let mut out = vec![];
        let (mut total, mut seen): (bool, Vec<Pat>) = (false, vec![]);
        let before = self.uninit.clone();
        // 型の引数ごとに読み直すときは、その型では来ない腕もある
        let known = self.reading.1 || self.targs.is_empty();
        let soft = self.soft.take();
        let from = soft.clone().or(self.origin.take());
        let soft = soft.is_some();
        let dead = |c: &mut Self, a: &Arm| {
            let r = err(a.span, "この腕には来ません。前の腕で全部受けています");
            if soft { c.later(r) } else { r }
        };
        let mut used: Vec<&Arm> = vec![];
        let mut heads = vec![];
        for (at, a) in arms.iter().enumerate() {
            if total || (known && !seen.is_empty() && self.missing(t, &seen.iter().collect::<Vec<_>>()).is_none()) {
                dead(self, a)?;
                continue;
            }
            used.push(a);
            let n = self.vars.len();
            let row = self.scoped(|c| {
                let p = match (&a.pat, &a.bind) {
                    (Some(p), _) | (None, Some(p)) => Some(c.pat_via(p, t, a.pat.is_some(), via)?),
                    _ => None,
                };
                // 複製できないものを取り出す腕が1つでもあれば、対象を移動する
                moves |= c.vars[n..].iter().any(|v| c.inf.copy(&v.ty) != Some(true));
                if let Some(from) = &from {
                    for k in n..c.vars.len() {
                        if c.holds_error(&c.vars[k].ty.clone()) {
                            c.vars[k].errs = Some(from.clone());
                        }
                    }
                }
                let g = a.guard.as_ref().map(|g| c.test(g)).transpose();
                let g = match g {
                    Err(mut e) if !a.any.is_empty() && e.help.is_none() => {
                        e.help = Some("条件を調べる時には、any の共通の処理はまだ動いていません".into());
                        return Err(e);
                    }
                    g => g?,
                };
                c.uninit = before.clone();
                if !a.any.is_empty() {
                    // 共通の処理は、まとまりの全部の腕のパターンを読んでから、1回だけ読む
                    heads.push((a, c.scopes.last().unwrap().clone()));
                    return Ok((p, g, H::Rest));
                }
                Ok((p, g, c.arm(&a.body, ty, all)?))
            })?;
            if a.pat.is_none() {
                total = true;
            } else if a.guard.is_none() {
                seen.push(self.shape(a.pat.as_ref().unwrap(), t));
            }
            out.push(row);
            let next = arms.get(at + 1).and_then(|n| n.any.first());
            if let (Some(x), true) = (a.any.first(), !heads.is_empty())
                && !next.is_some_and(|y| Rc::ptr_eq(x, y))
            {
                let n = out.len() - heads.len();
                let hs = self.shared(&std::mem::take(&mut heads), 0, ty, all)?;
                out[n..].iter_mut().zip(hs).for_each(|(r, h)| r.2 = h);
            }
        }
        for (k, a) in used.iter().enumerate().filter(|_| known) {
            let old: Vec<Vec<&PatH>> = (out[..k].iter().zip(&used)).filter(|x| x.1.pat.is_some() && x.0.1.is_none()).filter_map(|x| Some(vec![x.0.0.as_ref()?])).collect();
            if a.pat.is_some() && out[k].0.as_ref().is_some_and(|p| !useful::useful(&old, &[p])) {
                dead(self, a)?;
            }
        }
        if let (false, Some(span)) = (total, whole)
            && let Some(m) = self.missing(t, &seen.iter().collect::<Vec<_>>()) {
                if seen.iter().any(Pat::has_row) && holds_arr(&self.inf, t) {
                    // `[T; n]` の長さは証明器が知っているので、ほかの長さが来ないことは、そちらで示す
                    out.push((None, None, H::Stuck(span)));
                    return Ok((out, moves));
                }
                return err_help(span, format!("{}場合がありません", if m == "残り" { "残りの".into() } else { format!("{m} の") }), "else => で残りを受けられます");
            }
        Ok((out, moves))
    }

    /// `any => { .. }` の腕の中身。共通の処理を1回だけ読み、`match { .. }` の所を、それぞれの腕に置き換えたものを返す
    fn shared(&mut self, arms: &[Head], depth: usize, ty: &mut Option<Ty>, all: &mut Vec<BTreeSet<usize>>) -> Res<Vec<H>> {
        let before = self.uninit.clone();
        let mut out = vec![];
        for g in arms.chunk_by(|a, b| matches!((a.0.any.get(depth), b.0.any.get(depth)), (Some(x), Some(y)) if Rc::ptr_eq(x, y))) {
            self.uninit = before.clone();
            let Some(body) = g[0].0.any.get(depth) else {
                self.scopes.push(g[0].1.clone());
                let h = self.arm(&g[0].0.body, ty, all);
                self.scopes.pop();
                out.push(h?);
                continue;
            };
            self.rests.push((g.iter().map(|(a, s)| ((*a).clone(), s.clone())).collect(), depth + 1, vec![]));
            let h = self.arm(body, ty, all);
            let (_, _, arms) = self.rests.pop().unwrap();
            let mut h = h?;
            for a in arms.iter().skip(1) {
                let mut h = h.clone();
                h.fill(a);
                out.push(h);
            }
            h.fill(&arms[0]);
            out.insert(out.len() + 1 - arms.len(), h);
        }
        Ok(out)
    }
    /// `any => { .. }` の中の `match { .. }`
    fn rest(&mut self, want: Option<Ty>) -> Res<R> {
        let (arms, depth, _) = self.rests.last().unwrap();
        let (arms, depth) = (arms.clone(), *depth);
        let arms: Vec<Head> = arms.iter().map(|(a, s)| (a, s.clone())).collect();
        let (mut ty, mut all, before) = (want, vec![], self.uninit.clone());
        let hs = self.shared(&arms, depth, &mut ty, &mut all)?;
        self.merge_all(all, before);
        self.rests.last_mut().unwrap().2 = hs;
        Ok(val(H::Rest, ty.unwrap_or(Ty::Never)))
    }

    fn match_(&mut self, s: &Expr, arms: &[Arm], span: Span, want: Option<Ty>) -> Res<R> {
        // 場所なら、移動が要るかどうかは腕を見てから決める。値なら、中身をそのままもらえる
        let (r, kept, soft) = self.subject(s, arms)?;
        // 起きないエラーの腕は、読まない
        let arms = kept.as_deref().unwrap_or(arms);
        let whole = (soft != Some(false)).then_some(span);
        let (place, temp, t, via) = match r {
            R::Pl { p, ty, via, mutable, name } => (Some((p, mutable, name)), None, ty, via),
            r => {
                let (h, t) = self.value(r, s.span)?;
                match self.inf.get(&t) {
                    Ty::Ref(t) => (None, Some(h), (*t).clone(), Via::Shared),
                    Ty::Mut(t) => (None, Some(h), (*t).clone(), Via::Mut),
                    t => (None, Some(h), t, Via::Own),
                }
            }
        };
        let (mut ty, mut all) = (want, vec![]);
        let before = self.uninit.clone();
        if soft.is_none()
            && let E::Var(n) = &s.k
        {
            self.origin = self.lookup(n).and_then(|i| self.vars[i].errs.clone());
        }
        let (out, moves) = self.rows(arms, &t, via, &mut ty, &mut all, whole)?;
        let subj = match (place, temp) {
            (Some((p, mutable, name)), _) if moves && via == Via::Own => self.raw(R::Pl { p, ty: t, via, mutable, name }, s.span)?.0,
            (Some((p, ..)), _) if via == Via::Mut => {
                self.no_range(&p, s.span)?;
                H::RefMut(p)
            }
            (Some((p, ..)), _) => H::Read(p),
            (_, h) => h.unwrap(),
        };
        self.merge_all(all, before);
        Ok(val(H::Match(b(subj), out, span), ty.unwrap_or(Ty::Never)))
    }

    fn pat(&mut self, p: &Pat, t: &Ty, refutable: bool) -> Res<PatH> {
        self.pat_via(p, t, refutable, Via::Own)
    }
    /// `via` が `Shared` のとき、取り出したものは参照になる。
    fn pat_via(&mut self, p: &Pat, t: &Ty, refutable: bool, via: Via) -> Res<PatH> {
        let t0 = self.inf.get(t);
        let (t, via) = match &t0 {
            Ty::Ref(x) if !matches!(p.k, P::Bind(..) | P::Wild) => (self.inf.get(x), Via::Shared),
            Ty::Mut(x) if !matches!(p.k, P::Bind(..) | P::Wild) => (self.inf.get(x), Via::Mut),
            _ => (t0.clone(), via),
        };
        let only = |ok: bool| if ok { Ok(()) } else { err_help(p.span, "ここには、必ず当てはまるパターンだけを書けます", "分けるときは match、if、let .. else を使います") };
        Ok(match &p.k {
            P::Wild => PatH::Wild,
            P::Bind(x, m) => {
                let t = match (via, &t) {
                    (Via::Own, _) | (Via::Mut, Ty::Ref(_) | Ty::Mut(_)) => t,
                    (Via::Shared, _) => self.lent(t),
                    (Via::Mut, _) => Ty::Mut(rc(t)),
                };
                PatH::Bind(self.declare(x, t, *m, p.span))
            }
            P::Tup(ps) => {
                if let Ty::Var(_) = t {
                    let v = ps.iter().map(|_| self.inf.var()).collect();
                    self.inf.unify(&t, &Ty::Tup(v));
                }
                match self.inf.get(&t) {
                    Ty::Tup(ts) if ts.len() == Pat::spread(ps, ts.len()).len() => PatH::Tup(Pat::spread(ps, ts.len()).iter().zip(&ts).map(|(p, t)| self.pat_via(p, t, refutable, via)).collect::<Res<_>>()?),
                    t => return err(p.span, format!("{} 個の組で受けていますが、値は {} です", ps.len(), self.show(&t))),
                }
            }
            P::Ty(..) | P::Con(..) if let Some(e) = self.const_pat(p) => {
                only(refutable)?;
                PatH::Lit(self.pat_const(&e, &t)?)
            }
            P::Rest => return err(p.span, ".. は、組か配列の中で、1か所だけ使えます"),
            P::At(x, m, q) => {
                let n = self.vars.len();
                let q = self.pat_via(q, &t, refutable, via)?;
                let whole = Pat { k: P::Bind(x.clone(), *m), span: p.span };
                let own = self.vars[n..].iter().any(|v| self.inf.copy(&v.ty) != Some(true));
                let whole = self.pat_via(&whole, &t, refutable, via)?;
                if own && self.inf.copy(&self.vars.last().unwrap().ty) != Some(true) {
                    return err_help(p.span, format!("{x} とその中身を、両方は取り出せません"), "対象に & を付けて借りるか、どちらかを _ にします");
                }
                PatH::And(vec![whole, q])
            }
            P::Row(v) => {
                let Some(el) = self.elem(&t) else { return err(p.span, format!("配列のパターンで受けていますが、値は {} です", self.show(&t))) };
                let (a, r, z) = Pat::split(v).map_or((&v[..], None, &[][..]), |(a, r, z)| (a, Some(r), z));
                if !(a.is_empty() && z.is_empty() && r.is_some()) {
                    only(refutable)?;
                }
                let row = |s: &mut Self, v: &[Pat]| v.iter().map(|p| s.pat_via(p, &el, refutable, via)).collect::<Res<Vec<_>>>();
                let a = row(self, a)?;
                let m = match r.map(|r| (&r.k, r.span)) {
                    None => None,
                    Some((P::At(x, m, _), at)) => {
                        let t = match via {
                            Via::Own => Ty::Vec(rc(el.clone())),
                            Via::Shared => Ty::Ref(rc(Ty::Slice(rc(el.clone())))),
                            Via::Mut => return err_help(at, "&mut で借りた配列の残りは、まだ取り出せません", ".. だけにすれば受けられます"),
                        };
                        Some(Box::new(PatH::Bind(self.declare(x, t, *m, at))))
                    }
                    Some(_) => Some(Box::new(PatH::Wild)),
                };
                PatH::Row(a, m, row(self, z)?)
            }
            P::Ty(te, q) => self.ty_pat(p, te, q, &t, refutable, via)?,
            P::Con(q, n, a) => self.con_pat(p, q.as_deref(), n, a, &t, refutable, via)?,
            P::Some(q) => {
                only(refutable)?;
                let Ty::Opt(t) = &t else { return err(p.span, format!("Some で受けていますが、値は {} です", self.show(&t))) };
                PatH::Some(Box::new(self.pat_via(q, t, refutable, via)?))
            }
            P::None => {
                only(refutable)?;
                let Ty::Opt(_) = &t else { return err(p.span, format!("None で受けていますが、値は {} です", self.show(&t))) };
                PatH::None
            }
            P::Or(v) => {
                // どれで合っても、同じ名前に同じ型の値が入る
                let n = self.vars.len();
                let mut out = vec![self.pat_via(&v[0], &t, refutable, via)?];
                let first: Vec<Var> = self.vars[n..].to_vec();
                for q in &v[1..] {
                    let k = self.vars.len();
                    let mut h = self.scoped(|s| s.pat_via(q, &t, refutable, via))?;
                    let mut to = vec![];
                    for i in k..self.vars.len() {
                        let w = self.vars[i].clone();
                        let Some(j) = first.iter().position(|f| f.name == w.name && f.mutable == w.mutable) else {
                            return err(q.span, format!("{} は、| で並べたほかのパターンにありません", w.name));
                        };
                        if !self.inf.unify(&first[j].ty, &w.ty) {
                            return err(q.span, format!("{} の型が、| で並べたパターンごとに違います ({} と {})", w.name, self.show(&first[j].ty), self.show(&w.ty)));
                        }
                        (self.vars[i].at, self.vars[i].name) = (None, String::new());
                        to.push(n + j);
                    }
                    if let Some(f) = first.iter().enumerate().find(|f| !to.contains(&(n + f.0))) {
                        return err(q.span, format!("{} がありません。| で並べるパターンは、全部が同じ変数を取り出します", f.1.name));
                    }
                    h.rename(&|i| if i >= k { to[i - k] } else { i });
                    out.push(h);
                }
                PatH::Or(out)
            }
            P::Lit(e) => {
                only(refutable)?;
                PatH::Lit(self.pat_const(e, &t)?)
            }
            P::Range(a, z, incl) => {
                only(refutable)?;
                if !matches!(t, Ty::Int(_) | Ty::IVar(_) | Ty::Char) {
                    return err(p.span, "範囲のパターンは、整数と文字に使えます");
                }
                let mut end = |e: &Option<Box<Expr>>, none: i128| match e.as_ref().map(|e| self.pat_const(e, &t)).transpose()? {
                    Some(Value::Int(n)) => Ok(n),
                    Some(Value::Char(c)) => Ok(c as i128),
                    None => Ok(none),
                    _ => err(p.span, "範囲のパターンは、整数と文字に使えます"),
                };
                let (a, z) = (end(a, -adt::END)?, end(z, adt::END)?);
                PatH::Range(a, if *incl { z } else { z - 1 })
            }
        })
    }
    fn pat_const(&mut self, e: &Expr, t: &Ty) -> Res<Value> {
        let want = if let Ty::Str | Ty::String = t { str_ref() } else { t.clone() };
        match self.to(e, &want)? {
            H::Const(v) => Ok(v),
            H::Fit(h, ..) if matches!(*h, H::Const(_)) => {
                let H::Const(v) = *h else { unreachable!() };
                if let (Value::Int(n), Ty::Int(i)) = (&v, &want)
                    && (*n < i.range().0 || *n > i.range().1) {
                        return err(e.span, format!("{n} は {} に収まりません", i.name()));
                    }
                Ok(v)
            }
            _ => err(e.span, "パターンに書けるのは、決まった値だけです"),
        }
    }

    // ---- 計算 ----
    /// 2つの整数の型を、計算のために揃える。
    fn join(&mut self, a: &Ty, c: &Ty) -> Ty {
        let (a, c) = (self.inf.get(a), self.inf.get(c));
        match (&a, &c) {
            (Ty::Never, _) => c,
            (_, Ty::Never) => a,
            (Ty::F64, _) | (_, Ty::F64) => Ty::F64,
            (Ty::Int(x), Ty::Int(y)) if x == y => a,
            (Ty::Int(x), Ty::Int(y)) => {
                if x.contains(*y) {
                    a
                } else if y.contains(*x) {
                    c
                } else {
                    Ty::Math
                }
            }
            (Ty::Math, _) | (_, Ty::Math) => Ty::Math,
            _ => {
                self.inf.unify(&a, &c);
                self.inf.get(&a)
            }
        }
    }

    fn bin(&mut self, op: Op, x: &Expr, y: &Expr, span: Span, want: Option<&Ty>) -> Res<R> {
        use Op::*;
        match op {
            And | Or => {
                let (a, c) = if op == And { self.scoped(|s| Ok((s.test(x)?, s.test(y)?)))? } else { (self.scoped(|s| s.test(x))?, self.scoped(|s| s.test(y))?) };
                return Ok(val(H::Bin(op, b(a), b(c), span), Ty::Bool));
            }
            Eq | Ne | Lt | Le | Gt | Ge => return self.compare(op, x, y, span),
            Cat => return self.cat(x, y, span),
            _ => {}
        }
        // 決まった型の片方に、もう片方の数字を合わせる
        let num_want = want.filter(|t| matches!(t, Ty::Int(_) | Ty::F64));
        let hint = num_want.cloned();
        let only_lit = |e: &Expr| matches!(e.k, E::Int(_, None) | E::Neg(_) | E::Not(_));
        let mut rx = self.expr(x, None)?;
        if let Some((n, t)) = match op {
            Add => Some(("add", "Add")),
            Sub => Some(("sub", "Sub")),
            Mul => Some(("mul", "Mul")),
            Div => Some(("div", "Div")),
            Rem => Some(("rem", "Rem")),
            BitAnd => Some(("bit_and", "BitAnd")),
            BitOr => Some(("bit_or", "BitOr")),
            BitXor => Some(("bit_xor", "BitXor")),
            Shl => Some(("shl", "Shl")),
            Shr => Some(("shr", "Shr")),
            WAdd => Some(("wrap_add", "WrapAdd")),
            WSub => Some(("wrap_sub", "WrapSub")),
            WMul => Some(("wrap_mul", "WrapMul")),
            SAdd => Some(("sat_add", "SatAdd")),
            SSub => Some(("sat_sub", "SatSub")),
            SMul => Some(("sat_mul", "SatMul")),
            _ => None,
        } {
            rx = match self.operator(n, t, rx, std::slice::from_ref(y), span)? {
                Ok(r) => return Ok(r),
                Err(r) => r,
            };
        }
        let ry = self.expr(y, None)?;
        let ((a, ta), (c, tc)) = (self.num(rx, x.span)?, self.num(ry, y.span)?);
        if let (Some(w), true, true) = (&hint, only_lit(x), only_lit(y)) {
            self.inf.unify(&ta, w);
        }
        if matches!(op, Shl | Shr) {
            return Ok(R::Val { h: H::Bin(op, b(a), b(c), span), ty: ta, wild: true, lit: false });
        }
        let t = self.join(&ta, &tc);
        if t == Ty::F64 {
            let conv = |s: &mut Self, h: H, t: &Ty, sp: Span| match s.inf.get(t) {
                Ty::F64 | Ty::Never => Ok(h),
                Ty::IVar(_) if matches!(h, H::Const(_)) => Ok(H::ToF(b(h))),
                Ty::Int(i) if i.bits <= 53 => Ok(H::ToF(b(h))),
                t => err_help(sp, format!("{} は f64 に自動では変わりません。誤差が出ることがあるためです", s.show(&t)), "as f64 を付けます"),
            };
            let (a, c) = (conv(self, a, &ta, x.span)?, conv(self, c, &tc, y.span)?);
            if !matches!(op, Add | Sub | Mul | Div | Rem) {
                return err(span, "この計算は整数だけにできます");
            }
            return Ok(val(H::Bin(op, b(a), b(c), span), Ty::F64));
        }
        Ok(match op {
            WAdd | WSub | WMul | SAdd | SSub | SMul => {
                // 入れる先の型が分かっていれば、その幅で一周する
                let t = match (&t, want) {
                    (Ty::IVar(_), Some(w @ Ty::Int(_))) => {
                        self.inf.unify(&t, w);
                        w.clone()
                    }
                    (Ty::Math, _) => return err(span, "一周する計算と止まる計算は、同じ型どうしで行います"),
                    _ => t,
                };
                let id = self.id(&t, span);
                val(H::Wrap(op, b(a), b(c), id), t)
            }
            BitAnd | BitOr | BitXor => val(H::Bin(op, b(a), b(c), span), if t == Ty::Math { return err(span, "ビットの計算は、同じ型どうしで行います") } else { t }),
            _ => R::Val { h: H::Bin(op, b(a), b(c), span), ty: t, wild: true, lit: false },
        })
    }

    fn compare(&mut self, op: Op, x: &Expr, y: &Expr, span: Span) -> Res<R> {
        // 比べるだけなので、どちらも移動しない
        let mut side = |e: &Expr, want: Option<&Ty>| -> Res<(H, Ty)> {
            match self.expr(e, want)? {
                R::Pl { p, ty, .. } => Ok((H::Read(p), ty)),
                r => {
                    let (h, t) = self.raw(r, e.span)?;
                    Ok((h, self.unref(&t)))
                }
            }
        };
        let (mut a, ta) = side(x, None)?;
        // `phase == .Day` と書けるように、左の型を伝える
        let (mut c, tc) = side(y, Some(&ta).filter(|_| matches!(y.k, E::Dot(..) | E::New(..))))?;
        let (ta, tc) = (self.unref(&ta), self.unref(&tc));
        let int = |t: &Ty| matches!(t, Ty::Int(_) | Ty::Math | Ty::IVar(_));
        let ok = match (&ta, &tc) {
            // 型の違う整数も、数学どおりに比べる
            (p, q) if int(p) && int(q) => {
                if let Ty::IVar(_) = p {
                    if *q != Ty::Math {
                        self.inf.unify(p, q);
                    }
                } else if let (Ty::IVar(_), false) = (q, *p == Ty::Math) {
                    self.inf.unify(p, q);
                }
                true
            }
            (Ty::F64, q) if int(q) => {
                c = H::ToF(b(c));
                true
            }
            (p, Ty::F64) if int(p) => {
                a = H::ToF(b(a));
                true
            }
            (Ty::String | Ty::Str, Ty::String | Ty::Str) => true,
            (Ty::Fn(..), _) => return err(span, "関数どうしは比べられません"),
            (p, q) => match (self.elem(p), self.elem(q)) {
                (Some(p), Some(q)) => self.inf.unify(&p, &q),
                _ => self.inf.unify(p, q),
            },
        };
        if !ok {
            return err(span, format!("{} と {} は比べられません", self.show(&ta), self.show(&tc)));
        }
        if !matches!(op, Op::Eq | Op::Ne) && !int(&ta) && ta != Ty::F64 {
            self.need(&ta, "Ord", span, "大小を比べられない型です");
            // 中に自作の比べ方が入っているかもしれない
            if self.ordered(&ta) {
                return Ok(val(H::Method(M::Order(op), vec![a, c], span), Ty::Bool));
            }
        }
        Ok(val(H::Bin(op, b(a), b(c), span), Ty::Bool))
    }

    fn cat(&mut self, x: &Expr, y: &Expr, span: Span) -> Res<R> {
        let (pa, ta, via, mutable, name) = self.place_of(x)?;
        let r = R::Pl { p: pa, ty: ta, via, mutable, name };
        let (pa, ta) = match self.operator("concat", "Concat", r, std::slice::from_ref(y), span)? {
            Ok(r) => return Ok(r),
            Err(R::Pl { p, ty, .. }) => (p, ty),
            Err(_) => unreachable!(),
        };
        let (pc, tc, ..) = self.place_of(y)?;
        let (a, c) = (H::Read(pa), H::Read(pc));
        let (ta, tc) = (self.unref(&ta), self.unref(&tc));
        if let (Ty::String | Ty::Str, Ty::String | Ty::Str) = (&ta, &tc) {
            return Ok(val(H::Method(M::Cat, vec![a, c], span), Ty::String));
        }
        if let (Some(p), Some(q)) = (self.elem(&ta), self.elem(&tc)) {
            if !self.inf.unify(&p, &q) {
                return err(span, format!("{} と {} はつなげません", self.show(&ta), self.show(&tc)));
            }
            let both_fixed = matches!((&ta, &tc), (Ty::Arr(_), Ty::Arr(_)));
            return Ok(val(H::Method(M::Cat, vec![a, c], span), if both_fixed { Ty::Arr(rc(p)) } else { Ty::Vec(rc(p)) }));
        }
        match (&ta, &tc) {
            (Ty::Int(p), Ty::Int(q)) => {
                if p.signed || q.signed {
                    return err_help(span, "ビットをつなげられるのは、符号の無い整数だけです", "u8 などにします");
                }
                let bits = p.bits + q.bits;
                if bits > 127 {
                    return err(span, format!("つなげると {bits} ビットになり、大きすぎます"));
                }
                let id = self.id(&tc, span);
                Ok(val(H::BitCat(b(a), b(c), id), Ty::Int(IntTy { signed: false, bits, size: false })))
            }
            (Ty::Int(_) | Ty::IVar(_), Ty::Int(_) | Ty::IVar(_)) => err_help(span, "ビットの幅が決まりません", "0u3 のように幅を付けます"),
            (Ty::String | Ty::Str, _) | (_, Ty::String | Ty::Str) => {
                err_help(span, format!("{} と {} はつなげません", self.show(&ta), self.show(&tc)), "文字列に埋め込むなら \"{x}\" と書けます")
            }
            _ => err(span, format!("{} と {} はつなげません", self.show(&ta), self.show(&tc))),
        }
    }

    // ---- 呼び出し ----
    fn call(&mut self, q: &str, f: &str, ts: &[TyExpr], args: &[Expr], span: Span, want: Option<&Ty>) -> Res<R> {
        if let Some(r) = self.path_call(q, f, ts, args, span)? {
            return Ok(r);
        }
        if let ("Map" | "Set", "new", true) = (q, f, args.is_empty()) {
            let mut v = ts.iter().map(|t| self.ty(t)).collect::<Res<Vec<_>>>()?;
            let n = if q == "Map" { 2 } else { 1 };
            if v.is_empty() {
                v = (0..n).map(|_| self.inf.var()).collect();
            }
            if v.len() != n {
                return err(span, format!("{q} の型の引数は {n} 個です"));
            }
            self.need(&v[0], "Hash", span, "キーにできない型です");
            let t = if n == 2 { Ty::Map(rc(v[0].clone()), rc(v[1].clone())) } else { Ty::Set(rc(v[0].clone())) };
            self.id(&t, span);
            return Ok(val(H::MapNew(n == 1, vec![]), t));
        }
        if !q.is_empty() {
            let t = match ts {
                [] => match want.map(|w| (w, self.elem(w))) {
                    Some((_, Some(t))) => t,
                    _ => self.inf.var(),
                },
                [t] => self.ty(t)?,
                _ => return err(span, "型は1つだけ書きます"),
            };
            return match (q, f) {
                ("Vec", "new") if args.is_empty() => Ok(val(H::List(vec![]), Ty::Vec(rc(t)))),
                ("Deque", "new") if args.is_empty() => Ok(val(H::List(vec![]), Ty::Deque(rc(t)))),
                ("char", "from_u32") if let [a] = args => {
                    let h = self.to(a, &Ty::Int(IntTy::parse("u32").unwrap()))?;
                    Ok(val(H::Method(M::Ext(crate::builtin::X::FromU32), vec![h], span), Ty::Opt(rc(Ty::Char))))
                }
                ("String", "new") if args.is_empty() => Ok(val(H::Const(Value::str("")), Ty::String)),
                _ => err(span, format!("{q}::{f} が見つかりません")),
            };
        }
        // 変数に入っている関数
        if self.lookup(f).is_some() {
            return self.call_value(&Expr { k: E::Var(f.into()), span }, args, span);
        }
        let f = unmark(f);
        // 同じ名前の関数を自分で書いたら、そちらを使う
        match f {
            _ if self.funcs.contains_key(f) => {}
            "read" => {
                let [t] = ts else { return err_help(span, "何として読むかを書きます", "read<u64>() か、let n: u64 = read()?; と書きます") };
                if !args.is_empty() {
                    return err(span, "read に渡すものはありません");
                }
                let ty = self.read_base(t)?;
                // 自分で書いた読み方なら、ほかのエラーで失敗することもある
                let (rt, mut all) = self.inner(|c| c.read_ty(t))?;
                let h = self.or_err(H::Input(rt, span), fail::INPUT, span);
                let h = if all.is_empty() { h } else { H::Inner(b(h), span) };
                all.insert(fail::INPUT);
                self.raise(all, "read", span);
                return Ok(val(h, ty));
            }
            "Some" => {
                let [a] = args else { return err(span, "Some の中身は1つです") };
                let w = match want {
                    Some(Ty::Opt(t)) => Some((**t).clone()),
                    _ => None,
                };
                let (h, t) = self.val(a, w.as_ref())?;
                return Ok(val(H::Some(b(h)), Ty::Opt(rc(t))));
            }
            "args" if args.is_empty() => return Ok(val(H::Method(M::Ext(crate::builtin::X::Args), vec![unit_h()], span), Ty::Vec(rc(Ty::String)))),
            "print" => {
                let v = args.iter().map(|a| self.shown(a)).collect::<Res<_>>()?;
                return Ok(val(H::Print(v), unit()));
            }
            "min" | "max" => {
                let [x, y] = args else { return err(span, format!("{f} には2つ渡します")) };
                let m = if f == "min" { M::Min } else { M::Max };
                let (rx, ry) = (self.expr(x, None)?, self.expr(y, None)?);
                let wild = [&rx, &ry].iter().any(|r| matches!(r, R::Val { wild: true, .. }));
                let ((a, ta), (c, tc)) = (self.raw(rx, x.span)?, self.raw(ry, y.span)?);
                let (a, c) = (sealed(a), sealed(c));
                let (ta, tc) = (self.unref(&ta), self.unref(&tc));
                let int = |t: &Ty| matches!(t, Ty::Int(_) | Ty::Math | Ty::IVar(_));
                let t = if int(&ta) && int(&tc) {
                    self.join(&ta, &tc)
                } else if self.inf.unify(&ta, &tc) {
                    ta
                } else {
                    return err(span, format!("{} と {} は比べられません", self.show(&ta), self.show(&tc)));
                };
                if t != Ty::Math {
                    self.need(&t, "Ord", span, "大小を比べられない型です");
                }
                return Ok(R::Val { h: H::Method(m, vec![a, c], span), ty: t.clone(), wild: wild || t == Ty::Math, lit: false });
            }
            _ => {}
        }
        let Some(v) = self.funcs.get(f).cloned() else { return err(span, format!("関数 {f} が見つかりません")) };
        let v: Vec<Cand> = v.into_iter().map(|id| Cand { id, owner: vec![], me: None }).collect();
        let i = v[self.choose(&v, ts, args, f, span)?].id;
        let targs = self.fn_args(i, vec![], ts, span)?;
        let (ps, r) = self.sig_of(i, &targs);
        // 求められた型から、型の引数が決まることもある
        if let (Some(w), false) = (want, targs.is_empty()) {
            self.hint(&r, w);
        }
        let hs = self.args_for(i, &targs, &ps, None, args, span)?;
        Ok(val(self.call_h(i, targs, hs, span), r))
    }

    /// `cmp` と `show`。自分で書いていない型でも、`Ord` と `Show` の条件の下で呼べる
    fn shared_method(&mut self, a: &Expr, t: &Ty, m: &str, args: &[Expr], span: Span) -> Res<Option<R>> {
        let (n, what) = match (m, args.len()) {
            ("cmp" | "Ord::cmp", 1) => ("Ord", "大小を比べられない型です"),
            ("show" | "Show::show", 0) => ("Show", "文字列にできない型です"),
            _ => return Ok(None),
        };
        let Some(s) = self.sel_of(n) else { return Ok(None) };
        match t {
            Ty::Param(_) => return Ok(None),
            // 自分で書いたものか、同じ名前の別のメソッドがある
            Ty::Adt(i, _) | Ty::Dyn(i, _) if self.ts.adts[*i].vt.keys().any(|k| *k == s || self.ts.sels[*k] == m) => return Ok(None),
            _ => {}
        }
        self.need(t, n, span, what);
        if n == "Show" {
            return Ok(Some(val(H::Method(M::ToString, vec![self.shown(a)?], span), Ty::String)));
        }
        // if a < b { Less } else if a > b { Greater } else { Equal }
        let (x, y) = (self.shown(a)?, self.shown(&args[0])?);
        let n = self.vars.len();
        let ty = self.lent(t.clone());
        for _ in 0..2 {
            self.id(&ty, span);
            self.vars.push(Var { name: String::new(), ty: ty.clone(), mutable: false, at: None, errs: None, range: None });
        }
        let read = |i: usize| Expr { k: E::Var(format!(" {i}")), span };
        self.scoped(|c| {
            c.scopes.last_mut().unwrap().extend((0..2).map(|i| (format!(" {i}"), n + i)));
            let less = c.compare(Op::Lt, &read(0), &read(1), span)?;
            let more = c.compare(Op::Gt, &read(0), &read(1), span)?;
            let (less, more) = (c.raw(less, span)?.0, c.raw(more, span)?.0);
            let mut con = |k| c.obj_h(fail::ORDER, Some(k), vec![], vec![], span);
            let h = H::If(b(less), b(con(0)), b(H::If(b(more), b(con(2)), b(con(1)))));
            let binds = [(0, x), (1, y)].into_iter().map(|(i, h)| H::Bind(PatH::Bind(n + i), b(h)));
            Ok(Some(val(H::Block(binds.chain([h]).collect()), Ty::Adt(fail::ORDER, Rc::default()))))
        })
    }
    fn method(&mut self, a: &Expr, m: &str, ts: &[TyExpr], args: &[Expr], span: Span, want: Option<&Ty>) -> Res<R> {
        if let ("or_insert", E::Method(inner, e, _, k), [v]) = (m, &a.k, args)
            && let ("entry", [k]) = (e.as_str(), &k[..])
        {
            return self.entry(inner, k, v, span);
        }
        if m == "into" && args.is_empty() {
            return self.into(a, want, span);
        }
        let is_super = matches!(&a.k, E::Var(x) if x == "super");
        let r = if is_super { self.expr(&Expr { k: E::Var("self".into()), span: a.span }, None)? } else { self.expr(a, None)? };
        let (R::Val { ty, .. } | R::Pl { ty, .. }) = &r;
        let t = self.unref(ty);
        if !Self::has_methods(&t)
            && let Some(r) = self.prim_method(a, &t, m, ts, args, span)?
        {
            return Ok(r);
        }
        if let Some(r) = self.shared_method(a, &t, m, args, span)? {
            return Ok(r);
        }
        if Self::has_methods(&t) && !matches!(m, "clone" | "to_string") {
            return self.user_method(r, &t, m, ts, args, span, is_super);
        }
        self.built_in(a, r, m, ts, args, span)
    }
    /// 組み込みの型のメソッド
    fn built_in(&mut self, a: &Expr, r: R, m: &str, ts: &[TyExpr], args: &[Expr], span: Span) -> Res<R> {
        use M::*;
        let argc = |n: usize| if args.len() == n { Ok(()) } else { err(span, format!("{m} の引数は {n} 個です")) };
        // 計算の途中の値にも使えるもの
        if let R::Val { ty, wild, .. } = &r
            && matches!(self.inf.get(ty), Ty::Int(_) | Ty::IVar(_) | Ty::Math) {
                let wild = *wild;
                let (h, t) = self.raw(r, a.span)?;
                return self.int_method(h, t, wild, m, args, span);
            }
        let (p, t, mutable, name) = match r {
            R::Pl { p, ty, mutable, name, .. } => (p, ty, mutable, name),
            r => {
                let (h, t) = self.value(r, a.span)?;
                (Place { root: Root::Temp(b(h)), proj: vec![] }, self.unref(&t), false, "この値".into())
            }
        };
        let t = self.inf.get(&t);
        if m == "clone" {
            argc(0)?;
            // &str や &[T] は、参照そのものが増える
            let t = if let Ty::Str | Ty::Slice(_) = t { Ty::Ref(rc(t)) } else { t };
            return Ok(val(H::Read(p), t));
        }
        if m == "to_string" {
            argc(0)?;
            return Ok(val(H::Method(ToString, vec![H::Read(p)], span), Ty::String));
        }
        let mut p = Some(p);
        if let Some(r) = self.hof(&mut p, &t, m, args, mutable, &name, span)? {
            return Ok(r);
        }
        let p = p.unwrap();
        if let Ty::Map(..) | Ty::Set(_) = t {
            return self.map_method(p, &t, m, args, mutable, &name, span);
        }
        let none = |c: &Self| err(span, format!("{} に {m} というメソッドはありません", c.show(&t)));
        if let Some((x, ps, r)) = crate::builtin::find(&t, m) {
            argc(ps.len())?;
            let mut v = vec![H::Read(p)];
            for (a, t) in args.iter().zip(&ps) {
                v.push(self.to(a, t)?);
            }
            return Ok(val(H::Method(M::Ext(x), self.with_bits(v, &t), span), r));
        }
        match &t {
            Ty::Int(_) | Ty::IVar(_) => return self.int_method(H::Read(p), t, false, m, args, span),
            Ty::F64 => {
                let k = match m {
                    "abs" => Abs,
                    "sqrt" => Sqrt,
                    "floor" => Floor,
                    "ceil" => Ceil,
                    "round" => Round,
                    _ => return none(self),
                };
                argc(0)?;
                return Ok(val(H::Method(k, vec![H::Read(p)], span), Ty::F64));
            }
            Ty::Char => {
                argc(0)?;
                return Ok(match m {
                    // '7' なら Some(7)
                    "to_digit" => val(H::Method(ToDigit, vec![H::Read(p)], span), Ty::Opt(rc(Ty::Int(IntTy::parse("u8").unwrap())))),
                    "code" => val(H::Method(Code, vec![H::Read(p)], span), Ty::Int(IntTy::parse("u32").unwrap())),
                    _ => return none(self),
                });
            }
            Ty::Opt(x) => {
                return match m {
                    "unwrap" => {
                        argc(0)?;
                        let x = self.lent((**x).clone());
                        Ok(val(H::Unwrap(b(H::Read(p)), span), x))
                    }
                    _ => none(self),
                };
            }
            Ty::Range(_) if m == "rev" => return Ok(val(H::Method(Rev, vec![H::Read(p)], span), t)),
            Ty::String | Ty::Str => {
                let s = str_ref();
                let (k, n, r) = match m {
                    "chars" => (Chars, 0, Ty::Vec(rc(Ty::Char))),
                    "bytes" => (Bytes, 0, Ty::Vec(rc(Ty::Int(IntTy::parse("u8").unwrap())))),
                    "trim" => (Trim, 0, s.clone()),
                    "split" => (Split, 1, Ty::Vec(rc(s.clone()))),
                    "contains" => (Contains, 1, Ty::Bool),
                    "starts_with" => (StartsWith, 1, Ty::Bool),
                    "parse" => {
                        argc(0)?;
                        let [t] = ts else { return err_help(span, "何として読むかを書きます", "s.parse<u64>()") };
                        let ty = self.ty(t)?;
                        let id = self.id(&ty, span);
                        if !matches!(ty, Ty::Int(_) | Ty::F64) {
                            return err(t.span, "今読めるのは、整数と f64 だけです");
                        }
                        let tag = H::Const(Value::Int(if ty == Ty::F64 { -1 } else { id as i128 }));
                        let H::Obj(k, _) = self.obj_h(fail::PARSE, None, vec![], vec![], span) else { unreachable!() };
                        let h = H::Method(Parse, vec![H::Read(p), tag, H::Const(Value::Int(k as i128))], span);
                        self.raise(BTreeSet::from([fail::PARSE]), "parse", span);
                        return Ok(val(h, ty));
                    }
                    "push" => {
                        argc(1)?;
                        self.need_mut(mutable, &name, a.span)?;
                        let c = self.to(&args[0], &Ty::Char)?;
                        return Ok(val(H::MutMethod(Push, p, vec![c], span), unit()));
                    }
                    _ => return none(self),
                };
                argc(n)?;
                let mut v = vec![H::Read(p)];
                for x in args {
                    v.push(self.to(x, &s)?);
                }
                return Ok(val(H::Method(k, v, span), r));
            }
            _ => {}
        }
        let Some(el) = self.elem(&t) else { return none(self) };
        let vec = matches!(t, Ty::Vec(_) | Ty::Deque(_));
        let lent = self.lent(el.clone());
        let opt = |t: Ty| Ty::Opt(rc(t));
        // 読むだけのもの
        let read = match m {
            "first" => Some((First, 0, opt(lent.clone()))),
            "last" => Some((Last, 0, opt(lent.clone()))),
            "min" => Some((Min, 0, opt(lent.clone()))),
            "max" => Some((Max, 0, opt(lent.clone()))),
            "rev" => Some((Rev, 0, Ty::Vec(rc(lent.clone())))),
            _ => None,
        };
        if let Some((k, n, r)) = read {
            argc(n)?;
            if let Min | Max = k {
                self.need(&el, "Ord", span, "大小を比べられない型です");
            }
            return Ok(val(H::Method(k, vec![H::Read(p)], span), r));
        }
        match m {
            "count" => {
                argc(0)?;
                return Ok(val(H::Len(p), USIZE));
            }
            "sum" => {
                argc(0)?;
                let ty = self.unref(&el);
                if !matches!(ty, Ty::Int(_) | Ty::IVar(_) | Ty::F64) {
                    return err(span, format!("{} は足せません", self.show(&el)));
                }
                let wild = ty != Ty::F64;
                let mut v = vec![H::Read(p)];
                // 小さい型なら、和の大きさを見積もれるように、1つずつの範囲を渡す
                if let Ty::Int(i) = &ty
                    && i.bits <= 32 {
                        let (lo, hi) = i.range();
                        v.extend([lo, hi].map(|n| H::Const(Value::Int(n))));
                    }
                return Ok(R::Val { h: H::Method(Sum, v, span), ty, wild, lit: false });
            }
            "get" => {
                argc(1)?;
                let i = self.int(&args[0])?;
                return Ok(val(H::Method(Get, vec![H::Read(p), i], span), opt(lent)));
            }
            "contains" | "index_of" => {
                argc(1)?;
                let x = self.to(&args[0], &Ty::Ref(rc(el)))?;
                let (k, r) = if m == "index_of" { (Find, opt(USIZE)) } else { (Contains, Ty::Bool) };
                return Ok(val(H::Method(k, vec![H::Read(p), x], span), r));
            }
            "join" => {
                argc(1)?;
                let s = self.to(&args[0], &str_ref())?;
                return Ok(val(H::Method(Join, vec![H::Read(p), s], span), Ty::String));
            }
            "pad" => {
                argc(1)?;
                let x = self.to(&args[0], &el)?;
                return Ok(val(H::Method(Pad, vec![H::Read(p), x], span), Ty::Pad(rc(lent))));
            }
            _ => {}
        }
        // 書き換えるもの
        let (k, grows, params, r) = match m {
            "push" | "push_back" => (Push, true, vec![el], unit()),
            "push_front" => (PushFront, true, vec![el], unit()),
            "pop" | "pop_back" => (Pop, true, vec![], opt(el)),
            "pop_front" => (PopFront, true, vec![], opt(el)),
            "insert" => (Insert, true, vec![USIZE, el], unit()),
            "remove" => (Remove, true, vec![USIZE], el),
            "clear" => (Clear, true, vec![], unit()),
            "truncate" => (Truncate, true, vec![USIZE], unit()),
            "swap" => (Swap, false, vec![USIZE, USIZE], unit()),
            "sort" => (Sort, false, vec![], unit()),
            "reverse" => (Reverse, false, vec![], unit()),
            _ => return none(self),
        };
        if grows && !vec {
            return err_help(span, format!("{} の長さは変えられません", self.show(&t)), "Vec を使うと伸び縮みできます");
        }
        self.need_mut(mutable, &name, a.span)?;
        argc(params.len())?;
        if let Some(t) = self.elem(&t).filter(|_| k == Sort) {
            self.need(&t, "Ord", span, "大小を比べられない型です");
        }
        let mut hs = args.iter().zip(&params).map(|(a, t)| self.to(a, t)).collect::<Res<Vec<_>>>()?;
        if let Push | PushFront | Insert = k {
            let x = hs.pop().unwrap();
            hs.push(self.guard(&p, x, true, args.last().unwrap().span)?);
        }
        Ok(val(H::MutMethod(k, p, hs, span), r))
    }
    fn need_mut(&self, mutable: bool, name: &str, span: Span) -> Res<()> {
        if !mutable && name.starts_with("外の変数") {
            return err(span, format!("{name} は、クロージャの中からはまだ書き換えられません"));
        }
        if mutable { Ok(()) } else { err_help(span, format!("{name} は書き換えられません"), "let mut か &mut が要ります") }
    }
    /// 整数なら、幅も渡す
    fn with_bits(&self, mut v: Vec<H>, t: &Ty) -> Vec<H> {
        if let Ty::Int(_) | Ty::IVar(_) = t {
            v.push(H::Const(Value::Int(if let Ty::Int(i) = self.inf.full(t) { i.bits as i128 } else { 64 })));
        }
        v
    }
    fn int_method(&mut self, h: H, t: Ty, wild: bool, m: &str, args: &[Expr], span: Span) -> Res<R> {
        if let Some((x, _, r)) = crate::builtin::find(&t, m) {
            if !args.is_empty() {
                return err(span, format!("{m} の引数は 0 個です"));
            }
            return Ok(val(H::Method(M::Ext(x), self.with_bits(vec![h], &t), span), r));
        }
        let (k, n) = match m {
            "abs" => (M::Abs, 0),
            "pow" => (M::Pow, 1),
            "to_string" => return Ok(val(H::Method(M::ToString, vec![h], span), Ty::String)),
            "clone" => return Ok(R::Val { h, ty: t, wild, lit: false }),
            _ => return err(span, format!("{} に {m} というメソッドはありません", self.show(&t))),
        };
        if args.len() != n {
            return err(span, format!("{m} の引数は {n} 個です"));
        }
        let mut v = vec![h];
        for a in args {
            v.push(self.int(a)?);
        }
        Ok(R::Val { h: H::Method(k, v, span), ty: t, wild: true, lit: false })
    }

    // ---- 文 ----
    /// 来ない文。型は調べるが、動かさない。ここから抜けることも、失敗することも無いものとする
    fn unreachable(&mut self, v: &[Stmt], last: Option<&Expr>) -> Res<()> {
        let spans = || v.iter().map(|s| s.span).chain(last.map(|e| e.span));
        let (lo, hi) = (spans().map(|s| s.lo).min().unwrap(), spans().map(|s| s.hi).max().unwrap());
        // 処理の都合で足した break には、位置が無い
        if hi > 0 {
            self.dead.push(Span { lo, hi });
        }
        let keep = (self.loops.clone(), self.now.clone(), self.uninit.clone());
        for s in v {
            self.stmt(s)?;
        }
        if let Some(e) = last {
            self.val(e, None)?;
        }
        (self.loops, self.now, self.uninit) = keep;
        Ok(())
    }
    fn block(&mut self, bl: &Block, want: Option<&Ty>) -> Res<(H, Ty)> {
        self.scoped(|c| {
            let mut out = vec![];
            let mut never = false;
            for (i, s) in bl.stmts.iter().enumerate() {
                if never {
                    c.unreachable(&bl.stmts[i..], bl.last.as_deref())?;
                    return Ok((H::Block(out), Ty::Never));
                }
                let (h, t) = c.stmt(s)?;
                out.push(h);
                never = c.inf.get(&t) == Ty::Never;
            }
            let t = match &bl.last {
                Some(e) if never => {
                    c.unreachable(&[], Some(e))?;
                    Ty::Never
                }
                Some(e) => {
                    // `()` がほしい所の最後の式は、値を捨てる文と同じ扱いにする
                    let unit_want = want.is_some_and(|w| is_unit(&c.inf.get(w)));
                    let (h, t) = c.val(e, if unit_want { None } else { want })?;
                    out.push(h);
                    if unit_want && !is_unit(&c.inf.get(&t)) && c.inf.get(&t) != Ty::Never {
                        return err_help(e.span, format!("{} の値が使われていません", c.show(&t)), "捨てるなら ; を付けます");
                    }
                    t
                }
                None => {
                    out.push(unit_h());
                    if never { Ty::Never } else { unit() }
                }
            };
            if let (Some(w), None, false) = (want, &bl.last, never) {
                let w = c.inf.get(w);
                if !matches!(w, Ty::Var(_)) && !is_unit(&w) {
                    return c.mismatch(Span { lo: bl.span.hi - 1, hi: bl.span.hi }, &w, &unit());
                }
            }
            let h = if out.len() == 1 { out.pop().unwrap() } else { H::Block(out) };
            Ok((h, t))
        })
    }

    fn stmt(&mut self, s: &Stmt) -> Res<(H, Ty)> {
        Ok(match &s.k {
            S::Expr(e) => {
                let (h, t) = self.val(e, None)?;
                let u = self.inf.get(&t);
                if self.lint && !is_unit(&u) && !matches!(u, Ty::Never | Ty::Var(_)) && !self.acts(&h) {
                    self.dropped.push(e.span);
                }
                (h, t)
            }
            S::Let(p, t, None) => {
                let P::Bind(x, m) = &p.k else { return err(s.span, "値を後から入れるときは、変数を1つだけ書きます") };
                let ty = match t {
                    Some(t) => self.ty(t)?,
                    None => self.inf.var(),
                };
                let i = self.declare(x, ty, *m, p.span);
                self.uninit.insert(i);
                let mut out = vec![];
                if let Some(t) = t.as_ref().filter(|t| has_range(t)) {
                    self.keep_range(i, t, &mut out)?;
                }
                out.push(unit_h());
                (H::Block(out), unit())
            }
            // let Werewolf w = role else { return };
            // `let [a, b] = v;`。長さが合うことは、証明器が示す
            S::Let(p, None, Some(e)) if p.has_row() && !matches!(e.k, E::Else(..)) => {
                let (h, t) = self.val(e, None)?;
                let q = self.pat(p, &t, true)?;
                (H::If(b(H::Is(b(h), q)), b(unit_h()), b(H::Stuck(p.span))), unit())
            }
            S::Let(p, None, Some(Expr { k: E::Else(a, bl), .. })) if p.refutable() => {
                let r = self.catch_all(a)?;
                let r = self.unwrap_r(r, a.span)?;
                let (h, t) = self.value(r, a.span)?;
                let (eh, et) = self.block(bl, Some(&unit()))?;
                if self.inf.get(&et) != Ty::Never {
                    return err_help(bl.span, "合わなかったときは、この先へ進めません", "return などで抜けます");
                }
                let p = self.pat(p, &t, true)?;
                let ok = H::Else(b(H::Is(b(h), p)), b(H::Const(Value::Bool(false))), Span::default());
                (H::If(b(ok), b(unit_h()), b(eh)), unit())
            }
            S::Let(p, t, Some(e)) => {
                // `let n: usize<1..=9> = read()?;` は、書いた型で読む
                if let Some(ty) = t
                    && let Some(e) = read_as(e, ty)
                {
                    let ty = self.read_base(ty)?;
                    let h = self.to(&e, &ty)?;
                    let h = match (&e.k, t) {
                        (E::Else(_, bl), Some(t)) if bl.last.is_some() && has_range(t) && decl::rangeable(t) => self.ranged(t, h)?,
                        _ => h,
                    };
                    let h = H::Bind(self.pat(p, &ty, false)?, b(h));
                    return Ok((self.keep_ranges(p, t.as_ref(), &e, h)?, unit()));
                }
                let (h, ty) = match t {
                    Some(t) => {
                        let ty = self.ty(t)?;
                        if let Ty::Slice(_) | Ty::Str = ty {
                            return err_help(t.span, "大きさの決まらない型です", "& を付けます");
                        }
                        let h = match &e.k {
                            // 範囲から外れたときも else で受ける
                            E::Else(a, bl) if has_range(t) => {
                                let r = self.catch_all(a)?;
                                let r = self.unwrap_r(r, a.span)?;
                                let h = self.coerce(r, &ty, a.span)?;
                                let h = self.ranged(t, h)?;
                                let (eh, et) = self.block(bl, Some(&ty))?;
                                // 代わりの値も、書いた範囲に入っていないといけない
                                let eh = if self.inf.get(&et) == Ty::Never { eh } else { self.ranged(t, eh)? };
                                H::Else(b(h), b(eh), bl.span)
                            }
                            _ => {
                                let h = self.to(e, &ty)?;
                                self.ranged(t, h)?
                            }
                        };
                        (h, ty)
                    }
                    None => self.val(e, None)?,
                };
                if self.inf.get(&ty) == Ty::Never {
                    // この先の、来ない所でも名前は使える
                    if let P::Bind(x, m) = &p.k {
                        self.declare(x, Ty::Never, *m, p.span);
                    }
                    return Ok((h, Ty::Never));
                }
                let h = H::Bind(self.pat(p, &ty, false)?, b(h));
                (self.keep_ranges(p, t.as_ref(), e, h)?, unit())
            }
            S::Assign(l, op, r) => (self.assign(l, *op, r, s.span)?, unit()),
            S::Assert(e) => {
                if matches!(e.k, E::Bool(false)) {
                    return err_help(e.span, "この assert は、必ず失敗します", "ここには来ないはずなら、unreachable() と書きます");
                }
                let lint = std::mem::replace(&mut self.lint, false);
                let h = self.to(e, &Ty::Bool);
                self.lint = lint;
                (H::Assert(b(h?), e.span), unit())
            }
        })
    }

    /// 値を返すほかに、何かを書き換えたり、流れを変えたりするか
    fn acts(&self, h: &H) -> bool {
        let by_mut = |i: &usize| matches!(self.inf.get(&self.vars[*i].ty), Ty::Mut(_));
        let hit = match h {
            H::MutMethod(..) | H::RefMut(_) | H::Store(..) | H::StoreSame(..) | H::SortKey(..) | H::CallV(..) | H::Break(..) | H::Continue(_) | H::Return(_) | H::Fail(..) | H::Rest => true,
            H::Take(i, ..) | H::Read(Place { root: Root::Slot(i, _), .. }) => by_mut(i),
            _ => false,
        };
        let mut hit = hit;
        h.kids(&mut |h| hit = hit || self.acts(h));
        hit
    }

    /// `read` の型から、変数の型を作る。
    fn read_base(&mut self, t: &TyExpr) -> Res<Ty> {
        Ok(match &t.k {
            TyK::Minus(t, _) => self.read_base(t)?,
            TyK::Tup(v) => Ty::Tup(v.iter().map(|t| self.read_base(t)).collect::<Res<_>>()?),
            TyK::Arr(e, Some(_)) => Ty::Arr(rc(self.read_base(e)?)),
            TyK::Arr(e, None) => {
                if self.ty(e)? != Ty::Char {
                    return err_help(t.span, "長さが要ります", "[u64; n] のように書きます");
                }
                Ty::Vec(rc(Ty::Char))
            }
            _ => self.ty(t)?,
        })
    }
    fn read_ty(&mut self, t: &TyExpr) -> Res<ReadTy> {
        Ok(match &t.k {
            TyK::Minus(t, n) => match self.read_ty(t)? {
                ReadTy::Int(id, r, None) => ReadTy::Int(id, r, Some(b(self.int(n)?))),
                _ => return err(t.span, "- を付けられるのは整数だけです"),
            },
            TyK::Ranged(n, lo, hi, incl) => {
                let id = self.id(&Ty::Int(IntTy::parse(n).unwrap()), t.span);
                ReadTy::Int(id, Some(Box::new((self.int(lo)?, self.int(hi)?, *incl))), None)
            }
            TyK::Tup(v) => ReadTy::Tup(v.iter().map(|t| self.read_ty(t)).collect::<Res<_>>()?),
            TyK::Arr(_, None) => ReadTy::Chars,
            TyK::Arr(e, Some(n)) => ReadTy::Arr(Box::new(self.read_ty(e)?), b(self.int(n)?)),
            _ => match self.ty(t)? {
                ty @ Ty::Int(_) => ReadTy::Int(self.id(&ty, t.span), None, None),
                Ty::F64 => ReadTy::F64,
                Ty::Char => ReadTy::Char,
                Ty::String => ReadTy::Str,
                ty => {
                    let id = self.ts.names.get("Read").and_then(|n| if let Named::Trait(k) = n { Some(*k) } else { None });
                    if let (Ty::Adt(i, a), TyK::Name(n, _)) = (&ty, &t.k)
                        && a.is_empty()
                        && id.is_some_and(|id| self.ts.adts[*i].traits.contains(&id))
                    {
                        let e = Expr { k: E::Call(n.clone(), "read".into(), vec![], vec![]), span: t.span };
                        let e = Expr { k: E::Try(Box::new(e)), span: t.span };
                        self.tries.push((Span { lo: t.span.hi - 1, hi: t.span.hi }, true));
                        return Ok(ReadTy::Own(b(self.to(&e, &ty)?), ty.clone()));
                    }
                    let name = self.show(&ty);
                    return err_help(t.span, format!("{name} は read で読めません"), format!("自分の struct なら impl Read for {name} {{ fn read() -> Self {{ .. }} }} を書くと読めます"));
                }
            },
        })
    }

    /// 親の型として見ているだけで、実際の型がわからない所なら、その型。
    /// 別の子に入れ替えると、元の変数の型と食い違ってしまう。
    fn hidden(&self, l: &Expr) -> Option<Ty> {
        let E::Var(x) = &l.k else { return None };
        let Ty::Mut(t) = self.inf.get(&self.vars[self.lookup(x)?].ty) else { return None };
        let t = self.inf.get(&t);
        (matches!(t, Ty::Dyn(..) | Ty::DynT(_)) || (x == "self" && self.may_be_child(&t))).then_some(t)
    }
    fn hidden_err<X>(&self, l: &Expr, t: &Ty) -> Res<X> {
        err_help(l.span, format!("実際の型は {} の子かもしれないので、丸ごと入れ替えられるとは限りません", self.show(t)), "同じ型でなかったときを else { .. } で書きます")
    }

    /// 自作の型への `b[i] = x`。`b.index_set(i, x)` と同じ。`b[i] += x` なら、`b[i]` を読んでから入れる
    fn index_set(&mut self, a: &Expr, i: &Expr, op: Option<Op>, r: &Expr, span: Span) -> Res<Option<H>> {
        let Ok(t) = self.attempt(|c| Ok(c.place_of(a)?.1)) else { return Ok(None) };
        let t = self.inf.get(&t);
        if !Self::has_methods(&t) {
            return Ok(None);
        }
        if !self.has_base(&t, "IndexSet") {
            return err_help(span, format!("{} の [ ] には書き込めません", self.show(&t)), "has IndexSet<添字の型, 中身の型> を付けて、index_set を書きます");
        }
        let set = |i: Expr, x: Expr| Expr { k: E::Method(Box::new(a.clone()), "index_set".into(), vec![], vec![i, x]), span };
        let Some(op) = op else {
            let (h, _) = self.val(&set(i.clone(), r.clone()), Some(&unit()))?;
            return Ok(Some(h));
        };
        if calls(a) {
            return err_help(span, "この書き方では、左の関数を2回呼ぶことになります", "先に let で変数に入れます");
        }
        // 添字は1回だけ計算する
        let name = " index".to_string();
        let at = Expr { k: E::Var(name.clone()), span: i.span };
        let now = Expr { k: E::Index(Box::new(a.clone()), Box::new(at.clone())), span };
        let x = Expr { k: E::Bin(op, Box::new(now), Box::new(r.clone())), span };
        let first = Stmt { k: S::Let(Pat { k: P::Bind(name, false), span: i.span }, None, Some(i.clone())), span: i.span };
        let last = Stmt { k: S::Expr(set(at, x)), span };
        Ok(Some(self.block(&Block { stmts: vec![first, last], last: None, span }, Some(&unit()))?.0))
    }
    fn assign(&mut self, l: &Expr, op: Option<Op>, r: &Expr, span: Span) -> Res<H> {
        if let E::Index(a, i) = &l.k
            && let Some(h) = self.index_set(a, i, op, r, span)?
        {
            return Ok(h);
        }
        // (a, b) = (b, a)
        if let (E::Tup(ls), None) = (&l.k, op) {
            let mut ps = vec![];
            for l in ls {
                if let Some(t) = self.hidden(l) {
                    return self.hidden_err(l, &t);
                }
                ps.push(self.place_mut(l)?);
            }
            let t = Ty::Tup(ps.iter().map(|p| p.1.clone()).collect());
            let h = self.to(r, &t)?;
            let base = self.vars.len();
            for (_, t) in &ps {
                self.vars.push(Var { name: String::new(), ty: t.clone(), mutable: false, at: None, errs: None, range: None });
            }
            let mut out = vec![H::Bind(PatH::Tup((0..ps.len()).map(|i| PatH::Bind(base + i)).collect()), b(h))];
            for (i, (p, _)) in ps.into_iter().enumerate() {
                let h = H::Read(Place { root: Root::Slot(base + i, span), proj: vec![] });
                let h = self.guard(&p, h, false, ls[i].span)?;
                out.push(H::Store(p, b(h)));
            }
            out.push(unit_h());
            return Ok(H::Block(out));
        }
        // let mut best = &a; best = &b; のように、参照そのものを差し替える
        if let (E::Var(x), None) = (&l.k, op)
            && let Some(i) = self.lookup(x)
            && let (true, true, t @ Ty::Ref(_)) = (self.vars[i].mutable, i >= self.outer, self.inf.get(&self.vars[i].ty))
        {
            let h = self.to(r, &t)?;
            return Ok(H::Store(Place { root: Root::Slot(i, span), proj: vec![] }, b(h)));
        }
        // 宣言だけした変数への、最初の代入
        if let (E::Var(x), None) = (&l.k, op)
            && let Some(i) = self.lookup(x)
                && self.uninit.contains(&i) && i >= self.outer {
                    let t = self.vars[i].ty.clone();
                    let h = self.to(r, &t)?;
                    let h = self.guard(&Place { root: Root::Slot(i, span), proj: vec![] }, h, false, r.span)?;
                    self.uninit.remove(&i);
                    return Ok(H::Bind(PatH::Bind(i), b(h)));
                }
        let Some(op) = op else {
            if let Some(t) = self.hidden(l) {
                let E::Else(v, bl) = &r.k else { return self.hidden_err(l, &t) };
                // h = Werewolf { .. } else { .. }: 実際の型が同じときだけ入れ替える
                let (p, t) = self.place_mut(l)?;
                let r = self.catch_all(v)?;
                let h = self.coerce(r, &t, v.span)?;
                let before = self.uninit.clone();
                let (eh, _) = self.block(bl, Some(&unit()))?;
                self.uninit = before;
                return Ok(H::Else(b(H::StoreSame(p, b(h), v.span)), b(eh), bl.span));
            }
            // 右辺を先に見る。`x = f(x)` で x を移動してから入れ直せる
            let (p, t) = self.place_mut(l)?;
            let h = self.to(r, &t)?;
            let h = self.guard(&p, h, false, r.span)?;
            // 配列は長さが決まっているので、違う長さのものは入れられない
            if let Ty::Arr(_) = self.inf.get(&t) {
                let (old, ..) = self.place_mut(l)?;
                let n = H::Len(old);
                return Ok(H::Store(p, b(H::HasLen(b(h), vec![n], r.span))));
            }
            return Ok(H::Store(p, b(h)));
        };
        // x += y は x = x + y。添字の中で関数を呼ぶときは、2回呼ばないように、場所を先に決めておく
        if calls(l) {
            let (p, t) = self.place_mut(l)?;
            let t = Ty::Mut(rc(t));
            self.id(&t, l.span);
            self.vars.push(Var { name: String::new(), ty: t, mutable: false, at: None, errs: None, range: None });
            let slot = self.vars.len() - 1;
            self.aliases.remove(&slot);
            if let Some(w) = self.written_at(&p) {
                self.aliases.insert(slot, w);
            }
            return self.scoped(|c| {
                c.scopes.last_mut().unwrap().insert(" place".into(), slot);
                let l = Expr { k: E::Var(" place".into()), span: l.span };
                let h = c.assign(&l, Some(op), r, span)?;
                Ok(H::Block(vec![H::Bind(PatH::Bind(slot), b(H::RefMut(p))), h]))
            });
        }
        let e = Expr { k: E::Bin(op, Box::new(l.clone()), Box::new(r.clone())), span };
        let (p, t) = self.place_mut(l)?;
        if let (Op::Cat, Some(_) , _) | (Op::Cat, _, true) = (op, self.elem(&t), matches!(self.inf.get(&t), Ty::String)) {
            let (rp, rt, ..) = self.place_of(r)?;
            let (rt, t) = (self.unref(&rt), self.inf.get(&t));
            let ok = match (self.elem(&t), self.elem(&rt)) {
                (Some(a), Some(c)) => matches!(t, Ty::Vec(_) | Ty::Deque(_)) && self.inf.unify(&a, &c),
                _ => matches!((&t, &rt), (Ty::String, Ty::String | Ty::Str)),
            };
            if !ok {
                return err(span, format!("{} に {} はつなげません", self.show(&t), self.show(&rt)));
            }
            let h = self.guard(&p, H::Read(rp), false, r.span)?;
            return Ok(H::MutMethod(M::Cat, p, vec![h], span));
        }
        let h = self.to(&e, &t)?;
        let h = self.guard(&p, h, false, span)?;
        Ok(H::Store(p, b(h)))
    }
}

fn if_h(head: H, (p, t): (Option<(bool, PatH)>, H), e: H) -> H {
    match p {
        Some((opt, p)) => H::IfBind(b(head), opt, p, b(t), b(e)),
        None => H::If(b(head), b(t), b(e)),
    }
}

/// 場所を表す式の中で、関数を呼んでいるか。
fn calls(e: &Expr) -> bool {
    match &e.k {
        E::Int(..) | E::Var(_) | E::Path(..) => false,
        E::Index(a, i) => calls(a) || calls(i),
        E::Field(a, _) | E::Member(a, _) | E::Neg(a) | E::Not(a) | E::Ref(a, _) | E::As(a, ..) => calls(a),
        E::Bin(_, a, c) => calls(a) || calls(c),
        _ => true,
    }
}
/// 決まらなかった所がある型か。
fn unknown(t: &Ty) -> bool {
    t.any(&|t| matches!(t, Ty::Var(_)))
}
/// どこかに `&mut` を含む型か。借用の検査が無い間は、行き先の無い参照を作れないように制限する。
fn has_mut(t: &Ty) -> bool {
    match t {
        Ty::Mut(_) => true,
        // 引数として受け取るだけなら、行き先が無くなることはない
        Ty::Fn(_, r, _) => has_mut(r),
        t => {
            let mut hit = false;
            t.map(&mut |t| {
                hit = hit || has_mut(t);
                Ty::Never
            });
            hit
        }
    }
}
fn has_len(t: &TyExpr) -> bool {
    match &t.k {
        TyK::Arr(_, n) => n.is_some(),
        TyK::Ref(t, _) => has_len(t),
        _ => false,
    }
}
fn has_range(t: &TyExpr) -> bool {
    match &t.k {
        TyK::Ranged(..) => true,
        TyK::Name(_, v) | TyK::Tup(v) | TyK::Union(v) => v.iter().any(has_range),
        TyK::Num(_) => false,
        TyK::Fn(v, r, _) => v.iter().any(has_range) || has_range(r),
        TyK::Dyn(t) | TyK::Arr(t, _) | TyK::Ref(t, _) | TyK::Minus(t, _) => has_range(t),
    }
}
