//! 実行。`hir` を木のまま順にたどる(遅いが、単純で正しさを確かめやすい)。
//!
//! 配列や文字列は `Rc` で持ち、書き換えるときに他で使われていれば複製する。
//! なので `let b = a.clone()` は安く、書き換えが他の変数に漏れることはない。

use crate::ast::Op;
use crate::diag::{Error, Span};
use crate::hir::*;
use std::cmp::Ordering;
use std::collections::{HashMap, VecDeque};
use std::io::Write;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub enum Value {
    Int(i128),
    F64(f64),
    Bool(bool),
    Char(char),
    Str(Rc<String>),
    Arr(Rc<VecDeque<Value>>),
    Tup(Rc<Vec<Value>>),
    Map(Rc<Table>),
    Fn(Rc<Fun>),
    /// struct、enum、union の値。どの型かを自分で持っている
    Obj(Rc<Con>, Rc<Vec<Value>>),
    None,
    Some(Rc<Value>),
    /// 始まり、終わり(無ければ終わらない)、逆順か
    Range(i128, Option<i128>, bool),
    /// 変数の番地と、そこからの道
    Ref(Rc<(usize, Vec<usize>)>),
    /// 移動した後の変数
    Moved,
}

/// 関数の値。
#[derive(Debug)]
pub enum Fun {
    /// 関数の番号と、型の引数の数
    Named(usize, Vec<Value>),
    /// `Program::lambdas` の番号と、外から持ってきた値
    Lambda(usize, Vec<Value>),
}

/// Map と Set。入れた順に並ぶ。
/// 消した所は空けておき、半分を越えたら詰める。なので、番号は消すまで変わらない
#[derive(Clone, Debug, Default)]
pub struct Table {
    at: HashMap<Value, usize>,
    ent: Vec<Option<(Value, Value)>>,
    set: bool,
}
impl Table {
    fn get(&self, k: &Value) -> Option<usize> {
        self.at.get(k).copied()
    }
    /// 前に入っていた値を返す。
    fn insert(&mut self, k: Value, v: Value) -> Option<Value> {
        if let Some(i) = self.get(&k) {
            return Some(std::mem::replace(&mut self.ent[i].as_mut().unwrap().1, v));
        }
        self.at.insert(k.clone(), self.ent.len());
        self.ent.push(Some((k, v)));
        None
    }
    fn remove(&mut self, k: &Value) -> Option<Value> {
        let (_, v) = self.ent[self.at.remove(k)?].take()?;
        if self.at.len() * 2 < self.ent.len() {
            self.ent.retain(Option::is_some);
            for (i, e) in self.ent.iter().enumerate() {
                *self.at.get_mut(&e.as_ref().unwrap().0).unwrap() = i;
            }
        }
        Some(v)
    }
    fn iter(&self) -> impl Iterator<Item = (usize, &Value, &Value)> {
        self.ent.iter().enumerate().filter_map(|(i, e)| e.as_ref().map(|(k, v)| (i, k, v)))
    }
    /// `get` や `iter` で得た番号の値
    fn val(&self, i: usize) -> &Value {
        &self.ent[i].as_ref().unwrap().1
    }
}
impl PartialEq for Value {
    fn eq(&self, o: &Value) -> bool {
        self.cmp(o).is_eq()
    }
}
impl Eq for Value {}
impl std::hash::Hash for Value {
    fn hash<S: std::hash::Hasher>(&self, s: &mut S) {
        match self {
            Value::Int(n) => n.hash(s),
            Value::F64(n) => n.to_bits().hash(s),
            Value::Bool(n) => n.hash(s),
            Value::Char(n) => n.hash(s),
            Value::Str(n) => n.hash(s),
            Value::Arr(a) => a.iter().for_each(|v| v.hash(s)),
            Value::Tup(a) => a.iter().for_each(|v| v.hash(s)),
            Value::Obj(c, a) => {
                c.id.hash(s);
                a.iter().for_each(|v| v.hash(s));
            }
            Value::None => 0u8.hash(s),
            Value::Some(v) => v.hash(s),
            _ => {}
        }
    }
}

impl Value {
    pub fn unit() -> Value {
        thread_local!(static U: Rc<Vec<Value>> = Rc::new(vec![]));
        Value::Tup(U.with(|u| u.clone()))
    }
    pub fn str(s: &str) -> Value {
        Value::Str(Rc::new(s.into()))
    }
    pub fn arr(v: impl IntoIterator<Item = Value>) -> Value {
        Value::Arr(Rc::new(v.into_iter().collect()))
    }
    pub fn int(&self) -> i128 {
        if let Value::Int(n) = self { *n } else { unreachable!("整数のはず: {self:?}") }
    }
    pub fn f64(&self) -> f64 {
        if let Value::F64(n) = self { *n } else { unreachable!("f64 のはず: {self:?}") }
    }
    fn bool(&self) -> bool {
        if let Value::Bool(n) = self { *n } else { unreachable!("bool のはず: {self:?}") }
    }
    pub fn s(&self) -> &str {
        if let Value::Str(s) = self { s } else { unreachable!("文字列のはず: {self:?}") }
    }
    fn a(&self) -> &VecDeque<Value> {
        if let Value::Arr(a) = self { a } else { unreachable!("配列のはず: {self:?}") }
    }
    fn arr_mut(&mut self) -> &mut VecDeque<Value> {
        if let Value::Arr(a) = self { Rc::make_mut(a) } else { unreachable!("配列のはず: {self:?}") }
    }
    /// 道を1つ進む。組や struct のフィールド、配列の要素、`Some` の中身
    fn step(&self, i: usize) -> Option<&Value> {
        match self {
            Value::Tup(t) | Value::Obj(_, t) => t.get(i),
            Value::Arr(a) => a.get(i),
            Value::Some(x) => Some(x),
            Value::Map(m) => m.ent.get(i)?.as_ref().map(|e| &e.1),
            _ => None,
        }
    }
    fn step_mut(&mut self, i: usize) -> Option<&mut Value> {
        match self {
            Value::Tup(t) | Value::Obj(_, t) => Rc::make_mut(t).get_mut(i),
            Value::Arr(a) => Rc::make_mut(a).get_mut(i),
            Value::Some(x) => Some(Rc::make_mut(x)),
            Value::Map(m) => Rc::make_mut(m).ent.get_mut(i)?.as_mut().map(|e| &mut e.1),
            _ => None,
        }
    }
    fn opt(v: Option<Value>) -> Value {
        v.map_or(Value::None, |v| Value::Some(Rc::new(v)))
    }
    fn cmp(&self, o: &Value) -> Ordering {
        use Value::*;
        match (self, o) {
            (Int(a), Int(b)) => a.cmp(b),
            (F64(a), F64(b)) => a.total_cmp(b),
            (Bool(a), Bool(b)) => a.cmp(b),
            (Char(a), Char(b)) => a.cmp(b),
            (Str(a), Str(b)) => a.cmp(b),
            (Arr(a), Arr(b)) => lex_cmp(a.iter(), b.iter()),
            (Tup(a), Tup(b)) => lex_cmp(a.iter(), b.iter()),
            (Obj(c, a), Obj(d, b)) => c.id.cmp(&d.id).then_with(|| lex_cmp(a.iter(), b.iter())),
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some(a), Some(b)) => a.cmp(b),
            (Map(a), Map(b)) => {
                let same = a.at.len() == b.at.len() && a.iter().all(|(_, k, v)| b.get(k).is_some_and(|i| b.val(i).cmp(v).is_eq()));
                if same { Ordering::Equal } else { a.at.len().cmp(&b.at.len()).then(Ordering::Less) }
            }
            (Fn(a), Fn(b)) => Rc::as_ptr(a).cmp(&Rc::as_ptr(b)),
            (Range(a, b, c), Range(x, y, z)) => (a, b, c).cmp(&(x, y, z)),
            _ => unreachable!("比べられない値: {self:?} {o:?}"),
        }
    }
}
fn lex_cmp<'a>(a: impl Iterator<Item = &'a Value>, mut b: impl Iterator<Item = &'a Value>) -> Ordering {
    for x in a {
        match b.next() {
            None => return Ordering::Greater,
            Some(y) => match x.cmp(y) {
                Ordering::Equal => {}
                o => return o,
            },
        }
    }
    if b.next().is_some() { Ordering::Less } else { Ordering::Equal }
}

/// 値を文字列にする。`own` は、自分で書いた `show` があれば、その結果を返す
fn write<E>(v: &Value, s: &mut String, own: &mut dyn FnMut(&Value) -> Result<Option<String>, E>) -> Result<(), E> {
    use std::fmt::Write;
    fn list<'a, E>(v: impl Iterator<Item = &'a Value>, s: &mut String, own: &mut dyn FnMut(&Value) -> Result<Option<String>, E>) -> Result<(), E> {
        for (i, x) in v.enumerate() {
            if i > 0 {
                s.push_str(", ");
            }
            write(x, s, own)?;
        }
        Ok(())
    }
    macro_rules! put {
        ($($x:tt)*) => {{ let _ = write!(s, $($x)*); }};
    }
    match v {
        Value::Int(n) => put!("{n}"),
        Value::F64(n) => put!("{n}"),
        Value::Bool(n) => put!("{n}"),
        Value::Char(n) => put!("{n}"),
        Value::Str(n) => s.push_str(n),
        Value::Arr(a) => {
            s.push('[');
            list(a.iter(), s, own)?;
            s.push(']');
        }
        Value::Tup(a) => {
            s.push('(');
            list(a.iter(), s, own)?;
            s.push(')');
        }
        Value::Map(m) => {
            s.push('{');
            for (n, (_, k, v)) in m.iter().enumerate() {
                if n > 0 {
                    s.push_str(", ");
                }
                write(k, s, own)?;
                if !m.set {
                    s.push_str(": ");
                    write(v, s, own)?;
                }
            }
            s.push('}');
        }
        Value::Fn(_) => s.push_str("fn"),
        Value::Obj(c, a) => {
            if let Shape::Case = c.shape {
                return write(&a[0], s, own);
            }
            if let Some(t) = own(v)? {
                s.push_str(&t);
                return Ok(());
            }
            s.push_str(&c.name);
            match &c.shape {
                Shape::Case | Shape::Unit => {}
                Shape::Tuple => {
                    s.push('(');
                    list(a[..a.len() - c.nums].iter(), s, own)?;
                    s.push(')');
                }
                Shape::Named(ns) if ns.is_empty() => {}
                Shape::Named(ns) => {
                    s.push_str(" { ");
                    for (i, (n, x)) in ns.iter().zip(a.iter()).enumerate() {
                        put!("{}{n}: ", if i > 0 { ", " } else { "" });
                        write(x, s, own)?;
                    }
                    s.push_str(" }");
                }
            }
        }
        Value::None => s.push_str("None"),
        Value::Some(x) => {
            s.push_str("Some(");
            write(x, s, own)?;
            s.push(')');
        }
        Value::Range(a, b, _) => put!("{a}..{}", b.map_or(String::new(), |b| b.to_string())),
        Value::Ref(_) | Value::Moved => s.push('?'),
    }
    Ok(())
}
impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let mut s = String::new();
        let _ = write(self, &mut s, &mut |_| Ok::<_, ()>(None));
        f.write_str(&s)
    }
}

/// 式の途中で流れが変わるとき。
enum Ctl {
    Break(usize, Value),
    Continue(usize),
    Return(Value),
    /// 失敗。`else { .. }` があればそこで受け、無ければ panic になる
    Fail(Box<Error>),
    /// エラー。`else` か `match` が受ける
    Throw(Box<Thrown>),
    /// 大事なエラー。`H::Cool` まで来たら `Throw` に戻る
    Hold(Box<Thrown>),
    /// エラーを持って、今の関数を抜ける途中
    Out(Box<Thrown>),
    Panic(Box<Error>),
}
type R = Result<Value, Ctl>;

/// 起きたエラーの値と、起きた所と、通ってきた `?`
struct Thrown {
    v: Value,
    /// 大事なものか。照合用
    crit: bool,
    at: Span,
    /// 起きた関数の `@with`
    note: Option<Rc<String>>,
    /// 通ってきた `?` と、その関数の `@with`
    via: Vec<(Span, Option<Rc<String>>)>,
    /// このエラーに変わる前のエラーと、その起きた所。新しいものが先
    from: Vec<(Value, Span)>,
}
/// `old` を受けて `new` で失敗した。投げ直しただけなら、何もしない
fn changed(new: &mut Thrown, old: Thrown) {
    if new.from.is_empty() && !(new.at == old.at && new.v == old.v) {
        new.from = vec![(old.v, old.at)];
        new.from.extend(old.from);
        new.from.truncate(CAUSES);
    }
}
/// 変わる前のエラーを覚えておく数の上限
const CAUSES: usize = 5;
/// 通ってきた所を覚えておく数の上限
const VIA: usize = 1000;
/// 投げ直されたときのために、受けたエラーを覚えておく数
const CAUGHT: usize = 4;

fn fail<X>(span: Span, msg: String) -> Result<X, Ctl> {
    Err(Ctl::Fail(Box::new(Error { span, msg, help: None, via: vec![], why: None, from: vec![] })))
}

pub struct Vm<'a> {
    p: &'a Program,
    stack: Vec<Value>,
    base: usize,
    /// スタックの始まりの番地と、使ってよい大きさ
    top: usize,
    limit: usize,
    input: Box<dyn Iterator<Item = String> + 'a>,
    out: &'a mut dyn Write,
    /// 最近受けたエラー。`fail e` で投げ直したときに、元の場所を続ける
    caught: VecDeque<Thrown>,
}

/// `a[i].0[j]` のような道の、長さの上限。検査のときに調べてある
pub const MAX_PROJ: usize = 8;

/// `stack` は、使ってよいスタックの大きさ。越えたら、突然落ちる代わりにエラーにする。
pub fn run<'a>(p: &'a Program, input: &'a str, out: &'a mut dyn Write, stack: usize) -> Result<(), Box<Error>> {
    let input = Box::new(input.split_ascii_whitespace().map(String::from));
    let mut vm = Vm { p, stack: vec![], base: 0, top: here(), limit: stack, input, out, caught: VecDeque::new() };
    Err(match vm.call(p.main, vec![], Span::default()) {
        Ok(_) => return Ok(()),
        Err(Ctl::Panic(e) | Ctl::Fail(e)) => e,
        Err(Ctl::Throw(e)) => {
            // 最初からあるエラーは、説明の文だけを見せる
            let text = match &e.v {
                Value::Obj(c, v) if ["InputError", "ParseError"].contains(&c.name.trim()) => v[0].to_string(),
                v => vm.text(v, Span::default()).unwrap_or_else(|_| v.to_string()),
            };
            let from = e.from.iter().map(|(v, s)| (format!("元のエラー: {v}"), *s)).collect();
            let note = |n: Option<Rc<String>>| n.map(|n| n.to_string());
            let via = e.via.into_iter().map(|(s, n)| (s, note(n).unwrap_or_default())).collect();
            Box::new(Error { span: e.at, msg: format!("main が失敗しました: {text}"), help: note(e.note), via, why: None, from })
        }
        Err(_) => unreachable!("ループの外の break"),
    })
}
/// 止まったときに、呼び出し元をたどれるようにする。`main` を呼んだ所は無い
fn called(mut e: Box<Error>, span: Span) -> Ctl {
    if span != Span::default() && e.via.len() < VIA {
        e.via.push((span, String::new()));
    }
    Ctl::Panic(e)
}

/// 今のスタックの、おおよその番地。
#[inline(never)]
fn here() -> usize {
    let x = 0u8;
    std::hint::black_box(&x) as *const u8 as usize
}

impl Vm<'_> {
    /// 呼び出しに付けた `else` では受けない所
    fn sealed(&mut self, h: &H) -> R {
        match self.eval(h) {
            Err(Ctl::Fail(e)) => Err(Ctl::Panic(e)),
            r => r,
        }
    }
    /// 受けたエラーを覚える
    fn keep(&mut self, e: &Thrown) {
        if self.caught.len() == CAUGHT {
            self.caught.pop_front();
        }
        self.caught.push_back(Thrown { v: e.v.clone(), crit: e.crit, at: e.at, note: e.note.clone(), via: e.via.clone(), from: e.from.clone() });
    }
    /// その場で動く `|x| ..` の中。`?` と `fail` は、ここまでで止まり、呼び出しのエラーになる
    fn inner(&mut self, h: &H) -> R {
        match self.eval(h) {
            Err(Ctl::Out(e)) => Err(Ctl::Throw(e)),
            r => r,
        }
    }
    /// 中の整数が、書いた範囲に入っているか
    fn all_in(&mut self, v: &Value, r: &Ranges, span: Span) -> Result<(), Ctl> {
        match r {
            Ranges::Free => Ok(()),
            Ranges::Int(lo, hi, incl) => {
                let (lo, hi) = (self.eval(lo)?.int(), self.eval(hi)?.int() - !*incl as i128);
                if v.int() < lo || v.int() > hi {
                    return fail(span, format!("{v} が {lo}..={hi} に入っていません"));
                }
                Ok(())
            }
            Ranges::Each(r) => v.a().iter().try_for_each(|x| self.all_in(x, r, span)),
            Ranges::Tup(rs) => {
                let Value::Tup(v) = v else { unreachable!("組のはず: {v:?}") };
                v.iter().zip(rs).try_for_each(|(x, r)| self.all_in(x, r, span))
            }
        }
    }
    /// 中身が1つの値を作る
    fn make(&self, k: usize, v: Value) -> Value {
        Value::Obj(self.p.objs[k].as_ref().expect("作り方").0.clone(), Rc::new(vec![v]))
    }
    /// エラーの値を、受ける側の型に合わせる
    fn as_err(&self, errs: &Errs, v: &Value) -> Value {
        let Value::Obj(con, _) = v else { unreachable!("エラーの値") };
        let case = errs.cases.iter().find(|x| x.0 == con.id).map(|x| x.1);
        case.map_or(v.clone(), |k| self.make(k, v.clone()))
    }
    /// 最初に合う腕を実行する。無ければ `None`
    fn arms(&mut self, arms: &[(Option<PatH>, Option<H>, H)], v: Value) -> Option<R> {
        for (p, g, h) in arms {
            if p.as_ref().is_none_or(|p| self.bind(p, &v)) {
                match g.as_ref().map(|g| self.eval(g)) {
                    Some(Err(e)) => return Some(Err(e)),
                    Some(Ok(x)) if !x.bool() => {}
                    _ => return Some(self.eval(h)),
                }
            }
        }
        None
    }
    /// 値の型に合わせて、メソッドを呼ぶ
    fn virt(&mut self, sel: usize, mut a: Vec<Value>, span: Span) -> R {
        let f = match self.follow(&a[0], span)? {
            Value::Obj(c, v) => {
                // 型の引数の数は、値の中から渡す
                let (f, nums) = &self.p.vts[c.adt][&sel];
                let nums: Vec<Value> = nums.iter().map(|i| v[v.len() - c.nums + i].clone()).collect();
                a.extend(nums);
                *f
            }
            Value::Moved => return moved(span),
            v => unreachable!("メソッドを持たない値: {v:?}"),
        };
        self.call(f, a, span)
    }
    /// 文字列にする。自分で書いた `show` があれば呼ぶ
    fn text(&mut self, v: &Value, span: Span) -> Result<String, Ctl> {
        let Some(sel) = self.p.show else { return Ok(v.to_string()) };
        let mut s = String::new();
        write(v, &mut s, &mut |v| match v {
            Value::Obj(c, _) if self.p.vts[c.adt].contains_key(&sel) => Ok(Some(self.virt(sel, vec![v.clone()], span)?.s().to_string())),
            _ => Ok(None),
        })?;
        Ok(s)
    }
    /// 大小を比べる。自分で書いた `cmp` があれば呼ぶ
    fn order(&mut self, a: &Value, c: &Value, span: Span) -> Result<Ordering, Ctl> {
        use Value::*;
        let Option::Some(sel) = self.p.cmp else { return Ok(a.cmp(c)) };
        let (x, y): (Vec<&Value>, Vec<&Value>) = match (a, c) {
            (Arr(x), Arr(y)) => (x.iter().collect(), y.iter().collect()),
            (Tup(x), Tup(y)) => (x.iter().collect(), y.iter().collect()),
            (Some(x), Some(y)) => return self.order(x, y, span),
            (Obj(p, x), Obj(q, y)) => {
                let (f, g) = (self.p.vts[p.adt].get(&sel), self.p.vts[q.adt].get(&sel));
                if let (Option::Some(f), Option::Some(g)) = (f, g)
                    && f.0 == g.0
                {
                    let r = self.virt(sel, vec![a.clone(), c.clone()], span)?;
                    let Obj(r, _) = &r else { unreachable!() };
                    return Ok(match r.name.trim() {
                        "Less" => Ordering::Less,
                        "Equal" => Ordering::Equal,
                        _ => Ordering::Greater,
                    });
                }
                if p.id != q.id {
                    return Ok(p.id.cmp(&q.id));
                }
                (x.iter().collect(), y.iter().collect())
            }
            _ => return Ok(a.cmp(c)),
        };
        for (x, y) in x.iter().zip(&y) {
            let o = self.order(x, y, span)?;
            if o.is_ne() {
                return Ok(o);
            }
        }
        Ok(x.len().cmp(&y.len()))
    }
    /// 前から順に並べる。`cmp` のつじつまが合っていなくても、止まらない
    fn sort<X: Clone>(&mut self, v: &mut [X], key: fn(&X) -> &Value, span: Span) -> Result<(), Ctl> {
        if self.p.cmp.is_none() {
            v.sort_by(|a, b| key(a).cmp(key(b)));
            return Ok(());
        }
        if v.len() < 2 {
            return Ok(());
        }
        let (l, r) = v.split_at_mut(v.len() / 2);
        self.sort(l, key, span)?;
        self.sort(r, key, span)?;
        let (l, r) = (l.to_vec(), r.to_vec());
        let (mut i, mut j) = (0, 0);
        for x in v {
            let left = j == r.len() || (i < l.len() && self.order(key(&l[i]), key(&r[j]), span)?.is_le());
            *x = if left { l[i].clone() } else { r[j].clone() };
            if left { i += 1 } else { j += 1 }
        }
        Ok(())
    }
    fn call(&mut self, f: usize, args: Vec<Value>, span: Span) -> R {
        let fun = &self.p.funcs[f];
        if self.top.abs_diff(here()) > self.limit {
            // `{p}` などから呼ばれたときは、呼んだ所がわからない
            let span = if span == Span::default() { fun.span } else { span };
            return Err(Ctl::Panic(Box::new(Error { span, msg: format!("{} の呼び出しが深すぎます", fun.name), help: None, via: vec![], why: None, from: vec![] })));
        }
        let old = std::mem::replace(&mut self.base, self.stack.len());
        debug_assert_eq!(args.len(), fun.params);
        let first = fun.with.as_ref().map(|_| args.clone());
        self.stack.extend(args);
        self.stack.resize(self.base + fun.slots, Value::Moved);
        let mut r = self.eval(&fun.body);
        if let (Err(Ctl::Out(e)), Some(args), Some(h)) = (&mut r, first, &fun.with) {
            self.stack.truncate(self.base);
            self.stack.extend(args);
            self.stack.resize(self.base + fun.slots, Value::Moved);
            let text = self.eval(h).ok().map(|v| Rc::new(v.to_string()));
            match e.via.last_mut() {
                Some(v) => v.1 = text,
                None => e.note = text,
            }
        }
        self.stack.truncate(self.base);
        self.base = old;
        match r {
            Err(Ctl::Return(v)) => Ok(v),
            // 関数の中の失敗は、呼んだ側の else では受けない
            Err(Ctl::Fail(e) | Ctl::Panic(e)) => Err(called(e, span)),
            Err(Ctl::Out(e)) => Err(Ctl::Throw(e)),
            r => r,
        }
    }

    /// 型の引数として渡す数。
    fn nums(&self, v: &[usize]) -> impl Iterator<Item = Value> {
        v.iter().map(|i| self.stack[self.base + i].clone())
    }
    fn call_value(&mut self, f: &Fun, args: Vec<Value>, span: Span) -> R {
        let (k, caps) = match f {
            Fun::Named(i, nums) => return self.call(*i, args.into_iter().chain(nums.iter().cloned()).collect(), span),
            Fun::Lambda(k, caps) => (*k, caps),
        };
        if self.top.abs_diff(here()) > self.limit {
            return Err(Ctl::Panic(Box::new(Error { span, msg: "関数の呼び出しが深すぎます".into(), help: None, via: vec![], why: None, from: vec![] })));
        }
        let l = &self.p.lambdas[k];
        let old = std::mem::replace(&mut self.base, self.stack.len());
        self.stack.resize(self.base + l.slots, Value::Moved);
        for (i, v) in l.caps.iter().chain(&l.nums).zip(caps) {
            let at = self.base + i;
            self.stack[at] = v.clone();
        }
        for (p, v) in l.params.iter().zip(&args) {
            self.bind(p, v);
        }
        let r = self.eval(&l.body);
        self.stack.truncate(self.base);
        self.base = old;
        match r {
            Err(Ctl::Return(v)) => Ok(v),
            Err(Ctl::Fail(e) | Ctl::Panic(e)) => Err(called(e, span)),
            Err(Ctl::Out(e)) => Err(Ctl::Throw(e)),
            r => r,
        }
    }

    // ---- 場所 ----
    /// 場所を、変数の番地と道に直す。添字の式はここで計算する。
    fn resolve(&mut self, p: &Place) -> Result<(usize, Vec<usize>, Vec<Span>), Ctl> {
        let Root::Slot(i, span) = p.root else { unreachable!("一時的な値への書き込み") };
        let (mut at, mut path) = (self.base + i, vec![]);
        match &self.stack[at] {
            Value::Ref(r) => {
                path = r.1.clone();
                at = r.0;
            }
            Value::Moved => return fail(span, "この変数は、もう移動しています".into()),
            _ => {}
        }
        let mut spans = vec![span; path.len()];
        for x in &p.proj {
            match x {
                Proj::Index(h, s) => {
                    let n = self.eval(h)?.int();
                    // 負の数は、必ず範囲外になる大きな数に直す
                    path.push(usize::try_from(n).unwrap_or(usize::MAX));
                    spans.push(*s);
                }
                Proj::Field(n) => {
                    path.push(*n);
                    spans.push(span);
                }
                Proj::Key(h, s) => {
                    let k = self.eval(h)?;
                    let m = Value::Ref(Rc::new((at, path.clone())));
                    let m = self.follow(&m, *s)?;
                    let Value::Map(m) = m else { unreachable!("Map のはず: {m:?}") };
                    let Some(i) = m.get(&k) else { return no_key(&k, *s) };
                    path.push(i);
                    spans.push(*s);
                }
                Proj::Entry(k, v) => {
                    let (k, v) = (self.eval(k)?, self.eval(v)?);
                    let m = self.walk_mut(at, &path, &spans)?;
                    let Value::Map(m) = m else { unreachable!("Map のはず: {m:?}") };
                    let i = match m.get(&k) {
                        Some(i) => i,
                        None => {
                            let m = Rc::make_mut(m);
                            m.insert(k, v);
                            m.ent.len() - 1
                        }
                    };
                    path.push(i);
                    spans.push(span);
                }
            }
        }
        Ok((at, path, spans))
    }
    fn with_mut<X>(&mut self, p: &Place, f: impl FnOnce(&mut Value) -> X) -> Result<X, Ctl> {
        let (at, path, spans) = self.resolve(p)?;
        Ok(f(self.walk_mut(at, &path, &spans)?))
    }
    fn walk_mut(&mut self, at: usize, path: &[usize], spans: &[Span]) -> Result<&mut Value, Ctl> {
        let mut v = &mut self.stack[at];
        for (&i, &s) in path.iter().zip(spans) {
            let len = if let Value::Arr(a) = v { Some(a.len()) } else { None };
            v = match v.step_mut(i) {
                Some(v) => v,
                None => return lost(i, len, s),
            };
        }
        Ok(v)
    }
    fn with<X>(&mut self, p: &Place, f: impl FnOnce(&Value) -> X) -> Result<X, Ctl> {
        // よくある形を先に済ませる
        if let Root::Temp(h) = &p.root {
            let mut v = self.eval(h)?;
            for x in &p.proj {
                v = match x {
                    Proj::Field(i) => match v.step(*i) {
                        Some(v) => v.clone(),
                        None => return lost(*i, None, Span::default()),
                    },
                    Proj::Index(h, s) => {
                        let i = self.eval(h)?.int();
                        at(&v, i, *s)?.clone()
                    }
                    Proj::Key(h, s) => {
                        let k = self.eval(h)?;
                        let Value::Map(m) = self.follow(&v, *s)? else { unreachable!() };
                        match m.get(&k) {
                            Some(i) => m.val(i).clone(),
                            None => return no_key(&k, *s),
                        }
                    }
                    Proj::Entry(..) => unreachable!("一時的な値への entry"),
                };
            }
            return Ok(f(self.follow(&v, Span::default())?));
        }
        let Root::Slot(i, span) = p.root else { unreachable!() };
        let slot = self.base + i;
        if p.proj.is_empty() {
            let v = &self.stack[slot];
            return match v {
                Value::Moved => moved(span),
                Value::Ref(_) => Ok(f(self.follow(v, span)?)),
                v => Ok(f(v)),
            };
        }
        if p.proj.iter().any(|x| matches!(x, Proj::Key(..) | Proj::Entry(..))) {
            let (at, path, _) = self.resolve(p)?;
            return Ok(f(self.follow(&Value::Ref(Rc::new((at, path))), span)?));
        }
        let mut idx = [0i128; MAX_PROJ];
        for (k, x) in p.proj.iter().enumerate() {
            idx[k] = match x {
                Proj::Index(h, _) => self.eval(h)?.int(),
                Proj::Field(i) => *i as i128,
                _ => unreachable!(),
            };
        }
        let mut v = &self.stack[slot];
        if let Value::Moved = v {
            return moved(span);
        }
        for (x, i) in p.proj.iter().zip(idx) {
            v = self.follow(v, span)?;
            v = match (x, v) {
                (Proj::Field(i), v) => match v.step(*i) {
                    Some(v) => v,
                    None => return lost(*i, None, span),
                },
                (Proj::Index(_, s), v) => at(v, i, *s)?,
                _ => unreachable!(),
            };
        }
        Ok(f(self.follow(v, span)?))
    }
    fn follow<'b>(&'b self, v: &'b Value, span: Span) -> Result<&'b Value, Ctl> {
        let Value::Ref(r) = v else { return Ok(v) };
        let mut v = &self.stack[r.0];
        for i in &r.1 {
            v = match v {
                Value::Arr(_) => at(v, *i as i128, span)?,
                v => match v.step(*i) {
                    Some(v) => v,
                    None => return lost(*i, None, span),
                },
            };
        }
        Ok(v)
    }
    fn range(&self, t: TyId) -> IntRange {
        self.p.ints[t].as_ref().expect("整数の型").0
    }

    // ---- 式 ----
    fn eval(&mut self, h: &H) -> R {
        Ok(match h {
            H::Const(v) => v.clone(),
            H::Read(p) => self.with(p, Value::clone)?,
            H::Take(i, t, span) => {
                let at = self.base + i;
                if self.p.copy[*t] {
                    self.stack[at].clone()
                } else {
                    match std::mem::replace(&mut self.stack[at], Value::Moved) {
                        Value::Moved => return moved(*span),
                        v => v,
                    }
                }
            }
            H::RefMut(p) => {
                let (at, path, spans) = self.resolve(p)?;
                // 参照を作る時点で、範囲の中かを調べておく
                let mut v = &self.stack[at];
                for (i, s) in path.iter().zip(spans) {
                    v = match v {
                        Value::Arr(_) => self::at(v, *i as i128, s)?,
                        v => match v.step(*i) {
                            Some(v) => v,
                            None => return lost(*i, None, s),
                        },
                    };
                }
                Value::Ref(Rc::new((at, path)))
            }
            H::Len(p) => Value::Int(self.with(p, |v| match v {
                Value::Str(s) => s.len(),
                Value::Map(m) => m.at.len(),
                v => v.a().len(),
            })? as i128),
            H::Bin(op, a, c, span) => {
                if let Op::And | Op::Or = op {
                    let x = self.eval(a)?.bool();
                    return if x == (*op == Op::And) { self.eval(c) } else { Ok(Value::Bool(x)) };
                }
                let (x, y) = (self.eval(a)?, self.eval(c)?);
                self.bin(*op, x, y, *span)?
            }
            H::Not(a) => Value::Bool(!self.eval(a)?.bool()),
            H::Neg(a) => match self.eval(a)? {
                Value::F64(x) => Value::F64(-x),
                // 読み込める一番小さい値だけは、符号を変えると収まらない
                x => Value::Int(x.int().saturating_neg()),
            },
            H::Fit(a, t, span) => {
                let v = self.eval(a)?;
                let Value::Int(n) = v else { return Ok(v) };
                let r = self.range(*t);
                if n < r.lo || n > r.hi {
                    let name = &self.p.ints[*t].as_ref().unwrap().1;
                    return fail(*span, format!("結果の {n} が {name} に収まりません"));
                }
                v
            }
            H::ToF(a) => match self.eval(a)? {
                Value::Int(n) => Value::F64(n as f64),
                v => v,
            },
            H::Some(a) => Value::Some(Rc::new(self.eval(a)?)),
            H::Unwrap(a, span) => match self.eval(a)? {
                Value::Some(v) => (*v).clone(),
                _ => return fail(*span, "値がありません (None)".into()),
            },
            H::Else(a, e, span) => match self.eval(a) {
                r @ Err(Ctl::Fail(_) | Ctl::Throw(_)) => {
                    debug_assert!(!matches!(&r, Err(Ctl::Throw(e)) if e.crit), "大事なエラーを else が受けた");
                    if self.p.claims.get(span) == Some(&None) {
                        return wrong(*span);
                    }
                    match (self.eval(e), r) {
                        (Err(Ctl::Out(mut n)), Err(Ctl::Throw(e))) => {
                            changed(&mut n, *e);
                            return Err(Ctl::Out(n));
                        }
                        (x, _) => x?,
                    }
                }
                r => r?,
            },
            H::Pass(a, at) => match self.eval(a) {
                Err(Ctl::Throw(mut e)) => {
                    // 起きた所にそのまま付いている `?` は、並べても同じ行が続くだけ
                    let here = e.via.is_empty() && at.lo <= e.at.hi && e.at.lo <= at.hi;
                    if !here && e.via.len() < VIA {
                        e.via.push((*at, None));
                    }
                    return Err(Ctl::Out(e));
                }
                r => r?,
            },
            H::Fail(a, span, level) => {
                let v = match self.eval(a)? {
                    Value::Obj(c, f) if matches!(c.shape, Shape::Case) => f[0].clone(),
                    v => v,
                };
                // 受けたエラーを投げ直したなら、起きた所は元のまま
                if !matches!(**a, H::Obj(..))
                    && let Some(i) = self.caught.iter().rposition(|t| t.v == v)
                {
                    let mut t = self.caught.remove(i).unwrap();
                    t.via.push((*span, None));
                    t.crit = level.unwrap_or(t.crit);
                    return Err(Ctl::Out(Box::new(t)));
                }
                return Err(Ctl::Out(Box::new(Thrown { v, crit: level.unwrap_or(false), at: *span, note: None, via: vec![], from: vec![] })));
            }
            H::Hot(a, ids) => match self.eval(a) {
                Err(Ctl::Throw(e)) if matches!(&e.v, Value::Obj(c, _) if ids.contains(&c.id)) => return Err(Ctl::Hold(e)),
                r => r?,
            },
            H::Cool(a) => match self.eval(a) {
                Err(Ctl::Hold(e)) => return Err(Ctl::Throw(e)),
                r => r?,
            },
            H::Arg(a) => self.sealed(a)?,
            H::Sift(a, arms, errs, span) => match self.eval(a) {
                Err(Ctl::Throw(e)) => {
                    debug_assert!(!(e.crit && errs.any), "大事なエラーを、名前を書かずに受けた");
                    let v = self.as_err(errs, &e.v);
                    // 腕の中で投げ直すかもしれないので、先に覚える
                    self.keep(&e);
                    return match self.arms(arms, v) {
                        Some(Err(Ctl::Out(mut n))) => {
                            if errs.hook {
                                // `?` を通ってきたことも残す
                                n.via.push((*span, None));
                            }
                            changed(&mut n, *e);
                            Err(Ctl::Out(n))
                        }
                        Some(r) if !errs.hook => r,
                        Some(Err(c)) => Err(c),
                        _ => Err(Ctl::Throw(e)),
                    };
                }
                r => r?,
            },
            H::OrErr(a, k, _) => match self.eval(a) {
                Err(Ctl::Fail(e)) => {
                    let con = self.p.objs[*k].as_ref().expect("作り方").0.clone();
                    return Err(Ctl::Throw(Box::new(Thrown { v: Value::Obj(con, Rc::new(vec![Value::str(&e.msg)])), crit: false, at: e.span, note: None, via: vec![], from: vec![] })));
                }
                r => r?,
            },
            H::Catch(a, c) => {
                match self.eval(a) {
                    Err(Ctl::Throw(e)) => {
                        self.keep(&e);
                        self.make(c.err, self.as_err(&c.errs, &e.v))
                    }
                    r => {
                        let v = r?;
                        self.make(c.ok, v)
                    }
                }
            }
            H::Cond(a, span) => {
                let v = self.eval(a)?;
                if matches!(self.p.claims.get(span), Some(Some(x)) if *x != v.bool()) {
                    return wrong(*span);
                }
                v
            }
            H::Tup(v) => Value::Tup(Rc::new(v.iter().map(|h| self.eval(h)).collect::<Result<_, _>>()?)),
            H::Virt(sel, v, span) => {
                let mut a = Vec::with_capacity(v.len());
                for h in v {
                    a.push(self.eval(h)?);
                }
                self.virt(*sel, a, *span)?
            }
            H::CallV(f, v, span) => {
                let f = self.eval(f)?;
                let Value::Fn(f) = self.follow(&f, *span)?.clone() else { unreachable!("関数のはず: {f:?}") };
                let mut a = Vec::with_capacity(v.len());
                for h in v {
                    a.push(self.eval(h)?);
                }
                self.call_value(&f, a, *span)?
            }
            H::MutMethod(m, p, v, span) => {
                let mut a = Vec::with_capacity(v.len());
                for h in v {
                    a.push(self.sealed(h)?);
                }
                if let (M::Sort, true) = (m, self.p.cmp.is_some()) {
                    let mut v: Vec<Value> = self.with(p, |x| x.a().iter().cloned().collect())?;
                    self.sort(&mut v, |x| x, *span)?;
                    self.with_mut(p, |x| *x = Value::arr(v))?;
                    return Ok(Value::unit());
                }
                self.with_mut(p, |x| mut_method(*m, x, a, *span))??
            }
            H::Call(f, v, span) => {
                let mut a = Vec::with_capacity(v.len());
                for h in v {
                    a.push(self.eval(h)?);
                }
                let (f, nums) = &self.p.calls[*f];
                a.extend(self.nums(nums));
                self.call(*f, a, *span)?
            }
            H::Block(v) => {
                let (last, init) = v.split_last().unwrap();
                for h in init {
                    self.eval(h)?;
                }
                self.eval(last)?
            }
            H::Store(p, v) => {
                let v = self.eval(v)?;
                if let (Root::Slot(i, _), true) = (&p.root, p.proj.is_empty()) {
                    let at = self.base + i;
                    if !matches!(self.stack[at], Value::Ref(_)) {
                        // 「一度も使われない」と警告した値なら、使えないものにしておく
                        let dead = matches!(p.root, Root::Slot(_, s) if self.p.claims.get(&s) == Some(&None));
                        self.stack[at] = if dead { Value::Moved } else { v };
                        return Ok(Value::unit());
                    }
                }
                self.with_mut(p, |x| *x = v)?;
                Value::unit()
            }
            H::Bind(p, v) => {
                let v = self.eval(v)?;
                let ok = self.bind(p, &v);
                debug_assert!(ok);
                Value::unit()
            }
            H::Is(a, p) => {
                let v = self.eval(a)?;
                Value::Bool(self.bind(p, &v))
            }
            H::If(c, t, e) => {
                if self.eval(c)?.bool() {
                    self.eval(t)?
                } else {
                    self.eval(e)?
                }
            }
            H::IfBind(c, opt, p, t, e) => {
                let v = self.eval(c)?;
                if self.bind_opt(*opt, p, v) { self.eval(t)? } else { self.eval(e)? }
            }
            H::Match(s, arms, _) => {
                let v = self.eval(s)?;
                return self.arms(arms, v).expect("match を全部すり抜けた");
            }
            H::While(c, body, e, id) => {
                while self.eval(c)?.bool() {
                    if let Some(v) = self.body(body, *id)? {
                        return Ok(v);
                    }
                }
                self.eval(e)?
            }
            H::WhileBind(c, opt, p, body, e, id) => {
                loop {
                    let v = self.eval(c)?;
                    if !self.bind_opt(*opt, p, v) {
                        break;
                    }
                    if let Some(v) = self.body(body, *id)? {
                        return Ok(v);
                    }
                }
                self.eval(e)?
            }
            H::For(its, p, body, id) => {
                let mut vs = vec![];
                for h in its {
                    vs.push(self.eval(h)?);
                }
                if let [Value::Ref(r)] = &vs[..]
                    && let Value::Map(m) = self.follow(&vs[0], Span::default())?
                {
                    // &mut Map は、値だけを書き換えられる
                    let v: Vec<Value> = m.iter().map(|(i, k, _)| Value::Tup(Rc::new(vec![k.clone(), kid(r, i)]))).collect();
                    vs = vec![Value::arr(v)];
                }
                vs = vs.into_iter().map(flat).collect();
                // 短いほうで止まる。pad だけなら、一番長いものに合わせる
                // `&mut xs` の長さは、回し始めたときに決める
                let mut lens = vec![];
                for v in &vs {
                    lens.push(count(self.follow(v, Span::default())?));
                }
                let len = lens.into_iter().flatten().min().or_else(|| vs.iter().filter_map(padded).max());
                let mut k = 0;
                while len.is_none_or(|n| k < n) {
                    let v = if let [v] = &vs[..] { nth(v, k) } else { Value::Tup(Rc::new(vs.iter().map(|v| nth(v, k)).collect())) };
                    self.bind(p, &v);
                    if self.body(body, *id)?.is_some() {
                        break;
                    }
                    k += 1;
                }
                Value::unit()
            }
            H::Break(id, v) => return Err(Ctl::Break(*id, self.eval(v)?)),
            H::Continue(id) => return Err(Ctl::Continue(*id)),
            H::Return(v) => return Err(Ctl::Return(self.eval(v)?)),
            h => self.eval_rare(h)?,
        })
    }
    /// 型に入らない数を、範囲から1つずつ取り出してしまわないように。とても遠い終わりには、どうせ届かない
    #[inline(never)]
    fn in_type(&self, a: i128, z: Option<i128>, t: TyId, span: Span) -> Result<(), Ctl> {
        let (r, name) = self.p.ints[t].as_ref().expect("整数の型");
        if z.is_none_or(|z| a < z) && (a < r.lo || (a > r.hi - crate::prove::MAX_STEPS && z.is_some_and(|z| z > r.hi.saturating_add(1)))) {
            return fail(span, format!("範囲 {a}..{} は {name} に収まりません", z.map_or(String::new(), |z| z.to_string())));
        }
        Ok(())
    }
    /// 再帰の途中に来ることが少ないもの。`eval` が使うスタックを小さくするために分けてある
    #[inline(never)]
    fn eval_rare(&mut self, h: &H) -> R {
        Ok(match h {
            H::Range(a, z, incl, t, span) => {
                let a = self.eval(a)?.int();
                let z = match z {
                    Some(z) => Some(self.eval(z)?.int().saturating_add(*incl as i128)),
                    None => None,
                };
                self.in_type(a, z, *t, *span)?;
                Value::Range(a, z, false)
            }
            H::Wrap(op, a, c, t) => {
                let (x, y) = (self.eval(a)?.int(), self.eval(c)?.int());
                let r = self.range(*t);
                Value::Int(match op {
                    Op::SAdd => x.saturating_add(y).clamp(r.lo, r.hi),
                    Op::SSub => x.saturating_sub(y).clamp(r.lo, r.hi),
                    Op::SMul => x.saturating_mul(y).clamp(r.lo, r.hi),
                    _ => {
                        let n = match op {
                            Op::WAdd => x.wrapping_add(y),
                            Op::WSub => x.wrapping_sub(y),
                            _ => x.wrapping_mul(y),
                        };
                        wrap(n, r)
                    }
                })
            }
            H::BitCat(a, c, t) => {
                let (x, y) = (self.eval(a)?.int(), self.eval(c)?.int());
                let bits = self.range(*t).bits;
                Value::Int((x << bits) | (y & ((1 << bits) - 1)))
            }
            H::BitNot(a, t) => {
                let r = self.range(*t);
                let x = self.eval(a)?.int();
                Value::Int(if r.signed { !x } else { r.hi - x })
            }
            H::InRange(a, lo, hi, incl, span) => {
                let v = self.eval(a)?;
                let (lo, hi) = (self.eval(lo)?.int(), self.eval(hi)?.int() - !*incl as i128);
                if v.int() < lo || v.int() > hi {
                    return fail(*span, format!("{v} が {lo}..={hi} に入っていません"));
                }
                v
            }
            H::AllIn(a, r, span) => {
                let v = self.eval(a)?;
                let x = self.follow(&v, *span)?.clone();
                self.all_in(&x, r, *span)?;
                v
            }
            H::Reinterpret(a, t, span) => {
                let r = self.range(*t);
                let n = wrap(self.eval(a)?.int(), r);
                // 128ビットの型の、まだ扱えない部分
                if n < r.lo || n > r.hi {
                    return fail(*span, format!("結果が {} に収まりません。今の u128 は半分までです", self.p.ints[*t].as_ref().unwrap().1));
                }
                Value::Int(n)
            }
            H::HasLen(a, dims, span) => {
                let v = self.eval(a)?;
                let mut ns = vec![];
                for d in dims {
                    ns.push(self.eval(d)?.int());
                }
                let n = has_len(self.follow(&v, *span)?, &ns);
                if let Some((want, got)) = n {
                    return fail(*span, format!("長さ {want} の配列のはずですが、{got} 個あります"));
                }
                v
            }
            H::ToInt(a, span) => {
                let x = self.eval(a)?.f64();
                if !x.is_finite() {
                    return fail(*span, format!("{x} は整数にできません"));
                }
                Value::Int(x as i128)
            }
            H::Obj(c, v) => {
                let mut f = vec![Value::Moved; v.len()];
                for (i, h) in v {
                    f[*i] = self.eval(h)?;
                }
                let (c, nums) = self.p.objs[*c].as_ref().expect("作り方の決まった値");
                f.extend(self.nums(nums));
                Value::Obj(c.clone(), Rc::new(f))
            }
            H::Case(a, id, span) => match self.eval(a)? {
                Value::Obj(c, f) if c.id == *id => f[0].clone(),
                v => return fail(*span, format!("別の型の値 {v} が入っています")),
            },
            H::Down(a, ids, span, name) => {
                let v = self.eval(a)?;
                match self.follow(&v, *span)? {
                    Value::Obj(c, _) if ids.contains(&c.id) => {}
                    w => return fail(*span, format!("{w} は {name} ではありません")),
                }
                v
            }
            H::Hof(f, a, p, body, span) => {
                let xs = flat(self.eval(a)?);
                let n = count(&xs);
                if n.is_none() && matches!(f, F::Filter | F::Map | F::All) {
                    return fail(*span, "終わりの無い範囲なので、止まりません".into());
                }
                let (mut out, mut k) = (VecDeque::new(), 0);
                while n.is_none_or(|n| k < n) {
                    let x = nth(&xs, k);
                    self.bind(p, &x);
                    let r = self.inner(body)?;
                    match f {
                        F::Map => out.push_back(r),
                        F::Filter if r.bool() => out.push_back(x),
                        F::Any if r.bool() => return Ok(Value::Bool(true)),
                        F::All if !r.bool() => return Ok(Value::Bool(false)),
                        F::Position if r.bool() => return Ok(Value::opt(Some(Value::Int(k)))),
                        _ => {}
                    }
                    k += 1;
                }
                match f {
                    F::Map | F::Filter => Value::Arr(Rc::new(out)),
                    F::Any => Value::Bool(false),
                    F::All => Value::Bool(true),
                    F::Position => Value::None,
                }
            }
            H::Fold(a, init, pa, px, body, span) => {
                let xs = flat(self.eval(a)?);
                let mut acc = self.eval(init)?;
                let Some(n) = count(&xs) else { return fail(*span, "終わりの無い範囲なので、止まりません".into()) };
                for k in 0..n {
                    self.bind(pa, &acc);
                    self.bind(px, &nth(&xs, k));
                    acc = self.inner(body)?;
                }
                acc
            }
            H::SortKey(p, px, body) => {
                let xs = self.with(p, Value::clone)?;
                let mut v = vec![];
                for x in xs.a() {
                    self.bind(px, x);
                    v.push((self.inner(body)?, x.clone()));
                }
                self.sort(&mut v, |x| &x.0, Span::default())?;
                self.with_mut(p, |x| *x = Value::arr(v.into_iter().map(|x| x.1)))?;
                Value::unit()
            }
            H::MapNew(set, v) => {
                let mut m = Table { set: *set, ..Table::default() };
                for (k, v) in v {
                    let k = self.eval(k)?;
                    let v = match v {
                        Some(v) => self.eval(v)?,
                        None => Value::unit(),
                    };
                    m.insert(k, v);
                }
                Value::Map(Rc::new(m))
            }
            H::FnVal(k) => {
                let (f, nums) = &self.p.calls[*k];
                Value::Fn(Rc::new(Fun::Named(*f, self.nums(nums).collect())))
            }
            H::Lambda(k) => {
                let mut caps = vec![];
                for i in &self.p.lambdas[*k].caps {
                    let v = &self.stack[self.base + i];
                    if let Value::Moved = v {
                        return moved(Span::default());
                    }
                    caps.push(self.follow(v, Span::default())?.clone());
                }
                caps.extend(self.nums(&self.p.lambdas[*k].nums));
                Value::Fn(Rc::new(Fun::Lambda(*k, caps)))
            }
            H::List(v) => Value::Arr(Rc::new(v.iter().map(|h| self.eval(h)).collect::<Result<_, _>>()?)),
            H::Fill(v, n, span) => {
                let v = self.eval(v)?;
                let n = self.size(n, *span)?;
                Value::Arr(Rc::new(vec![v; n].into()))
            }
            H::FillFn(i, v, n, span) => {
                let n = self.size(n, *span)?;
                let mut out = VecDeque::with_capacity(n);
                for k in 0..n {
                    let at = self.base + i;
                    self.stack[at] = Value::Int(k as i128);
                    out.push_back(self.inner(v)?);
                }
                Value::Arr(Rc::new(out))
            }
            H::Fmt(v) => {
                let mut s = String::new();
                for h in v {
                    let v = self.eval(h)?;
                    s += &self.text(&v, Span::default())?;
                }
                Value::Str(Rc::new(s))
            }
            H::Print(v) => {
                let mut s = String::new();
                for (i, h) in v.iter().enumerate() {
                    if i > 0 {
                        s.push(' ');
                    }
                    let v = self.eval(h)?;
                    s += &self.text(&v, Span::default())?;
                }
                s.push('\n');
                // 出力先が閉じられていたら、黙って続ける
                let _ = self.out.write_all(s.as_bytes());
                Value::unit()
            }
            H::Method(m, v, span) => {
                let mut a = Vec::with_capacity(v.len());
                let inside = !matches!(m, M::Slice | M::Cat);
                for (i, h) in v.iter().enumerate() {
                    a.push(if i > 0 && inside { self.sealed(h)? } else { self.eval(h)? });
                }
                self.method(*m, a, *span)?
            }
            H::StoreSame(p, v, span) => {
                let v = self.eval(v)?;
                let same = self.with_mut(p, |x| match (&*x, &v) {
                    (Value::Obj(a, _), Value::Obj(b, _)) if a.id == b.id => {
                        *x = v;
                        true
                    }
                    _ => false,
                })?;
                if !same {
                    return fail(*span, "今入っている値と、型が違います".into());
                }
                Value::unit()
            }
            H::Assert(c, span) => {
                if self.eval(c)?.bool() {
                    if self.p.claims.get(span) == Some(&None) {
                        return wrong(*span);
                    }
                } else if self.p.claims.get(span) == Some(&Some(true)) {
                    return wrong(*span);
                } else {
                    let msg = if matches!(**c, H::Const(_)) { "来ないはずの unreachable() に来ました" } else { "assert が成り立ちません" };
                    return Err(Ctl::Panic(Box::new(Error { span: *span, msg: msg.into(), help: None, via: vec![], why: None, from: vec![] })));
                }
                Value::unit()
            }
            H::Input(t, span) => self.read(t, *span)?,
            H::Stuck(span) => return fail(*span, "配列の長さが、パターンと合いません".into()),
            H::Inner(a, _) => self.inner(a)?,
            _ => unreachable!("eval で扱う"),
        })
    }
    /// ループの中身を1回。`break` されたら、その値を返す。
    fn body(&mut self, h: &H, id: usize) -> Result<Option<Value>, Ctl> {
        match self.eval(h) {
            Ok(_) => Ok(None),
            Err(Ctl::Break(i, v)) if i == id => Ok(Some(v)),
            Err(Ctl::Continue(i)) if i == id => Ok(None),
            Err(e) => Err(e),
        }
    }
    fn size(&mut self, h: &H, span: Span) -> Result<usize, Ctl> {
        let n = self.eval(h)?.int();
        match usize::try_from(n) {
            Ok(n) if n <= 1 << 40 => Ok(n),
            _ => fail(span, format!("配列の長さが {n} になっています")),
        }
    }
    fn bind_opt(&mut self, opt: bool, p: &PatH, v: Value) -> bool {
        match (opt, v) {
            (false, v) => self.bind(p, &v),
            (true, Value::Some(v)) => self.bind(p, &v),
            // `&mut` の Option なら、中身への参照を渡す
            (true, Value::Ref(r)) => match self.follow(&Value::Ref(r.clone()), Span::default()) {
                Ok(Value::Some(_)) => self.bind(p, &kid(&r, 0)),
                _ => false,
            },
            _ => false,
        }
    }
    /// パターンに当てる。当てはまったら変数に入れる。
    fn bind(&mut self, p: &PatH, v: &Value) -> bool {
        match (p, v) {
            (PatH::Wild, _) => true,
            (PatH::Bind(i), v) => {
                let at = self.base + i;
                self.stack[at] = v.clone();
                true
            }
            (PatH::Or(ps), v) => ps.iter().any(|p| self.bind(p, v)),
            (PatH::And(ps), v) => ps.iter().all(|p| self.bind(p, v)),
            // `&mut` の先を見て当て、中身も `&mut` として渡す
            (p, Value::Ref(r)) => match self.follow(v, Span::default()) {
                Ok(d) => {
                    let (d, r) = (d.clone(), r.clone());
                    self.bind_in(p, &d, Some(&r))
                }
                Err(_) => false,
            },
            (p, v) => self.bind_in(p, v, None),
        }
    }
    /// 中身のあるパターン。`r` があれば、`v` はその参照の先
    fn bind_in(&mut self, p: &PatH, v: &Value, r: Option<&(usize, Vec<usize>)>) -> bool {
        let sub = |s: &mut Self, p: &PatH, i: usize, x: &Value| match r {
            Some(r) => s.bind(p, &kid(r, i)),
            None => s.bind(p, x),
        };
        match (p, v) {
            (PatH::Lit(x), v) => x.cmp(v) == Ordering::Equal,
            (PatH::Range(a, z), Value::Int(n)) => (a..=z).contains(&n),
            (PatH::Range(a, z), Value::Char(c)) => (*a..=*z).contains(&(*c as i128)),
            (PatH::Tup(ps), Value::Tup(vs)) => ps.iter().zip(vs.iter()).enumerate().all(|(i, (p, v))| sub(self, p, i, v)),
            (PatH::Some(p), Value::Some(v)) => sub(self, p, 0, v),
            (PatH::None, Value::None) => true,
            (PatH::Row(a, m, z), Value::Arr(v)) => {
                let (n, k) = (v.len(), a.len() + z.len());
                if n < k || (m.is_none() && n != k) {
                    return false;
                }
                a.iter().enumerate().all(|(i, p)| sub(self, p, i, &v[i]))
                    && z.iter().enumerate().all(|(i, p)| sub(self, p, n - z.len() + i, &v[n - z.len() + i]))
                    && m.as_ref().is_none_or(|m| matches!(**m, PatH::Wild) || self.bind(m, &Value::arr(v.range(a.len()..n - z.len()).cloned())))
            }
            (PatH::Is(ids, p), Value::Obj(c, _)) => {
                ids.contains(&c.id)
                    && match r {
                        Some(r) => self.bind(p, &Value::Ref(Rc::new(r.clone()))),
                        None => self.bind(p, v),
                    }
            }
            (PatH::Obj(ids, ps), Value::Obj(c, f)) => ids.contains(&c.id) && ps.iter().all(|(i, p)| sub(self, p, *i, &f[*i])),
            _ => false,
        }
    }

    fn bin(&self, op: Op, x: Value, y: Value, span: Span) -> R {
        use Op::*;
        if let (Value::Int(a), Value::Int(c)) = (&x, &y) {
            let (a, c) = (*a, *c);
            let r = match op {
                Add => a.checked_add(c),
                Sub => a.checked_sub(c),
                Mul => a.checked_mul(c),
                Div | Rem if c == 0 => return fail(span, "0 で割っています".into()),
                // 余りは必ず0以上
                Div => a.checked_div_euclid(c),
                Rem => a.checked_rem_euclid(c),
                BitAnd => Some(a & c),
                BitOr => Some(a | c),
                BitXor => Some(a ^ c),
                Shl if (0..127).contains(&c) => a.checked_mul(1 << c),
                Shr if c >= 0 => Some(a >> c.min(127)),
                Shl | Shr => None,
                Eq => return Ok(Value::Bool(a == c)),
                Ne => return Ok(Value::Bool(a != c)),
                Lt => return Ok(Value::Bool(a < c)),
                Le => return Ok(Value::Bool(a <= c)),
                Gt => return Ok(Value::Bool(a > c)),
                Ge => return Ok(Value::Bool(a >= c)),
                _ => unreachable!(),
            };
            return match r {
                Some(n) => Ok(Value::Int(n)),
                None => fail(span, "計算の途中で128ビットを超えました".into()),
            };
        }
        if let (Value::F64(a), Value::F64(c)) = (&x, &y) {
            return Ok(match op {
                Add => Value::F64(a + c),
                Sub => Value::F64(a - c),
                Mul => Value::F64(a * c),
                Div => Value::F64(a / c),
                Rem => Value::F64(a.rem_euclid(*c)),
                Eq => Value::Bool(a == c),
                Ne => Value::Bool(a != c),
                Lt => Value::Bool(a < c),
                Le => Value::Bool(a <= c),
                Gt => Value::Bool(a > c),
                Ge => Value::Bool(a >= c),
                _ => unreachable!(),
            });
        }
        let o = x.cmp(&y);
        Ok(Value::Bool(match op {
            Eq => o.is_eq(),
            Ne => o.is_ne(),
            Lt => o.is_lt(),
            Le => o.is_le(),
            Gt => o.is_gt(),
            Ge => o.is_ge(),
            _ => unreachable!(),
        }))
    }

    fn method(&mut self, m: M, mut a: Vec<Value>, span: Span) -> R {
        let x = a.remove(0);
        Ok(match m {
            M::Abs => match x {
                Value::F64(n) => Value::F64(n.abs()),
                x => Value::Int(x.int().saturating_abs()),
            },
            M::Pow => match u32::try_from(a[0].int()).ok().and_then(|n| x.int().checked_pow(n)) {
                Some(n) => Value::Int(n),
                None => return fail(span, "計算の途中で128ビットを超えました".into()),
            },
            M::Min | M::Max => {
                let want = if m == M::Min { Ordering::Less } else { Ordering::Greater };
                if let Some(y) = a.pop() {
                    return Ok(if self.order(&y, &x, span)? == want { y } else { x });
                }
                let mut it = x.a().iter();
                let Some(mut best) = it.next().cloned() else { return Ok(Value::None) };
                for v in it {
                    if self.order(v, &best, span)? == want {
                        best = v.clone();
                    }
                }
                Value::opt(Some(best))
            }
            M::Sqrt => Value::F64(x.f64().sqrt()),
            M::Floor => Value::F64(x.f64().floor()),
            M::Ceil => Value::F64(x.f64().ceil()),
            M::Round => Value::F64(x.f64().round()),
            M::ToString => Value::Str(Rc::new(self.text(&x, span)?)),
            M::Order(op) => {
                let o = self.order(&x, &a[0], span)?;
                Value::Bool(match op {
                    Op::Lt => o.is_lt(),
                    Op::Le => o.is_le(),
                    Op::Gt => o.is_gt(),
                    _ => o.is_ge(),
                })
            }
            M::Ext(f) => match crate::builtin::eval(f, &x, &a) {
                Ok(v) => v,
                Err(m) => return fail(span, m),
            },
            M::Fmt(f) => {
                let t = self.text(&x, span)?;
                Value::Str(Rc::new(f.show(&x, t)))
            }
            M::ToDigit | M::Code => {
                let Value::Char(c) = x else { unreachable!() };
                if m == M::Code { Value::Int(c as i128) } else { Value::opt(c.to_digit(10).map(|d| Value::Int(d as i128))) }
            }
            M::Chars => Value::arr(x.s().chars().map(Value::Char)),
            M::Bytes => Value::arr(x.s().bytes().map(|b| Value::Int(b as i128))),
            M::Split => Value::arr(x.s().split(a[0].s()).map(Value::str)),
            M::Trim => Value::str(x.s().trim()),
            M::StartsWith => Value::Bool(x.s().starts_with(a[0].s())),
            M::Parse => {
                let (v, name) = match a[0].int() {
                    -1 => (x.s().parse().ok().map(Value::F64), "f64"),
                    t => {
                        let (r, name) = self.p.ints[t as usize].as_ref().expect("整数の型");
                        (x.s().parse().ok().filter(|n| (r.lo..=r.hi).contains(n)).map(Value::Int), name.as_str())
                    }
                };
                match v {
                    Some(v) => v,
                    None => {
                        let text = format!("{:?} を {name} として読めません", x.s());
                        return Err(Ctl::Throw(Box::new(Thrown { v: self.make(a[1].int() as usize, Value::str(&text)), crit: false, at: span, note: None, via: vec![], from: vec![] })));
                    }
                }
            }
            M::Contains => match &x {
                Value::Map(m) => Value::Bool(m.get(&a[0]).is_some()),
                Value::Str(s) => Value::Bool(s.contains(a[0].s())),
                x => Value::Bool(x.a().iter().any(|v| v.cmp(&a[0]).is_eq())),
            },
            M::Find => Value::opt(x.a().iter().position(|v| v.cmp(&a[0]).is_eq()).map(|i| Value::Int(i as i128))),
            M::Keys | M::Values => {
                let Value::Map(t) = &x else { unreachable!() };
                Value::arr(t.iter().map(|(_, k, v)| if m == M::Keys { k.clone() } else { v.clone() }))
            }
            M::Get if matches!(x, Value::Map(_)) => {
                let Value::Map(m) = &x else { unreachable!() };
                Value::opt(m.get(&a[0]).map(|i| m.val(i).clone()))
            }
            M::Get => Value::opt(usize::try_from(a[0].int()).ok().and_then(|i| x.a().get(i)).cloned()),
            M::First => Value::opt(x.a().front().cloned()),
            M::Last => Value::opt(x.a().back().cloned()),
            M::Sum => match x.a().front() {
                Some(Value::F64(_)) => Value::F64(x.a().iter().map(Value::f64).sum()),
                _ => match x.a().iter().try_fold(0i128, |s, v| s.checked_add(v.int())) {
                    Some(n) => Value::Int(n),
                    None => return fail(span, "計算の途中で128ビットを超えました".into()),
                },
            },
            M::Join => {
                let v = x.a().iter().map(|v| self.text(v, span)).collect::<Result<Vec<_>, _>>()?;
                Value::Str(Rc::new(v.join(a[0].s())))
            }
            M::Rev => match x {
                Value::Range(_, None, _) => return fail(span, "終わりの無い範囲は、逆向きに回せません".into()),
                Value::Range(lo, hi, r) => Value::Range(lo, hi, !r),
                x => Value::arr(x.a().iter().rev().cloned()),
            },
            // 足りない分をこの値で埋める。for の長さは短いほうに合うので、終わりの無い並びとして扱う
            M::Pad => Value::Tup(Rc::new(vec![x, a.pop().unwrap()])),
            M::Slice => {
                let n = x.a().len() as i128;
                let lo = a[0].int();
                let hi = match &a[1] {
                    Value::None => n,
                    v => v.int() + a[2].bool() as i128,
                };
                if lo < 0 || hi < lo || hi > n {
                    return fail(span, format!("{lo}..{hi} は、長さ {n} の配列の範囲から外れています"));
                }
                Value::arr(x.a().range(lo as usize..hi as usize).cloned())
            }
            M::Cat => match (x, a.pop().unwrap()) {
                (Value::Str(mut s), t) => {
                    Rc::make_mut(&mut s).push_str(t.s());
                    Value::Str(s)
                }
                (Value::Arr(mut s), t) => {
                    Rc::make_mut(&mut s).extend(t.a().iter().cloned());
                    Value::Arr(s)
                }
                _ => unreachable!(),
            },
            _ => unreachable!("{m:?}"),
        })
    }

    // ---- 入力 ----
    fn word(&mut self, span: Span) -> Result<String, Ctl> {
        match self.input.next() {
            Some(w) => Ok(w),
            None => fail(span, "入力が足りません".into()),
        }
    }
    fn read(&mut self, t: &ReadTy, span: Span) -> R {
        Ok(match t {
            ReadTy::Int(id, r, minus) => {
                let w = self.word(span)?;
                let Ok(n) = w.parse::<i128>() else { return fail(span, format!("{w} は整数として読めません")) };
                let ir = self.range(*id);
                let name = &self.p.ints[*id].as_ref().unwrap().1;
                if n < ir.lo || n > ir.hi {
                    return fail(span, format!("入力の {n} が {name} に収まりません"));
                }
                if let Some(r) = r {
                    let (lo, hi) = (self.eval(&r.0)?.int(), self.eval(&r.1)?.int() - !r.2 as i128);
                    if n < lo || n > hi {
                        return fail(span, format!("入力の {n} が {lo}..={hi} に入っていません"));
                    }
                }
                let n = match minus {
                    Some(m) => n - self.eval(m)?.int(),
                    None => n,
                };
                if n < ir.lo {
                    return fail(span, format!("引いた結果の {n} が {name} に収まりません"));
                }
                Value::Int(n)
            }
            ReadTy::Own(h, _) => self.eval(h)?,
            ReadTy::F64 => {
                let w = self.word(span)?;
                match w.parse() {
                    Ok(n) => Value::F64(n),
                    Err(_) => return fail(span, format!("{w} は数として読めません")),
                }
            }
            ReadTy::Char => {
                let w = self.word(span)?;
                let mut c = w.chars();
                match (c.next(), c.next()) {
                    (Some(c), None) => Value::Char(c),
                    _ => return fail(span, format!("{w} は1文字ではありません")),
                }
            }
            ReadTy::Str => Value::Str(Rc::new(self.word(span)?)),
            ReadTy::Chars => Value::arr(self.word(span)?.chars().map(Value::Char)),
            ReadTy::Tup(v) => Value::Tup(Rc::new(v.iter().map(|t| self.read(t, span)).collect::<Result<_, _>>()?)),
            ReadTy::Arr(t, n) => {
                let n = self.size(n, span)?;
                let mut v = VecDeque::new();
                for _ in 0..n {
                    v.push_back(self.read(t, span)?);
                }
                Value::Arr(Rc::new(v))
            }
        })
    }
}

/// Map と Set は、並びに直してから回す
fn flat(v: Value) -> Value {
    match v {
        Value::Map(m) if m.set => Value::arr(m.iter().map(|(_, k, _)| k.clone())),
        Value::Map(m) => Value::arr(m.iter().map(|(_, k, v)| Value::Tup(Rc::new(vec![k.clone(), v.clone()])))),
        v => v,
    }
}
fn no_key<X>(k: &Value, span: Span) -> Result<X, Ctl> {
    Err(Ctl::Fail(Box::new(Error { span, msg: format!("キー {k} がありません"), help: Some("足すときは insert(キー, 値) を使います".into()), via: vec![], why: None, from: vec![] })))
}
/// 参照の先の、さらに中の1つへの参照
fn kid(r: &(usize, Vec<usize>), i: usize) -> Value {
    let mut path = r.1.clone();
    path.push(i);
    Value::Ref(Rc::new((r.0, path)))
}
/// 場所をたどれなかったとき。配列なら長さが付く
fn lost<X>(i: usize, len: Option<usize>, span: Span) -> Result<X, Ctl> {
    match len {
        Some(n) => out_of_range(i, n, span),
        None => fail(span, "参照の先の値が、別のものに変わっています".into()),
    }
}
/// 警告に書いたことと、実際の動きが違う
fn wrong<X>(span: Span) -> Result<X, Ctl> {
    Err(Ctl::Panic(Box::new(Error { span, msg: "警告が間違っています".into(), help: None, via: vec![], why: None, from: vec![] })))
}
fn moved<X>(span: Span) -> Result<X, Ctl> {
    Err(Ctl::Panic(Box::new(Error {
        span,
        msg: "この変数は、もう別の所へ移動しています".into(),
        help: Some("移動させたくないときは、& で借りるか .clone() で複製します".into()),
        via: vec![],
        why: None,
        from: vec![],
    })))
}
fn out_of_range<X>(i: usize, n: usize, span: Span) -> Result<X, Ctl> {
    let i = if i == usize::MAX { "負の数".to_string() } else { i.to_string() };
    fail(span, format!("添字が範囲の外です。長さは {n}、添字は {i}"))
}
fn at(v: &Value, i: i128, span: Span) -> Result<&Value, Ctl> {
    let a = v.a();
    match usize::try_from(i).ok().and_then(|i| a.get(i)) {
        Some(v) => Ok(v),
        None => fail(span, format!("添字が範囲の外です。長さは {}、添字は {i}", a.len())),
    }
}
/// 長さの違う所があれば、あるべき長さと実際の長さを返す。
fn has_len(v: &Value, dims: &[i128]) -> Option<(i128, i128)> {
    let (&want, rest) = dims.split_first()?;
    let n = v.a().len() as i128;
    if n != want {
        return Some((want, n));
    }
    if rest.is_empty() { None } else { v.a().iter().find_map(|v| has_len(v, rest)) }
}
fn wrap(n: i128, r: IntRange) -> i128 {
    if r.bits >= 127 {
        return n;
    }
    let m = n & ((1 << r.bits) - 1);
    if r.signed && m >> (r.bits - 1) == 1 { m - (1 << r.bits) } else { m }
}
/// `for` で回せる回数。終わりが無ければ `None`
fn count(v: &Value) -> Option<i128> {
    match v {
        Value::Arr(a) => Some(a.len() as i128),
        Value::Range(a, z, _) => z.map(|z| z.saturating_sub(*a).max(0)),
        _ => None,
    }
}
fn padded(v: &Value) -> Option<i128> {
    if let Value::Tup(t) = v { count(&t[0]) } else { None }
}
fn nth(v: &Value, k: i128) -> Value {
    match v {
        Value::Arr(a) => a[k as usize].clone(),
        // `&mut xs` は、要素への参照を渡す
        Value::Ref(r) => {
            kid(r, k as usize)
        }
        Value::Range(a, _, false) => Value::Int(a + k),
        Value::Range(_, z, true) => Value::Int(z.expect("終わりの無い範囲の rev") - 1 - k),
        // pad: 配列と、足りないときの値
        Value::Tup(t) => t[0].a().get(k as usize).unwrap_or(&t[1]).clone(),
        _ => unreachable!("for で回せない値: {v:?}"),
    }
}

fn mut_method(m: M, x: &mut Value, mut a: Vec<Value>, span: Span) -> R {
    if let Value::Str(s) = x {
        match (m, a.pop().unwrap()) {
            (M::Push, Value::Char(c)) => Rc::make_mut(s).push(c),
            (M::Cat, t) => Rc::make_mut(s).push_str(t.s()),
            _ => unreachable!(),
        }
        return Ok(Value::unit());
    }
    if let Value::Map(t) = x {
        let t = Rc::make_mut(t);
        return Ok(match (m, a.len()) {
            (M::Insert, 2) => {
                let v = a.pop().unwrap();
                Value::opt(t.insert(a.pop().unwrap(), v))
            }
            (M::Insert, _) => {
                Value::Bool(t.insert(a.pop().unwrap(), Value::unit()).is_none())
            }
            (M::Remove, _) => match (t.set, t.remove(&a[0])) {
                (true, r) => Value::Bool(r.is_some()),
                (_, r) => Value::opt(r),
            },
            (M::Clear, _) => {
                *t = Table { set: t.set, ..Table::default() };
                Value::unit()
            }
            _ => unreachable!("{m:?}"),
        });
    }
    let v = x.arr_mut();
    let n = v.len();
    let ix = |k: usize, end: usize| -> Result<usize, Ctl> {
        let i = a[k].int();
        usize::try_from(i).ok().filter(|i| *i < end).map_or_else(|| fail(span, format!("添字が範囲の外です。長さは {n}、添字は {i}")), Ok)
    };
    match m {
        M::Pop => return Ok(Value::opt(v.pop_back())),
        M::PopFront => return Ok(Value::opt(v.pop_front())),
        M::Remove => {
            let i = ix(0, n)?;
            return Ok(v.remove(i).unwrap());
        }
        M::Swap => {
            let (i, j) = (ix(0, n)?, ix(1, n)?);
            v.swap(i, j);
        }
        M::Insert => {
            let i = ix(0, n + 1)?;
            v.insert(i, a.pop().unwrap());
        }
        M::Push => v.push_back(a.pop().unwrap()),
        M::PushFront => v.push_front(a.pop().unwrap()),
        M::Clear => v.clear(),
        M::Truncate => v.truncate(a[0].int().clamp(0, n as i128) as usize),
        M::Sort => v.make_contiguous().sort_by(Value::cmp),
        M::Reverse => v.make_contiguous().reverse(),
        M::Cat => v.extend(a[0].a().iter().cloned()),
        _ => unreachable!("{m:?}"),
    }
    Ok(Value::unit())
}
