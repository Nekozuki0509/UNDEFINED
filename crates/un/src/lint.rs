//! 警告。止めるほどではないが、間違いか、消せるもの。
//!
//! - いつも同じ結果の条件と、要らない `else` は、`prove` が調べたもの
//! - 変数は、関数を後ろから前へたどって「この後で読まれるか」を調べる (`Flow`)
//! - `@suppress` で消したものを、最後に除く

use crate::ast::Op;
use crate::diag::{Error, Span};
use crate::hir::*;
use crate::lex::{Piece, T, lex_range};
use crate::prove::Report;
use crate::types::Ty;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// `@suppress(..)` に書ける名前
pub const NAMES: &[&str] = &["unused", "unused_result", "unused_assign", "unused_mut", "always", "endless", "needless", "unreachable_code"];

#[derive(Clone, Debug)]
pub struct Warning {
    pub name: &'static str,
    /// 今は要らないが、パッケージの外から呼ばれるなら要るかもしれないもの
    pub weak: bool,
    pub error: Error,
}
impl Warning {
    pub fn render(&self, file: &str, src: &str) -> String {
        self.error.render(file, src).replacen("エラー", &format!("{} [{}]", if self.weak { "弱い警告" } else { "警告" }, self.name), 1)
    }
}

pub fn warnings(src: &str, p: &Program, r: &Report) -> Vec<Warning> {
    let mut out: Vec<Warning> = vec![];
    let mut add = |name, span, msg: String, help: &str| out.push(Warning { name, weak: false, error: Error { span, msg, help: Some(help.into()), via: vec![], why: None, from: vec![] } });
    let whole = Span { lo: 0, hi: src.len() as u32 };
    let text = |s: Span| &src[s.lo as usize..s.hi as usize];

    let now = |s: &Span| if r.by_calls.contains(s) { "今の呼び出し方では、" } else { "" };
    for f in r.idle.iter().filter(|f| !f.name.starts_with('_')) {
        add("unused", f.span, format!("{} は一度も呼ばれません", f.name), "中で失敗しないかは、調べていません。わざとなら、名前を _ で始めます");
    }
    let words = words(src);
    let used = |n: &str, not: Span| words.iter().any(|w| w.0 == n && !inside(w.1, not));
    for (n, at, all) in &p.items {
        if !n.starts_with('_') && !used(n, *all) {
            add("unused", *at, format!("{n} は使われていません"), "わざとなら、@suppress(unused) を付けます");
        }
    }
    for (s, yes) in &r.always {
        let word = if *yes { "真" } else { "偽" };
        let help = if text(*s) == "true" && src[..s.lo as usize].trim_end().ends_with("while") { "ずっと回すなら、loop を使います" } else { "条件の書き間違いでなければ、消せます" };
        add("always", *s, format!("この条件は、{}いつも{word}です", now(s)), help);
    }
    for s in &r.needless {
        add("needless", *s, format!("{}中で失敗することが無いので、この else は要りません", now(s)), "消せます。Option の中身なら .unwrap() で取り出せます");
    }
    for s in &r.holds {
        add("needless", *s, format!("{}必ず成り立つと示せているので、この assert は要りません", now(s)), "消せます");
    }
    if let Some(s) = p.allow_at.filter(|_| r.sites.iter().all(|s| s.ok)) {
        add("needless", s, "全部示せているので、allow(panic) は要りません".into(), "消せば、後で失敗する所ができたときに、エラーで気づけます");
    }
    for s in &p.marks {
        add("needless", s.0, format!("{}ので、これは要りません", s.1), "消せます");
    }
    for s in &p.tries {
        add("needless", *s, "失敗することが無いので、この ? は要りません".into(), "消せます");
    }
    let quiet = |s: Span| r.idle.iter().any(|f| inside(s, f.body));
    for s in p.dropped.iter().collect::<HashSet<_>>().into_iter().filter(|s| !quiet(**s)) {
        add("unused_result", *s, "この値は、使われずに捨てられます".into(), "わざとなら let _ = .. と書きます");
    }
    for f in endless(p, &r.reached) {
        add("endless", p.funcs[f].span, format!("{} は、必ず自分を呼び続けるので、終わりません", p.funcs[f].name), "自分を呼ばずに返る場合を書きます");
    }
    let dead: BTreeSet<Span> = p.dead.iter().copied().collect();
    for s in dead.iter().filter(|s| !dead.iter().any(|d| d != *s && inside(**s, *d))) {
        add("unreachable_code", *s, "ここには来ません".into(), "試すために途中で抜けているのでなければ、消せます");
    }
    let mut fixed = HashSet::new();
    for (span, v) in variables(p, &r.reached) {
        let n = v.name;
        // 来ない所で使っているなら、そちらだけを知らせる
        if words.iter().any(|w| w.0 == n && dead.iter().any(|d| inside(w.1, *d))) {
            continue;
        }
        fixed.extend(v.fixed.then_some(span));
        if v.silent {
            continue;
        }
        if !v.read {
            add("unused", span, format!("{n} は使われていません"), "わざとなら、名前を _ で始めます");
            continue;
        }
        if v.mutable && !v.changed {
            add("unused_mut", span, format!("{n} は書き換えないので、mut は要りません"), "mut を消します");
        }
        for (at, _) in v.stores.iter().filter(|s| !s.1) {
            let help = if *at == span { "let x: 型; と宣言だけしておいて、後から値を入れられます" } else { "この代入を消すか、使う前に書き換えていないかを確かめます" };
            add("unused_assign", *at, format!("{n} に入れたこの値は、一度も使われません"), help);
        }
    }

    // 来ない所の中のことは、知らせても役に立たない
    out.retain(|w| w.name == "unreachable_code" || !dead.iter().any(|d| inside(w.error.span, *d)));

    // 外から呼べる関数なら、今の呼び方だけでは決められない。引数の並びも、外の都合で決まっているかもしれない
    for w in &mut out {
        let s = w.error.span;
        let open = || p.written.iter().filter(|f| f.span == s || inside(s, Span { lo: f.span.lo, hi: f.body.hi })).max_by_key(|f| f.span.lo).is_some_and(|f| f.open);
        w.weak = (r.by_calls.contains(&s) || (w.name == "unused" && fixed.contains(&s))) && open();
    }

    // 印を付けて消したもの
    let mut hit = vec![false; p.sups.len()];
    let mut keep = |w: &Warning| {
        let s = w.error.span;
        let mut shown = true;
        for (k, sup) in p.sups.iter().enumerate().filter(|x| x.1.name == w.name) {
            // 定数に付けた always は、その定数を使っている条件に効く
            let by_const = || w.name == "always" && p.items.iter().any(|(n, at, all)| sup.range.hi == all.hi && inside(sup.span, *all) && sup.span < *at && words.iter().any(|x| x.0 == *n && inside(x.1, s)));
            if inside(s, sup.range) || by_const() {
                (hit[k], shown) = (true, false);
            }
        }
        shown
    };
    out.retain(&mut keep);
    // 何も消していない印。needless を消す印は、ほかの印の結果を見てから調べる
    let idle = |s: Span| r.idle.iter().any(|f| inside(s, f.body) || inside(f.span, s)) && s != whole;
    for last in [false, true] {
        for k in 0..p.sups.len() {
            let s = &p.sups[k];
            if hit[k] || (s.name == "needless") != last || idle(s.range) {
                continue;
            }
            let by = (0..p.sups.len()).find(|j| *j != k && p.sups[*j].name == "needless" && inside(s.span, p.sups[*j].range));
            match by {
                Some(j) => hit[j] = true,
                None => out.push(Warning { name: "needless", weak: false, error: Error { span: s.span, msg: format!("{} の警告は出ていないので、この @suppress は要りません", s.name), help: Some("消せます".into()), via: vec![], why: None, from: vec![] } }),
            }
        }
    }
    out.sort_by_key(|w| (w.error.span.lo, w.error.span.hi, w.name));
    out
}

fn inside(s: Span, all: Span) -> bool {
    all.lo <= s.lo && s.hi <= all.hi
}
/// ソースに出てくる名前と、その位置。文字列の `{ }` の中も見る
fn words(src: &str) -> Vec<(String, Span)> {
    fn go(src: &str, s: Span, out: &mut Vec<(String, Span)>) {
        for t in lex_range(src, s).unwrap_or_default() {
            match t.t {
                T::Id(n) => out.push((n, t.span)),
                T::Str(v) => v.iter().for_each(|p| if let Piece::Code(s) = p { go(src, *s, out) }),
                _ => {}
            }
        }
    }
    let mut out = vec![];
    go(src, Span { lo: 0, hi: src.len() as u32 }, &mut out);
    out
}

// ---- 終わらない再帰 ----

/// 必ず自分を呼び続ける関数。「必ず呼ぶ」だけをたどって自分に戻るものを探す
fn endless(p: &Program, reached: &[bool]) -> Vec<usize> {
    let must: Vec<BTreeSet<usize>> = p.funcs.iter().map(|f| sure(p, &f.body).0).collect();
    let back = |f: usize| {
        let (mut seen, mut todo) = (BTreeSet::new(), vec![f]);
        while let Some(g) = todo.pop() {
            for h in &must[g] {
                if *h == f {
                    return true;
                }
                if seen.insert(*h) {
                    todo.push(*h);
                }
            }
        }
        false
    };
    let mut spans = HashSet::new();
    (0..p.funcs.len()).filter(|f| reached[*f] && back(*f) && spans.insert(p.funcs[*f].span)).collect()
}
/// 動かせば必ず呼ぶ関数と、途中で抜けるかもしれないか。抜けるかもしれない所より後は、数えない
fn sure(p: &Program, h: &H) -> (BTreeSet<usize>, bool) {
    let both = |a: (BTreeSet<usize>, bool), b: (BTreeSet<usize>, bool)| (&a.0 & &b.0, a.1 || b.1);
    let mut seq: Vec<&H> = vec![];
    let mut tail = (BTreeSet::new(), false);
    match h {
        H::Bin(Op::And | Op::Or, a, z, _) => {
            seq.push(a);
            tail.1 = sure(p, z).1;
        }
        H::If(c, t, e) | H::IfBind(c, _, _, t, e) => {
            seq.push(c);
            tail = both(sure(p, t), sure(p, e));
        }
        H::Match(s, arms, _) => {
            seq.push(s);
            tail = arms.iter().map(|a| sure(p, &a.2)).reduce(both).unwrap_or(tail);
            tail.1 |= arms.iter().filter_map(|a| a.1.as_ref()).any(|g| sure(p, g).1);
        }
        H::Catch(a, _) => tail.1 = sure(p, a).1,
        H::Sift(a, arms, ..) => {
            tail.1 = sure(p, a).1 || arms.iter().any(|a| sure(p, &a.2).1);
        }
        H::Else(a, e, _) => {
            let (a, e) = (sure(p, a), sure(p, e));
            // a は途中で失敗するかもしれない
            tail = (BTreeSet::new(), a.1 || e.1);
        }
        H::While(c, b, e, _) | H::WhileBind(c, _, _, b, e, _) => {
            seq.push(c);
            tail.1 = exits(b) || exits(e);
        }
        H::For(v, _, b, _) => {
            seq.extend(v);
            tail.1 = exits(b);
        }
        H::Hof(_, a, ..) => seq.push(a),
        H::Fold(a, i, ..) => seq.extend([&**a, &**i]),
        H::SortKey(..) => {}
        H::FillFn(_, _, n, _) => seq.push(n),
        h => {
            h.kids(&mut |h| seq.push(h));
            match h {
                H::Call(k, ..) => tail.0.extend([p.calls[*k].0]),
                H::Return(_) | H::Break(..) | H::Continue(_) | H::Pass(..) | H::Fail(..) => tail.1 = true,
                _ => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    for h in seq {
        let (s, exit) = sure(p, h);
        out.extend(s);
        if exit {
            return (out, true);
        }
    }
    out.extend(tail.0);
    (out, tail.1)
}
/// 中に return などがあるか
fn exits(h: &H) -> bool {
    let mut hit = matches!(h, H::Return(_) | H::Break(..) | H::Continue(_) | H::Pass(..) | H::Fail(..));
    h.kids(&mut |h| hit = hit || exits(h));
    hit
}

// ---- 変数 ----

/// ソースの変数1つぶん。型の引数ごとに作った関数の結果は、まとめる
struct Variable<'a> {
    name: &'a str,
    mutable: bool,
    /// 使わなくても知らせない
    silent: bool,
    /// trait や、値として渡す先などに合わせた引数
    fixed: bool,
    read: bool,
    changed: bool,
    /// 値を入れた所と、その値を後で読むか
    stores: BTreeMap<Span, bool>,
}

fn variables<'a>(p: &'a Program, reached: &[bool]) -> BTreeMap<Span, Variable<'a>> {
    let mut values = HashSet::new();
    let bodies = p.funcs.iter().map(|f| &f.body).chain(p.lambdas.iter().map(|l| &l.body));
    bodies.for_each(|h| fn_values(p, h, &mut values));
    let written: HashMap<Span, bool> = p.written.iter().map(|w| (w.span, w.fixed)).collect();
    let mut out: BTreeMap<Span, Variable> = BTreeMap::new();
    for (k, f) in p.funcs.iter().enumerate().filter(|f| reached[f.0]) {
        let Some(fixed) = written.get(&f.span) else { continue };
        let fixed = *fixed || values.contains(&k);
        let mut c = Flow { p, f, read: Set::new(), changed: Set::new(), stores: BTreeMap::new(), always: vec![], frames: vec![], own: None };
        c.go(&f.body, Set::new());
        f.with.iter().for_each(|h| drop(c.go(h, Set::new())));
        for (i, (at, name)) in f.at.iter().zip(&f.names).enumerate() {
            let Some((span, mutable)) = at else { continue };
            let param = i < f.params;
            let v = out.entry(*span).or_insert(Variable { name, mutable: *mutable, silent: false, fixed: false, read: false, changed: false, stores: BTreeMap::new() });
            v.silent |= name.is_empty() || name.starts_with([' ', '_']) || name == "self";
            v.fixed |= param && fixed;
            v.read |= c.read.contains(&i);
            v.changed |= c.changed.contains(&i);
            for ((_, at), live) in c.stores.iter().filter(|s| s.0.0 == i) {
                *v.stores.entry(at.unwrap_or(*span)).or_insert(false) |= live;
            }
        }
    }
    out
}
/// 値として渡される関数。引数の並びは、渡す先で決まっている
fn fn_values(p: &Program, h: &H, out: &mut HashSet<usize>) {
    if let H::FnVal(k) = h {
        out.insert(p.calls[*k].0);
    }
    h.kids(&mut |h| fn_values(p, h, out));
}

/// この後で読まれるかもしれない変数
type Set = BTreeSet<usize>;

/// 関数を後ろから前へたどる。
struct Flow<'a> {
    p: &'a Program,
    f: &'a FuncH,
    read: Set,
    changed: Set,
    /// 変数と、代入した所。`let` なら `None`
    stores: BTreeMap<(usize, Option<Span>), bool>,
    /// `else` で受ける式の中なら、受けた後で読まれる変数。途中のどこで抜けるかわからない
    always: Vec<Set>,
    /// ループごとの番号と、`break` と `continue` の先で読まれる変数
    frames: Vec<(usize, Set, Set)>,
    /// `x = x + 1` の右辺を見ているなら x。自分を作るために読んだだけなら、使ったとは言わない
    own: Option<usize>,
}
impl<'a> Flow<'a> {
    fn used(&mut self, i: usize, out: &mut Set) {
        out.insert(i);
        if self.own != Some(i) {
            self.read.insert(i);
        }
    }
    fn set(&mut self, i: usize, at: Option<Span>, out: &mut Set) {
        let always = self.always.iter().any(|s| s.contains(&i));
        *self.stores.entry((i, at)).or_insert(false) |= always || out.contains(&i);
        if !always {
            out.remove(&i);
        }
    }
    fn unbind(&self, p: &PatH, out: &mut Set) {
        let mut v = vec![];
        p.slots(&mut v);
        out.retain(|i| !v.contains(i));
    }
    /// 何回も動く所。`f` は、もう一度動くときに読まれる変数を受け取って、始まりで読まれる変数を返す
    fn repeat(&mut self, mut head: Set, f: &mut dyn FnMut(&mut Self, Set) -> Set) -> Set {
        loop {
            let new = &f(self, head.clone()) | &head;
            if new == head {
                return head;
            }
            head = new;
        }
    }
    fn many(&mut self, v: &[&'a H], out: Set) -> Set {
        v.iter().rev().fold(out, |out, h| self.go(h, out))
    }
    /// `out` は、h の後で読まれる変数。返すのは、h の前で読まれる変数
    fn go(&mut self, h: &'a H, mut out: Set) -> Set {
        match h {
            H::Store(Place { root: Root::Slot(i, at), proj }, x) if proj.is_empty() && !matches!(self.f.tys[*i], Ty::Mut(_)) => {
                self.changed.insert(*i);
                self.set(*i, Some(*at), &mut out);
                let old = std::mem::replace(&mut self.own, plain(x).then_some(*i));
                let out = self.go(x, out);
                self.own = old;
                return out;
            }
            H::Bind(p, x) => {
                let mut v = vec![];
                p.slots(&mut v);
                v.into_iter().for_each(|i| self.set(i, None, &mut out));
                return self.go(x, out);
            }
            H::ReadVar(i, ..) => out.retain(|x| x != i),
            H::If(c, t, e) => {
                let (t, e) = (self.go(t, out.clone()), self.go(e, out));
                return self.go(c, &t | &e);
            }
            H::IfBind(c, _, p, t, e) => {
                let (mut t, e) = (self.go(t, out.clone()), self.go(e, out));
                self.unbind(p, &mut t);
                return self.go(c, &t | &e);
            }
            H::Match(s, arms, _) | H::Sift(s, arms, ..) => {
                // 受けなかったエラーは外へ出るので、外の else の先も見る
                let sift = matches!(h, H::Sift(..));
                let mut rest = Set::new();
                for (p, g, h) in arms.iter().rev() {
                    let mut a = self.go(h, out.clone());
                    if let Some(g) = g {
                        a = self.go(g, &a | &rest);
                    }
                    p.iter().for_each(|p| self.unbind(p, &mut a));
                    rest.extend(a);
                }
                if sift {
                    rest.extend(&out);
                    self.always.push(rest.clone());
                    let out = self.go(s, rest);
                    self.always.pop();
                    return out;
                }
                return self.go(s, rest);
            }
            H::Bin(Op::And | Op::Or, a, z, _) => {
                let z = self.go(z, out.clone());
                return self.go(a, &z | &out);
            }
            H::Else(a, e, _) => {
                let e = self.go(e, out.clone());
                out.extend(&e);
                self.always.push(e);
                let out = self.go(a, out);
                self.always.pop();
                return out;
            }
            H::While(c, b, e, id) => {
                let end = self.go(e, out.clone());
                return self.repeat(Set::new(), &mut |s, head| {
                    s.frames.push((*id, out.clone(), head.clone()));
                    let b = s.go(b, head);
                    s.frames.pop();
                    s.go(c, &b | &end)
                });
            }
            H::WhileBind(c, _, p, b, e, id) => {
                let end = self.go(e, out.clone());
                return self.repeat(Set::new(), &mut |s, head| {
                    s.frames.push((*id, out.clone(), head.clone()));
                    let mut b = s.go(b, head);
                    s.frames.pop();
                    s.unbind(p, &mut b);
                    s.go(c, &b | &end)
                });
            }
            H::For(v, p, b, id) => {
                let head = self.repeat(out.clone(), &mut |s, head| {
                    s.frames.push((*id, out.clone(), head.clone()));
                    let mut b = s.go(b, head);
                    s.frames.pop();
                    s.unbind(p, &mut b);
                    b
                });
                return self.many(&v.iter().collect::<Vec<_>>(), head);
            }
            H::Hof(_, a, _, z, _) => {
                let head = self.closure(h, z, out);
                return self.go(a, head);
            }
            H::Fold(a, i, _, _, z, _) => {
                let head = self.closure(h, z, out);
                return self.many(&[a, i], head);
            }
            H::FillFn(i, a, n, _) => {
                let head = self.repeat(out, &mut |s, head| {
                    let mut b = s.go(a, head);
                    b.remove(i);
                    b
                });
                return self.go(n, head);
            }
            H::SortKey(_, _, z) => out = self.closure(h, z, out),
            H::Break(id, v) => {
                let to = self.frames.iter().rfind(|f| f.0 == *id).map_or(Set::new(), |f| f.1.clone());
                return self.go(v, to);
            }
            H::Continue(id) => return self.frames.iter().rfind(|f| f.0 == *id).map_or(Set::new(), |f| f.2.clone()),
            H::Return(v) | H::Fail(v, ..) => return self.go(v, Set::new()),
            H::Catch(a, _) => {
                self.always.push(out.clone());
                let out = self.go(a, out);
                self.always.pop();
                return out;
            }
            H::Take(i, ..) => self.used(*i, &mut out),
            H::Call(k, ..) | H::FnVal(k) => self.p.calls[*k].1.iter().for_each(|i| self.used(*i, &mut out)),
            H::Obj(k, _) => self.p.objs[*k].iter().flat_map(|o| &o.1).for_each(|i| self.used(*i, &mut out)),
            H::Lambda(k) => {
                let l = &self.p.lambdas[*k];
                let frames = std::mem::take(&mut self.frames);
                let always = std::mem::take(&mut self.always);
                let mut inner = self.go(&l.body, Set::new());
                l.params.iter().for_each(|p| self.unbind(p, &mut inner));
                (self.frames, self.always) = (frames, always);
                l.caps.iter().chain(&l.nums).for_each(|i| self.used(*i, &mut out));
            }
            _ => {}
        }
        // 場所を見るもの。中の1つを書き換えるだけなら、残りは元のままなので、読んだのと同じ
        if let H::Read(p) | H::Len(p) | H::RefMut(p) | H::Store(p, _) | H::StoreSame(p, ..) | H::MutMethod(_, p, ..) | H::SortKey(p, ..) = h
            && let Root::Slot(i, _) = p.root
        {
            if !matches!(h, H::Read(_) | H::Len(_)) {
                self.changed.insert(i);
            }
            self.used(i, &mut out);
        }
        let mut kids = vec![];
        h.kids(&mut |h| kids.push(h));
        if let H::SortKey(..) = h {
            kids.pop();
        }
        self.many(&kids, out)
    }
    /// `|x| ..` を、何回も呼ぶもの
    fn closure(&mut self, h: &'a H, body: &'a H, out: Set) -> Set {
        self.repeat(out, &mut |s, head| {
            let mut b = s.go(body, head);
            h.pats().iter().for_each(|p| s.unbind(p, &mut b));
            b
        })
    }
}
/// 数の計算だけでできているか。ほかの所には影響しない
fn plain(h: &H) -> bool {
    let ok = match h {
        H::Const(_) | H::Read(_) | H::Len(_) | H::Bin(..) | H::Fit(..) | H::Wrap(..) | H::Neg(_) | H::Not(_) | H::BitNot(..) | H::ToF(_) => true,
        H::Method(m, ..) => matches!(m, M::Min | M::Max | M::Abs | M::Pow),
        _ => false,
    };
    let mut ok = ok;
    h.kids(&mut |h| ok = ok && plain(h));
    ok
}
