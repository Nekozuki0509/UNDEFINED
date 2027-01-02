//! `comptime fn` を展開する。構文解析より前に、ソースを「展開した後のソース」に置き換える。
//!
//! 後の段階は、展開した後のソースだけを見る。展開した後の位置は `Expanded::map` で、人が書いたソースの位置に戻す。
//!
//! 名前がぶつからないように、雛形の中に書いてある小文字の名前には `start·3` のように、何回目の展開かを付ける。
//! `·` は人が書くソースには使えないので、ほかの名前とは重ならない。変数として見つからなければ、`·3` を除いた名前で、関数などを探す。

use crate::diag::{Error, Res, Span, err, err_help};
use crate::lex::{Piece, T, Tok, lex, lex_range};
use crate::parse::{Fragments, KEYWORDS, is_type_name};
use std::collections::{BTreeMap, HashMap, HashSet};

/// 初めから使えるもの。利用者が書くものと同じ書き方で書いてある
const STD: &str = "
comptime fn read(t: Tokens) -> Code match {
    $($m:mut $x:name : $t:input),* => code {
        let ($($m $x),*) = (|| { $(let $x = read<$t>()?;)* ($($x),*) })()
    },
}
";
/// 展開した後のソースの1行目。これで始まるものは、もう展開しない
const HEAD: &str = "//· 展開した後\n";
/// 展開の中の展開の深さと、展開した後の字句の数の上限
const DEEP: usize = 64;
const MANY: usize = 2_000_000;

/// 名前に付けた印を除く
pub fn unmark(x: &str) -> &str {
    x.split('·').next().unwrap()
}
/// 文の中の名前に付いた印を、全部除く
fn plain(s: &str) -> String {
    let mut v = s.split('·');
    let first = v.next().unwrap().to_string();
    v.fold(first, |s, x| s + x.trim_start_matches(|c: char| c.is_ascii_digit()))
}

/// 展開した後のソース
pub struct Expanded {
    pub text: String,
    /// 後ろに付けた標準ライブラリの始まり
    pub std_at: u32,
    /// `text` のどこが、どこから来たか。何も展開しなければ空
    segs: Vec<Seg>,
    calls: Vec<Span>,
    /// 一度も使われない `comptime fn`
    pub idle: Vec<(String, Span)>,
}
struct Seg {
    lo: u32,
    org: Org,
}
/// 字句の出どころ
#[derive(Clone, Copy, Debug)]
enum Org {
    /// 人が書いたもの。展開の引数なら、どの呼び出しか
    User(Span, Option<usize>),
    /// 雛形から来たもの。どの呼び出しかと、雛形の中の位置と、初めからあるものか
    Code(usize, Span, bool),
}
#[derive(Clone)]
struct Tk {
    t: T,
    parts: Vec<(String, Org)>,
}

impl Expanded {
    fn same(src: &str) -> Expanded {
        Expanded { text: src.into(), std_at: std_at(src), segs: vec![], calls: vec![], idle: vec![] }
    }
    fn seg(&self, at: u32) -> Option<&Seg> {
        let k = self.segs.partition_point(|s| s.lo <= at);
        self.segs[..k].last()
    }
    /// 人が書いたソースの位置。2つ目は、雛形の中なら、その位置
    pub fn map(&self, s: Span) -> (Span, Option<Span>) {
        let (Some(a), Some(z)) = (self.seg(s.lo), self.seg(s.hi.saturating_sub(1).max(s.lo))) else { return (s, None) };
        let call = |g: &Seg| match g.org {
            Org::User(_, c) => c,
            Org::Code(c, ..) => Some(c),
        };
        let same = call(a) == call(z);
        let end = |g: &Seg, at: u32, hi: bool| match g.org {
            Org::User(u, c) if c.is_none() || same => (u.lo + at.saturating_sub(g.lo)).min(u.hi),
            Org::User(_, c) => self.side(c.unwrap(), hi),
            Org::Code(c, ..) => self.side(c, hi),
        };
        let out = Span { lo: end(a, s.lo, false), hi: end(z, s.hi, true) };
        let out = match call(a) {
            Some(c) if out.lo > out.hi => self.calls[c],
            _ => out,
        };
        (out, if let Org::Code(_, d, false) = a.org { Some(d) } else { None })
    }
    fn side(&self, c: usize, hi: bool) -> u32 {
        if hi { self.calls[c].hi } else { self.calls[c].lo }
    }
    /// 人が書いた所か。雛形から来たのでなければ true
    pub fn user(&self, s: Span) -> bool {
        s.lo < self.std_at && !matches!(self.seg(s.lo), Some(Seg { org: Org::Code(..), .. }))
    }
    /// 引数に書いた名前を、同じ引数のほかの所でも使っているか
    fn also(&self, s: Span) -> bool {
        let at = |g: &Seg| if let Org::User(u, Some(c)) = g.org { Some((u, c)) } else { None };
        let Some((_, c)) = self.segs.iter().filter_map(at).find(|x| x.0 == s) else { return false };
        let word = |k: usize| self.text[self.segs[k].lo as usize..self.segs.get(k + 1).map_or(self.text.len(), |g| g.lo as usize)].trim();
        let Some(me) = (0..self.segs.len()).find(|k| at(&self.segs[*k]).is_some_and(|x| x.0 == s)) else { return false };
        (0..self.segs.len()).any(|k| at(&self.segs[k]).is_some_and(|x| x.1 == c && x.0 != s) && word(k) == word(me))
    }
    /// 雛形のこの位置が、何回展開されたか
    pub fn times(&self, def: Span) -> usize {
        self.segs.iter().filter(|s| matches!(s.org, Org::Code(_, d, false) if d.lo <= def.lo && def.lo < d.hi)).count()
    }
    /// エラーの位置を、人が書いたソースの位置に直す
    pub fn fix(&self, mut e: Error) -> Error {
        // 標準ライブラリの中の位置は見せず、呼んだ所を示す
        let inside = |s: &Span| s.lo >= self.std_at;
        if inside(&e.span) {
            let at = e.via.iter().map(|v| v.0).chain(e.from.iter().map(|f| f.1)).find(|s| !inside(s));
            e.span = at.unwrap_or(Span { lo: 0, hi: 0 });
            e.help.get_or_insert("標準ライブラリの関数の中で起きました".into());
        }
        e.via.retain(|v| !inside(&v.0));
        e.from.retain(|f| !inside(&f.1));
        e.why = e.why.filter(|w| !inside(&w.1));
        if self.segs.is_empty() {
            return e;
        }
        let (s, def) = self.map(e.span);
        e.span = s;
        e.msg = plain(&e.msg);
        e.help = e.help.map(|h| plain(&h));
        // 雛形の中の ? は、外の ? と同じ所になる
        e.via.retain(|v| self.user(v.0) || !matches!(self.seg(v.0.hi.saturating_sub(1)), Some(Seg { org: Org::Code(..), .. })));
        e.via = e.via.into_iter().map(|(s, n)| (self.map(s).0, plain(&n))).collect();
        e.why = e.why.map(|(t, s)| (plain(&t), self.map(s).0));
        e.from = e.from.into_iter().map(|(t, s)| (plain(&t), self.map(s).0)).collect();
        if let Some(d) = def {
            e.from.insert(0, ("comptime fn の中の、この部分です:".into(), d));
        }
        e
    }
}
/// `comptime fn` 1つ
struct Def {
    name: String,
    span: Span,
    std: bool,
    arms: Vec<(Vec<M>, Vec<C>)>,
    used: bool,
}
/// 受け取る形
enum M {
    Tok(T, String),
    Var(String, Kind),
    Rep(Vec<M>, Option<(T, String)>, char),
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind {
    Name,
    Type,
    Expr,
    Pat,
    Block,
    /// 字句1つか、括弧で囲んだもの
    Token,
    /// `mut`。無くてもよい
    Mut,
    /// `read` で読める型。`usize - 1` も書ける
    Input,
}
const KINDS: &[(&str, Kind, &str)] = &[
    ("name", Kind::Name, "名前"),
    ("type", Kind::Type, "型"),
    ("expr", Kind::Expr, "式"),
    ("pat", Kind::Pat, "パターン"),
    ("block", Kind::Block, "{ .. }"),
    ("token", Kind::Token, "何か"),
    ("mut", Kind::Mut, "mut"),
    ("input", Kind::Input, "読む型"),
];
/// 雛形
enum C {
    Tok(Tk),
    /// 中に式のある文字列
    Str(String, Span, Vec<Span>),
    Var(String, Span),
    Rep(Vec<C>, Option<Tk>, Span),
}
#[derive(Clone)]
enum Bind {
    One(Kind, Vec<Tk>),
    Many(Vec<Bind>),
}
type Binds = HashMap<String, Bind>;

/// 標準ライブラリの前に置く行。人が書くソースには現れない
const MARK: &str = "\n//· 標準ライブラリ\n";
const LIB: &str = include_str!("std.un");
pub fn std_at(text: &str) -> u32 {
    text.find(MARK).unwrap_or(text.len()) as u32
}
/// 使っている関数だけを、後ろに付ける
fn with_std(mut e: Expanded) -> Expanded {
    e.std_at = e.text.len() as u32;
    let words = |s: &str| -> HashSet<String> { s.split(|c: char| !c.is_alphanumeric() && c != '_').map(String::from).collect() };
    let mut used = words(&e.text);
    // (impl の行, 関数の名前, 関数)
    let mut all: Vec<(&str, &str, String)> = vec![];
    let mut head = "";
    for l in LIB.lines() {
        if l.starts_with("impl") {
            head = l;
        } else if let Some(f) = l.strip_prefix("    fn ") {
            all.push((head, f.split(['(', '<']).next().unwrap(), l.into()));
        } else if l.starts_with("    ") && !l.starts_with("    ///") {
            let f = &mut all.last_mut().expect("関数の中").2;
            f.push('\n');
            f.push_str(l);
        }
    }
    let mut take = vec![false; all.len()];
    loop {
        let new: Vec<usize> = (0..all.len()).filter(|i| !take[*i] && used.contains(all[*i].1)).collect();
        if new.is_empty() {
            break;
        }
        for i in new {
            take[i] = true;
            used.extend(words(&all[i].2));
        }
    }
    let mut last = "";
    for (_, (h, _, f)) in all.iter().enumerate().filter(|x| take[x.0]) {
        if last.is_empty() {
            e.text += MARK;
        }
        if *h != last {
            e.text += if last.is_empty() { "" } else { "}\n" };
            e.text += h;
            e.text.push('\n');
            last = h;
        }
        e.text += f;
        e.text.push('\n');
    }
    if !last.is_empty() {
        e.text += "}\n";
    }
    e
}
pub fn expand(src: &str) -> Res<Expanded> {
    if src.starts_with(HEAD) || src.contains(MARK) {
        return Ok(Expanded::same(src));
    }
    user(src).map(with_std)
}
/// 人が書いた分だけを展開する
fn user(src: &str) -> Res<Expanded> {
    if src.starts_with(HEAD) {
        return Ok(Expanded::same(src));
    }
    let toks = lex(src)?;
    if let Some(t) = toks.iter().find(|t| matches!(&t.t, T::Id(x) if x.contains('·'))) {
        return err(t.span, "使えない文字です: ·");
    }
    let n = toks.len() - 1;
    let word = |i: usize, w: &str| matches!(toks.get(i).map(|t| &t.t), Some(T::Id(x)) if x == w);
    if !(0..n).any(|i| toks[i].t == T::P("@") && matches!(toks[i + 1].t, T::Id(_)) || word(i, "comptime")) {
        return Ok(Expanded::same(src));
    }
    let mut x = Ex { defs: vec![], calls: vec![], count: 0 };
    let std = lex(STD)?;
    let mut i = 0;
    while i + 1 < std.len() {
        i = x.def(STD, &std, i, true)?;
    }
    // 宣言は、どこにあってもよい
    let (mut rest, mut depth) = (vec![], 0);
    let mut i = 0;
    while i < n {
        let p = i + (word(i, "pub") || word(i, "pkg")) as usize;
        if depth == 0 && word(p, "comptime") && word(p + 1, "fn") {
            i = x.def(src, &toks, p, false)?;
            continue;
        }
        depth += shift(&toks[i].t);
        let s = toks[i].span;
        rest.push(Tk { t: toks[i].t.clone(), parts: vec![(src[s.lo as usize..s.hi as usize].into(), Org::User(s, None))] });
        i += 1;
    }
    let out = x.run(rest, At::File, 0)?;
    let mut e = Expanded { text: HEAD.into(), std_at: 0, segs: vec![], calls: x.calls, idle: vec![] };
    if e.calls.is_empty() && x.defs.iter().all(|d| d.std) {
        return Ok(Expanded::same(src));
    }
    let mut last: Option<Org> = None;
    for (k, t) in out.iter().enumerate() {
        match (last, t.parts[0].1) {
            (None, _) => {}
            // 続けて書いてあるものは、続けて書く
            (Some(Org::User(a, Some(_))), Org::User(z, Some(_))) | (Some(Org::Code(_, a, _)), Org::Code(_, z, _)) if a.hi == z.lo => {}
            // 展開の外は、空白やコメントもそのまま残す
            (Some(a), z) if let (Some(a), Some(z)) = (out_side(&e.calls, a, true), out_side(&e.calls, z, false))
                && a <= z
                && lex_range(src, Span { lo: a, hi: z }).is_ok_and(|v| v.len() == 1) => e.text += &src[a as usize..z as usize],
            _ if glued(&out[k - 1].t, &t.t) => {}
            _ => e.text.push(' '),
        }
        for (s, org) in &t.parts {
            let lo = e.text.len() as u32;
            e.text += s;
            e.segs.push(Seg { lo, org: *org });
            last = Some(*org);
        }
    }
    e.text.push('\n');
    e.idle = x.defs.into_iter().filter(|d| !d.std && !d.used && !d.name.starts_with('_')).map(|d| (d.name, d.span)).collect();
    Ok(e)
}
/// 展開の外から見たときの、終わりか始まりの位置
fn out_side(calls: &[Span], o: Org, hi: bool) -> Option<u32> {
    let s = match o {
        Org::User(s, None) => s,
        Org::User(_, Some(c)) | Org::Code(c, ..) => calls[c],
    };
    Some(if hi { s.hi } else { s.lo })
}
fn shift(t: &T) -> i32 {
    match t {
        T::P("(" | "[" | "{") => 1,
        T::P(")" | "]" | "}") => -1,
        _ => 0,
    }
}
fn glued(a: &T, z: &T) -> bool {
    matches!(a, T::P("(" | "[" | "." | "::" | "&" | "@")) || matches!(z, T::P(")" | "]" | "," | ";" | ":" | "." | "::" | "?"))
}
/// `i` の括弧に対応する、閉じる括弧の位置
fn close<X>(v: &[X], i: usize, t: impl Fn(&X) -> &T) -> Option<usize> {
    let mut d = 0;
    (i..v.len()).find(|k| {
        d += shift(t(&v[*k]));
        d == 0
    })
}

/// 展開したものを置く所
#[derive(Clone, Copy, PartialEq)]
enum At {
    /// ファイルか、文の並び
    File,
    /// 別の展開の結果。文の並びかもしれない
    Code,
    /// 引数の中
    Args,
}
struct Ex {
    defs: Vec<Def>,
    calls: Vec<Span>,
    count: usize,
}

impl Ex {
    // ---- 宣言を読む ----
    /// `comptime` の位置から読み、次の位置を返す
    fn def(&mut self, src: &str, v: &[Tok], i: usize, std: bool) -> Res<usize> {
        let T::Id(name) = &v[i + 2].t else { return err(v[i + 2].span, "comptime fn の名前が来るはずです") };
        let span = v[i + 2].span;
        if BUILTIN.contains(&name.as_str()) {
            return err(span, format!("@{name} は言語の印なので、同じ名前は付けられません"));
        }
        if self.defs.iter().any(|d| d.name == *name) {
            return err(span, if self.defs.iter().any(|d| d.name == *name && d.std) { format!("@{name} は、初めからあります") } else { format!("comptime fn {name} が2つあります") });
        }
        let head = ["(", "", ":", "Tokens", ")", "->", "Code", "match", "{"];
        let mut k = i + 3;
        for w in head {
            let ok = match &v[k].t {
                T::Id(x) => w.is_empty() || x == w,
                T::P(p) => *p == w,
                _ => false,
            };
            if !ok {
                return err_help(v[k].span, "今作れる comptime fn は、字句の並びを受け取る形だけです", format!("comptime fn {name}(t: Tokens) -> Code match {{ 形 => code {{ .. }}, }} と書きます"));
            }
            k += 1;
        }
        let Some(end) = close(v, k - 1, |t| &t.t) else { return err(v[k - 1].span, "{ が閉じていません") };
        let mut arms = vec![];
        while k < end {
            let Some(z) = (k..end).find(|z| v[*z].t == T::P("=>") && matches!(&v[*z + 1].t, T::Id(x) if x == "code") && v[*z + 2].t == T::P("{")) else {
                return err(v[k].span, "形の後には => code { .. } が要ります");
            };
            let mut names = vec![];
            let pat = Self::shape(src, &v[k..z], &mut names)?;
            let q = close(v, z + 2, |t| &t.t).filter(|q| *q < end).ok_or(()).or_else(|()| err(v[z + 2].span, "{ が閉じていません"))?;
            let body = Self::code(src, &v[z + 3..q], std, &names)?;
            arms.push((pat, body));
            k = q + 1;
            if v[k].t == T::P(",") {
                k += 1;
            } else if k < end {
                return err(v[k].span, ", が来るはずです");
            }
        }
        if arms.is_empty() {
            return err(span, format!("comptime fn {name} に、受け取る形がありません"));
        }
        self.defs.push(Def { name: name.clone(), span, std, arms, used: false });
        Ok(end + 1)
    }
    /// `$( .. )` の中身の範囲と、区切りと、`*` `+` `?` の位置
    fn rep(v: &[Tok], i: usize) -> Res<(usize, Option<usize>, usize)> {
        let Some(z) = close(v, i + 1, |t| &t.t) else { return err(v[i + 1].span, "( が閉じていません") };
        let op = |k: usize| matches!(v.get(k).map(|t| &t.t), Some(T::P("*" | "+" | "?")));
        if op(z + 1) {
            Ok((z, None, z + 1))
        } else if op(z + 2) {
            Ok((z, Some(z + 1), z + 2))
        } else {
            err_help(v[i].span.to(v[z].span), "$( .. ) の後に、くり返しの印がありません", "0回以上なら *、1回以上なら +、あるか無いかなら ?。区切りは $( .. ),* のように、印の前に書きます")
        }
    }
    fn shape(src: &str, v: &[Tok], names: &mut Vec<String>) -> Res<Vec<M>> {
        let mut out = vec![];
        let mut i = 0;
        let text = |t: &Tok| src[t.span.lo as usize..t.span.hi as usize].to_string();
        while i < v.len() {
            match (&v[i].t, v.get(i + 1).map(|t| &t.t)) {
                (T::P("$"), Some(T::P("("))) => {
                    let (z, sep, op) = Self::rep(v, i)?;
                    let inner = Self::shape(src, &v[i + 2..z], names)?;
                    let T::P(o) = v[op].t else { unreachable!() };
                    out.push(M::Rep(inner, sep.map(|s| (v[s].t.clone(), text(&v[s]))), o.chars().next().unwrap()));
                    i = op + 1;
                }
                (T::P("$"), Some(T::Id(x))) => {
                    let all = KINDS.iter().map(|k| k.0).collect::<Vec<_>>().join("、");
                    let kind = match (v.get(i + 2).map(|t| &t.t), v.get(i + 3).map(|t| &t.t)) {
                        (Some(T::P(":")), Some(T::Id(k))) => KINDS.iter().find(|q| q.0 == k),
                        _ => None,
                    };
                    let Some(k) = kind else { return err_help(v[i].span.to(v[i + 1].span), format!("${x} が何を受け取るかがわかりません"), format!("${x}:expr のように書きます。書けるのは {all} です")) };
                    if names.contains(x) {
                        return err(v[i + 1].span, format!("${x} が2つあります"));
                    }
                    names.push(x.clone());
                    out.push(M::Var(x.clone(), k.1));
                    i += 4;
                }
                (T::P("$"), _) => return err(v[i].span, "$ の後には、名前か ( が来ます"),
                _ => {
                    out.push(M::Tok(v[i].t.clone(), text(&v[i])));
                    i += 1;
                }
            }
        }
        Ok(out)
    }
    fn code(src: &str, v: &[Tok], std: bool, names: &[String]) -> Res<Vec<C>> {
        let mut out = vec![];
        let mut i = 0;
        let tk = |t: &Tok| Tk { t: t.t.clone(), parts: vec![(src[t.span.lo as usize..t.span.hi as usize].into(), Org::Code(0, t.span, std))] };
        let known = |x: &String, s: Span| if names.contains(x) { Ok(()) } else { err(s, format!("${x} は、受け取る形の中にありません")) };
        while i < v.len() {
            match (&v[i].t, v.get(i + 1).map(|t| &t.t)) {
                (T::P("$"), Some(T::P("("))) => {
                    let (z, sep, op) = Self::rep(v, i)?;
                    let inner = Self::code(src, &v[i + 2..z], std, names)?;
                    fn any(v: &[C]) -> bool {
                        v.iter().any(|c| match c {
                            C::Var(..) => true,
                            C::Rep(v, ..) => any(v),
                            C::Str(_, _, v) => !v.is_empty(),
                            C::Tok(_) => false,
                        })
                    }
                    let span = v[i].span.to(v[z].span);
                    if !any(&inner) {
                        return err(span, "中に $ の付いた名前が無いので、何回くり返すかがわかりません");
                    }
                    out.push(C::Rep(inner, sep.map(|s| tk(&v[s])), span));
                    i = op + 1;
                }
                (T::P("$"), Some(T::Id(x))) => {
                    let s = v[i].span.to(v[i + 1].span);
                    known(x, s)?;
                    out.push(C::Var(x.clone(), s));
                    i += 2;
                }
                (T::P("$"), _) => return err(v[i].span, "$ の後には、名前か ( が来ます"),
                (T::Str(p), _) if p.iter().any(|p| matches!(p, Piece::Code(_))) => {
                    let code: Vec<Span> = p.iter().filter_map(|p| if let Piece::Code(s) = p { Some(*s) } else { None }).collect();
                    for s in &code {
                        let q = lex_range(src, *s)?;
                        for w in q.windows(2).filter(|w| w[0].t == T::P("$")) {
                            let T::Id(x) = &w[1].t else { return err(w[0].span, "$ の後には、名前が来ます") };
                            known(x, w[0].span.to(w[1].span))?;
                        }
                    }
                    out.push(C::Str(src.into(), v[i].span, code));
                    i += 1;
                }
                (T::Id(x), next) => {
                    let mut t = tk(&v[i]);
                    let before = i.checked_sub(1).map(|k| &v[k].t);
                    if marked(before, x, next) {
                        t.t = T::Id(format!("{x}·"));
                    }
                    out.push(C::Tok(t));
                    i += 1;
                }
                _ => {
                    out.push(C::Tok(tk(&v[i])));
                    i += 1;
                }
            }
        }
        Ok(out)
    }

    // ---- 展開する ----
    fn run(&mut self, v: Vec<Tk>, at: At, deep: usize) -> Res<Vec<Tk>> {
        let mut out: Vec<Tk> = vec![];
        let (mut depth, mut i) = (0, 0);
        while i < v.len() {
            let name = match (&v[i].t, v.get(i + 1).map(|t| &t.t)) {
                (T::P("@"), Some(T::Id(x))) => unmark(x),
                _ => "",
            };
            let open = matches!(v.get(i + 2).map(|t| &t.t), Some(T::P("{" | "(" | "[")));
            let def = self.defs.iter().position(|d| d.name == name && !name.is_empty());
            let Some(d) = def.filter(|_| open) else {
                if def.is_some() || (open && !name.is_empty() && v[i + 2].t == T::P("{") && !BUILTIN.contains(&name)) {
                    let s = self.at(&v[i]).to(self.at(&v[i + 1]));
                    return if def.is_some() { err(s, format!("@{name} {{ .. }} と、中身を付けて書きます")) } else { err(s, format!("comptime fn {name} がありません")) };
                }
                depth += shift(&v[i].t);
                out.push(v[i].clone());
                i += 1;
                continue;
            };
            let Some(z) = close(&v, i + 2, |t| &t.t) else { return err(self.at(&v[i + 2]), "閉じる括弧がありません") };
            let span = self.at(&v[i]).to(self.at(&v[z]));
            if deep >= DEEP {
                return err_help(span, format!("@{name} の展開が終わりません"), "自分を呼び続けていないかを確かめます");
            }
            let call = self.calls.len();
            self.calls.push(span);
            self.defs[d].used = true;
            let mut args = self.run(v[i + 3..z].to_vec(), At::Args, deep)?;
            for (_, o) in args.iter_mut().flat_map(|a| &mut a.parts) {
                if let Org::User(_, c @ None) = o {
                    *c = Some(call);
                }
            }
            let code = self.apply(d, &args, call, span)?;
            self.count += code.len();
            if self.count > MANY {
                return err(span, format!("@{name} を展開すると、大きくなりすぎます"));
            }
            let code = self.run(code, At::Code, deep + 1)?;
            // 文として書いたなら、文の並びとしてそのまま置く。式の中なら、1つの式にまとめる
            let stmt = match out.last().map(|t| &t.t) {
                None => at != At::Args,
                Some(t) => matches!(t, T::P(";" | "{" | "}")) && at != At::Args,
            };
            let mut dp = 0;
            let many = code.iter().any(|t| {
                dp += shift(&t.t);
                dp == 0 && matches!(t.t, T::P(";" | ","))
            });
            let starts = matches!(code.first().map(|t| &t.t), Some(T::Id(x)) if STARTS.contains(&x.as_str())) || matches!(code.first().map(|t| &t.t), Some(T::P("@" | "{")));
            let single = code.len() == 1 || matches!(code.first().map(|t| &t.t), Some(T::P("(" | "{"))) && close(&code, 0, |t| &t.t) == Some(code.len() - 1);
            let wrap = if stmt && (many || starts || (at == At::File && depth == 0)) || single {
                None
            } else if many || starts {
                Some(("{", "}"))
            } else {
                Some(("(", ")"))
            };
            let mark = |s: &'static str| Tk { t: T::P(s), parts: vec![(s.into(), Org::Code(call, Span::default(), true))] };
            out.extend(wrap.map(|w| mark(w.0)));
            out.extend(code);
            out.extend(wrap.map(|w| mark(w.1)));
            i = z + 1;
            // 雛形の終わりと、呼んだ側とで、; が重なったとき
            if out.last().is_some_and(|t| t.t == T::P(";")) && v.get(i).is_some_and(|t| t.t == T::P(";")) {
                i += 1;
            }
        }
        Ok(out)
    }
    /// 人が書いたソースの中の位置
    fn at(&self, t: &Tk) -> Span {
        match t.parts[0].1 {
            Org::User(s, _) => s,
            Org::Code(c, ..) => self.calls[c],
        }
    }
    fn apply(&mut self, d: usize, args: &[Tk], call: usize, span: Span) -> Res<Vec<Tk>> {
        let mut text = String::new();
        let mut los = vec![];
        for t in args {
            los.push(text.len() as u32);
            t.parts.iter().for_each(|p| text += &p.0);
            text.push(' ');
        }
        // 引数の位置を、人が書いた位置に直す
        let fix = |s: Span| {
            let k = |at: u32| los.partition_point(|l| *l <= at).saturating_sub(1);
            if args.is_empty() || s.lo as usize >= text.len() {
                return Span { lo: span.hi - 1, hi: span.hi };
            }
            self.at(&args[k(s.lo)]).to(self.at(&args[k(s.hi.saturating_sub(1).max(s.lo))]))
        };
        let mut far: Option<(usize, String)> = None;
        let mut hit = None;
        for (k, (pat, _)) in self.defs[d].arms.iter().enumerate() {
            let mut m = Match { args, f: Fragments::new(&text)?, far: None };
            match m.go(pat, 0) {
                Ok((i, b)) if i == args.len() => {
                    hit = Some((k, b));
                    break;
                }
                Ok((i, _)) => m.miss(i, "ここで終わるはずです".into()),
                Err(()) => {}
            }
            if let Some((i, e)) = m.far
                && far.as_ref().is_none_or(|f| f.0 < i)
            {
                far = Some((i, e));
            }
        }
        let name = &self.defs[d].name;
        let Some((k, b)) = hit else {
            let (i, m) = far.unwrap();
            let at = if i < args.len() { self.at(&args[i]) } else { fix(Span { lo: u32::MAX, hi: u32::MAX }) };
            return err(at, format!("@{name} の書き方が合いません: {m}"));
        };
        let mut out = vec![];
        self.fill(&self.defs[d].arms[k].1, &b, self.defs[d].std, call, &mut out).map_err(|(m, s)| {
            let mut e = err::<()>(span, m).unwrap_err();
            if !self.defs[d].std {
                e.from.push(("comptime fn の中の、この部分です:".into(), s));
            }
            e
        })?;
        Ok(out)
    }
    fn fill(&self, code: &[C], b: &Binds, std: bool, call: usize, out: &mut Vec<Tk>) -> Result<(), (String, Span)> {
        for c in code {
            match c {
                C::Tok(t) => out.push(stamp(t, call)),
                C::Var(x, s) => match &b[x] {
                    Bind::One(k, v) => {
                        // `$a * 2` の $a に `1 + 2` が入っても、先に計算する
                        let wrap = *k == Kind::Expr && v.len() > 1 && !(matches!(v[0].t, T::P("(" | "[")) && close(v, 0, |t| &t.t) == Some(v.len() - 1));
                        let mark = |s: &'static str| Tk { t: T::P(s), parts: vec![(s.into(), Org::Code(call, Span::default(), true))] };
                        out.extend(wrap.then(|| mark("(")));
                        out.extend(v.iter().cloned());
                        out.extend(wrap.then(|| mark(")")));
                    }
                    Bind::Many(_) => return Err((format!("${x} は何個もあるので、$( .. )* の中で使います"), *s)),
                },
                C::Str(src, s, code) => {
                    let org = Org::Code(call, *s, std);
                    let (mut parts, mut at) = (vec![], s.lo);
                    let raw = |a: u32, z: u32| src[a as usize..z as usize].to_string();
                    for q in code {
                        parts.push((raw(at, q.lo), org));
                        let v = lex_range(src, *q).expect("一度読んでいる");
                        let mut i = 0;
                        while i + 1 < v.len() {
                            match (&v[i].t, &v[i + 1].t) {
                                (T::P("$"), T::Id(x)) => {
                                    let Bind::One(_, a) = &b[x] else { return Err((format!("${x} は何個もあるので、$( .. )* の中で使います"), *s)) };
                                    for (j, a) in a.iter().enumerate() {
                                        if j > 0 {
                                            parts.push((" ".into(), org));
                                        }
                                        parts.extend(a.parts.iter().cloned());
                                    }
                                    i += 1;
                                }
                                (T::Id(x), next) if marked(i.checked_sub(1).map(|k| &v[k].t), x, Some(next)) => parts.push((format!("{x}·{call}"), org)),
                                _ => parts.push((raw(v[i].span.lo, v[i].span.hi), org)),
                            }
                            // 字句の間の空白
                            let hi = v[i].span.hi;
                            i += 1;
                            if i + 1 < v.len() && v[i].span.lo > hi {
                                parts.push((" ".into(), org));
                            }
                        }
                        at = q.hi;
                    }
                    parts.push((raw(at, s.hi), org));
                    out.push(Tk { t: T::Str(vec![]), parts });
                }
                C::Rep(v, sep, s) => {
                    let mut names = vec![];
                    vars(v, &mut names);
                    let n: Vec<(&String, usize)> = names.iter().filter_map(|x| if let Some(Bind::Many(m)) = b.get(x) { Some((x, m.len())) } else { None }).collect();
                    let Some((x, n0)) = n.first() else { return Err(("中に、くり返す名前がありません".into(), *s)) };
                    if let Some((y, m)) = n.iter().find(|y| y.1 != *n0) {
                        return Err((format!("${x} は {n0} 個、${y} は {m} 個で、数が合いません"), *s));
                    }
                    for k in 0..*n0 {
                        if let (Some(t), true) = (sep, k > 0) {
                            out.push(stamp(t, call));
                        }
                        let mut c = b.clone();
                        for x in &names {
                            if let Some(Bind::Many(m)) = b.get(x) {
                                c.insert(x.clone(), m[k].clone());
                            }
                        }
                        self.fill(v, &c, std, call, out)?;
                    }
                }
            }
        }
        Ok(())
    }
}
fn vars(v: &[C], out: &mut Vec<String>) {
    for c in v {
        match c {
            C::Var(x, _) => out.push(x.clone()),
            C::Rep(v, ..) => vars(v, out),
            C::Str(src, _, code) => {
                for q in code.iter().filter_map(|q| lex_range(src, *q).ok()) {
                    out.extend(q.windows(2).filter(|w| w[0].t == T::P("$")).filter_map(|w| if let T::Id(x) = &w[1].t { Some(x.clone()) } else { None }));
                }
            }
            C::Tok(_) => {}
        }
    }
}
/// 何回目の展開かを入れる
fn stamp(t: &Tk, call: usize) -> Tk {
    let mut t = t.clone();
    if let Org::Code(c, ..) = &mut t.parts[0].1 {
        *c = call;
    }
    if let T::Id(x) = &mut t.t
        && x.ends_with('·')
    {
        *x += &call.to_string();
        t.parts[0].0.clone_from(x);
    }
    t
}
/// 言語の印
const BUILTIN: &[&str] = &["sealed", "final", "override", "implicit", "critical", "with", "try", "suppress", "from", "into", "file", "minor"];
/// 変数かもしれない名前だけに印を付ける。型、フィールド、言語の語には付けない
fn marked(before: Option<&T>, x: &str, next: Option<&T>) -> bool {
    const WORDS: &[&str] = &["self", "super", "move", "union", "error", "fail", "fails", "has", "where", "pri", "pkg", "sub", "dyn", "comptime", "code", "_", "suppress"];
    !(is_type_name(x) || KEYWORDS.contains(&x) || WORDS.contains(&x) || crate::parse::is_int_name(x) || ["f64", "bool", "char", "str"].contains(&x))
        && !matches!(before, Some(T::P("." | "::" | "@")))
        && !matches!(before, Some(T::Id(b)) if b == "fn")
        && !matches!(next, Some(T::P("::")))
}
/// 文や宣言の始まりになる語
const STARTS: &[&str] = &["let", "fn", "struct", "enum", "trait", "impl", "const", "union", "error", "pub", "pkg", "sub", "if", "for", "while", "loop", "return", "break", "continue", "fail", "assert"];

struct Match<'a> {
    args: &'a [Tk],
    f: Fragments<'a>,
    /// いちばん先まで進んでから、合わなかった所
    far: Option<(usize, String)>,
}
impl Match<'_> {
    fn miss(&mut self, i: usize, m: String) {
        if self.far.as_ref().is_none_or(|f| f.0 < i) {
            self.far = Some((i, m));
        }
    }
    fn go(&mut self, pat: &[M], mut i: usize) -> Result<(usize, Binds), ()> {
        let mut b = Binds::new();
        for m in pat {
            match m {
                M::Tok(t, s) => {
                    let same = match (self.args.get(i).map(|a| &a.t), t) {
                        (Some(T::Id(x)), T::Id(y)) => unmark(x) == y,
                        (Some(x), y) => x == y,
                        _ => false,
                    };
                    if !same {
                        self.miss(i, format!("{s} が来るはずです"));
                        return Err(());
                    }
                    i += 1;
                }
                M::Var(x, k) => {
                    let end = match self.f.end(i, *k) {
                        Ok(z) if z <= self.args.len() => z,
                        Ok(_) => return Err(()),
                        Err(m) => {
                            let what = KINDS.iter().find(|q| q.1 == *k).unwrap().2;
                            self.miss(i, m.unwrap_or(format!("{what}が来るはずです")));
                            return Err(());
                        }
                    };
                    b.insert(x.clone(), Bind::One(*k, self.args[i..end].to_vec()));
                    i = end;
                }
                M::Rep(inner, sep, op) => {
                    let mut all: Vec<Binds> = vec![];
                    loop {
                        let mut j = i;
                        if let (Some((t, _)), false) = (sep, all.is_empty()) {
                            if self.args.get(i).is_none_or(|a| a.t != *t) {
                                self.miss(i, format!("{} か、終わりが来るはずです", sep.as_ref().unwrap().1));
                                break;
                            }
                            j += 1;
                            // 最後の区切りは、有っても無くてもよい
                            if self.args.get(j).is_none_or(|a| shift(&a.t) < 0) {
                                i = j;
                                break;
                            }
                        }
                        match self.go(inner, j) {
                            Ok((k, x)) if k > i => {
                                all.push(x);
                                i = k;
                            }
                            Err(()) if j > i => return Err(()),
                            _ => break,
                        }
                        if *op == '?' {
                            break;
                        }
                    }
                    if *op == '+' && all.is_empty() {
                        self.miss(i, "1つ以上要ります".into());
                        return Err(());
                    }
                    let mut names = vec![];
                    shape_vars(inner, &mut names);
                    for x in names {
                        b.insert(x.clone(), Bind::Many(all.iter().map(|a| a[x].clone()).collect()));
                    }
                }
            }
        }
        Ok((i, b))
    }
}
fn shape_vars<'a>(v: &'a [M], out: &mut Vec<&'a String>) {
    for m in v {
        match m {
            M::Var(x, _) => out.push(x),
            M::Rep(v, ..) => shape_vars(v, out),
            M::Tok(..) => {}
        }
    }
}

/// 警告を、人が書いたソースのものに直す。雛形の中への警告は、どの展開でも同じことが言えるときだけ、雛形の位置に出す
pub fn warnings(x: &Expanded, v: Vec<crate::lint::Warning>) -> Vec<crate::lint::Warning> {
    let mut out: Vec<crate::lint::Warning> = vec![];
    let mut code: BTreeMap<(Span, &str, String), (usize, crate::lint::Warning)> = BTreeMap::new();
    for mut w in v.into_iter().filter(|w| w.error.span.lo < x.std_at) {
        let (user, (_, def)) = (x.user(w.error.span), x.map(w.error.span));
        w.error = x.fix(w.error);
        match def {
            Some(d) => {
                w.error.span = d;
                w.error.from.clear();
                code.entry((d, w.name, w.error.msg.clone())).or_insert((0, w)).0 += 1;
            }
            // 同じ引数を2回置いたもの
            // `n` を後ろの型で使っていれば、使っている
            None if w.name == "unused" && x.also(w.error.span) => {}
            None if user && out.iter().all(|o| (o.error.span, o.name, &o.error.msg) != (w.error.span, w.name, &w.error.msg)) => out.push(w),
            None => {}
        }
    }
    out.extend(code.into_iter().filter(|(k, v)| v.0 >= x.times(k.0)).map(|(_, v)| v.1));
    for (n, s) in &x.idle {
        let error = Error { span: *s, msg: format!("{n} は使われていません"), help: Some("わざとなら、名前を _ で始めます".into()), via: vec![], why: None, from: vec![] };
        out.push(crate::lint::Warning { name: "unused", weak: false, error });
    }
    out.sort_by_key(|w| (w.error.span.lo, w.error.span.hi, w.name));
    out
}
