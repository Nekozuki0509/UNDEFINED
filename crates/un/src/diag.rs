//! エラーの持ち方と表示。

use crate::ast::{File, Func};

/// ソースの中の位置(バイト)。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Span {
    pub lo: u32,
    pub hi: u32,
}

impl Span {
    pub fn to(self, end: Span) -> Span {
        Span { lo: self.lo, hi: end.hi.max(self.hi) }
    }
}

#[derive(Clone, Debug)]
pub struct Error {
    pub span: Span,
    pub msg: String,
    pub help: Option<String>,
    /// 通ってきた呼び出しの位置。起きた所に近いものが先
    pub via: Vec<(Span, String)>,
    /// 失敗の元になった所と、その前に付ける説明
    pub why: Option<(String, Span)>,
    /// 後ろに並べる所と、その前に書く文。別のエラーに変わる前のエラーや、証明に要る条件を使う所
    pub from: Vec<(String, Span)>,
}

pub type Res<T> = Result<T, Box<Error>>;

pub fn err<T>(span: Span, msg: impl Into<String>) -> Res<T> {
    Err(Box::new(Error { span, msg: msg.into(), help: None, via: vec![], why: None, from: vec![] }))
}

pub fn err_help<T>(span: Span, msg: impl Into<String>, help: impl Into<String>) -> Res<T> {
    Err(Box::new(Error { span, msg: msg.into(), help: Some(help.into()), via: vec![], why: None, from: vec![] }))
}

/// 通ってきた所を並べる数の上限
const VIA: usize = 20;

impl Error {
    /// `main.un:3:5` と、該当の行に印を付けたものを返す。
    pub fn render(&self, file: &str, src: &str) -> String {
        // `Row.save (main.un:3:5)` のように、どの関数の中かも見せる。構文エラーのときはわからない
        let funcs = crate::expand::expand(src).ok().and_then(|x| {
            let v = funcs(&crate::parse::parse(&x.text).ok()?);
            Some(v.into_iter().filter(|f| x.user(f.0)).map(|(s, n)| (x.map(s).0, n)).collect::<Vec<_>>())
        });
        let funcs = funcs.unwrap_or_default();
        let quote = |s: Span, mark: char, note: &str| {
            let inside = funcs.iter().filter(|f| f.0.lo <= s.lo && s.hi <= f.0.hi);
            let name = inside.max_by_key(|f| f.0.lo).map_or("", |f| &f.1);
            quote(file, src, s, mark, name, note)
        };
        let mut out = format!("エラー: {}{}", self.msg, quote(self.span, '^', ""));
        let pad = " ".repeat(line_no(src, self.span).to_string().len());
        if let Some(h) = &self.help {
            out += &format!("\n{pad} = {h}");
        }
        if let Some((text, s)) = &self.why {
            let at = src.floor_char_boundary(s.lo as usize);
            let to = src.floor_char_boundary((s.hi as usize).max(at));
            let short: String = src[at..to].lines().next().unwrap_or("").chars().take(40).collect();
            let more = if short.len() < to - at { " .." } else { "" };
            out += &format!("\n{pad} = 失敗の元は、{}行目の {text}{short}{more} です{}", line_no(src, *s), quote(*s, '~', ""));
        }
        // 再帰などで同じ所を続けて通ったら、1つにまとめる
        let mut groups: Vec<(&(Span, String), usize)> = vec![];
        for s in &self.via {
            match groups.last_mut() {
                Some(g) if g.0 == s => g.1 += 1,
                _ => groups.push((s, 1)),
            }
        }
        for ((s, note), n) in groups.iter().take(VIA) {
            out += &quote(*s, '~', &if *n > 1 { format!(" ({n}回)") } else { String::new() });
            if !note.is_empty() {
                out += &format!("\n{} = {note}", " ".repeat(line_no(src, *s).to_string().len()));
            }
        }
        if groups.len() > VIA {
            out += &format!("\nほかに {} か所", groups.len() - VIA);
        }
        for (text, s) in &self.from {
            if !text.is_empty() {
                out += &format!("\n{text}");
            }
            out += &quote(*s, '~', "");
        }
        out
    }
}

/// 人が書いた関数の範囲と名前
fn funcs(f: &File) -> Vec<(Span, String)> {
    let mut out = vec![];
    let mut add = |of: &str, v: &[Func]| {
        for g in v {
            let name = if of.is_empty() { g.name.clone() } else { format!("{of}.{}", g.name) };
            if let Some(h) = &g.attrs.hook {
                out.extend(h.arms.iter().map(|a| (a.span.to(a.body.span), format!("{name} の @try"))));
            }
            out.extend(g.body.as_ref().map(|b| (g.span.to(b.span), name)));
        }
    };
    add("", &f.funcs);
    f.types.iter().for_each(|t| add(&t.name, &t.funcs));
    f.traits.iter().for_each(|t| add(&t.name, &t.funcs));
    f.impls.iter().for_each(|t| add(&t.target.0, &t.funcs));
    out.extend(f.hook.iter().flat_map(|h| &h.arms).map(|a| (a.span.to(a.body.span), "@file try".into())));
    out
}
fn line_no(src: &str, s: Span) -> usize {
    src[..src.floor_char_boundary(s.lo as usize)].matches('\n').count() + 1
}
/// 位置と、その行と、該当する部分の下に引いた線。`note` は位置の後ろに付ける
fn quote(file: &str, src: &str, s: Span, mark: char, name: &str, note: &str) -> String {
    let lo = src.floor_char_boundary(s.lo as usize);
    // 改行してから `.save()?` と続けたものは、その行を見せる
    let hi = src.floor_char_boundary((s.hi as usize).max(lo));
    let skip = src[lo..hi].len() - src[lo..hi].trim_start_matches(|c: char| c == '.' || c.is_whitespace()).len();
    let lo = if lo + skip < hi { lo + skip } else { lo };
    let start = src[..lo].rfind('\n').map_or(0, |i| i + 1);
    let line = src[start..].lines().next().unwrap_or("");
    let no = src[..start].matches('\n').count() + 1;
    let col = src[start..lo].chars().count() + 1;
    // ファイルの終わりなどを指すときも、文字の途中で切らない
    let hi = src.floor_char_boundary((s.hi as usize).clamp(lo, start + line.len().max(lo - start)));
    let pad = " ".repeat(no.to_string().len());
    let under = mark.to_string().repeat(width(&src[lo..hi]).max(1));
    let at = if name.is_empty() { format!("{file}:{no}:{col}") } else { format!("{name} ({file}:{no}:{col})") };
    format!("\n{pad}--> {at}{note}\n{pad} |\n{no} | {line}\n{pad} | {}{under}", " ".repeat(width(&src[start..lo])))
}

/// 端末での幅。日本語などは2桁ぶん。
fn width(s: &str) -> usize {
    s.chars().map(|c| if (c as u32) >= 0x1100 { 2 } else { 1 }).sum()
}
