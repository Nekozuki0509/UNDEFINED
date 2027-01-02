//! エラーの持ち方と表示。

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
    /// エラーが通ってきた `?` の位置。起きた所に近いものが先
    pub via: Vec<(Span, String)>,
    /// 失敗の元になった所と、その前に付ける説明
    pub why: Option<(String, Span)>,
    /// 別のエラーに変わる前のエラー。新しいものが先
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
        let lo = src.floor_char_boundary(self.span.lo as usize);
        let start = src[..lo].rfind('\n').map_or(0, |i| i + 1);
        let line = src[start..].lines().next().unwrap_or("");
        let no = src[..start].matches('\n').count() + 1;
        let col = src[start..lo].chars().count() + 1;
        // ファイルの終わりなどを指すときも、文字の途中で切らない
        let hi = src.floor_char_boundary((self.span.hi as usize).clamp(lo, start + line.len().max(lo - start)));
        let pad = " ".repeat(no.to_string().len());
        let mark = "^".repeat(width(&src[lo..hi]).max(1));
        let mut out = format!(
            "エラー: {}\n{pad}--> {file}:{no}:{col}\n{pad} |\n{no} | {line}\n{pad} | {}{mark}",
            self.msg,
            " ".repeat(width(&src[start..lo]))
        );
        if let Some(h) = &self.help {
            out += &format!("\n{pad} = {h}");
        }
        if let Some((text, s)) = &self.why {
            let at = src.floor_char_boundary(s.lo as usize);
            let to = src.floor_char_boundary((s.hi as usize).max(at));
            let code = src[at..to].lines().next().unwrap_or("");
            let short: String = code.chars().take(40).collect();
            let more = if short.len() < to - at { " .." } else { "" };
            out += &format!("\n{pad} = 失敗の元は、{}行目の {text}{short}{more} です", src[..at].matches('\n').count() + 1);
        }
        // 位置と、その行
        let place = |s: Span| {
            let lo = src.floor_char_boundary(s.lo as usize);
            let start = src[..lo].rfind('\n').map_or(0, |i| i + 1);
            let (no, line) = (src[..start].matches('\n').count() + 1, src[start..].lines().next().unwrap_or("").trim());
            format!("\n  {file}:{no}:{}  {line}", src[start..lo].chars().count() + 1)
        };
        if !self.via.is_empty() {
            out += "\n通ってきた所:";
        }
        // 再帰などで同じ所を続けて通ったら、1行にまとめる
        let mut groups: Vec<(&(Span, String), usize)> = vec![];
        for s in &self.via {
            match groups.last_mut() {
                Some(g) if g.0 == s => g.1 += 1,
                _ => groups.push((s, 1)),
            }
        }
        for ((s, note), n) in groups.iter().take(VIA) {
            out += &place(*s);
            if *n > 1 {
                out += &format!(" ({n}回)");
            }
            if !note.is_empty() {
                out += &format!("\n    {note}");
            }
        }
        if groups.len() > VIA {
            out += &format!("\n  ほかに {} か所", groups.len() - VIA);
        }
        for (text, s) in &self.from {
            out += &format!("\n元のエラー: {text}{}", place(*s));
        }
        out
    }
}

/// 端末での幅。日本語などは2桁ぶん。
fn width(s: &str) -> usize {
    s.chars().map(|c| if (c as u32) >= 0x1100 { 2 } else { 1 }).sum()
}
