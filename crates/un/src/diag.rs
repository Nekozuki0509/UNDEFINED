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
}

pub type Res<T> = Result<T, Box<Error>>;

pub fn err<T>(span: Span, msg: impl Into<String>) -> Res<T> {
    Err(Box::new(Error { span, msg: msg.into(), help: None }))
}

pub fn err_help<T>(span: Span, msg: impl Into<String>, help: impl Into<String>) -> Res<T> {
    Err(Box::new(Error { span, msg: msg.into(), help: Some(help.into()) }))
}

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
        out
    }
}

/// 端末での幅。日本語などは2桁ぶん。
fn width(s: &str) -> usize {
    s.chars().map(|c| if (c as u32) >= 0x1100 { 2 } else { 1 }).sum()
}
