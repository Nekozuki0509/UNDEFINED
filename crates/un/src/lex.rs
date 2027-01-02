//! 字句解析。文字の並びを、名前・数・記号などに分ける。

use crate::diag::{Res, Span, err, err_help};

#[derive(Clone, Debug, PartialEq)]
pub enum T {
    Id(String),
    Int(i128, Option<String>),
    Float(f64),
    Char(char),
    /// 文字列。`{式}` は、ソースの中の範囲で持つ
    Str(Vec<Piece>),
    /// 記号
    P(&'static str),
    Eof,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Piece {
    Lit(String),
    Code(Span),
}

#[derive(Clone, Debug)]
pub struct Tok {
    pub t: T,
    pub span: Span,
}

/// 長いものから順に調べる。
const PUNCT: &[&str] = &[
    "<<=", ">>=", "..=", "...", "+|=", "-|=", "*|=", "+%=", "-%=", "*%=", "++=", "++", "+|", "-|", "*|", "+%", "-%", "*%", "..", "->", "=>", "==", "!=", "<=", ">=",
    "&&", "||", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "::", "<<", ">>", "(", ")", "{", "}", "[", "]", "<", ">", "+", "-",
    "*", "/", "%", "=", "!", "|", "&", "^", ",", ";", ":", ".", "@", "?", "$",
];

pub fn lex(src: &str) -> Res<Vec<Tok>> {
    lex_range(src, Span { lo: 0, hi: src.len() as u32 })
}

/// `src` の一部だけを読む。位置は `src` 全体の中のまま。
pub fn lex_range(src: &str, range: Span) -> Res<Vec<Tok>> {
    let mut l = Lexer { src, i: range.lo as usize, end: range.hi as usize };
    let mut out = vec![];
    while let Some(t) = l.next()? {
        out.push(t);
    }
    out.push(Tok { t: T::Eof, span: Span { lo: range.hi, hi: range.hi } });
    Ok(out)
}

struct Lexer<'a> {
    src: &'a str,
    i: usize,
    end: usize,
}

impl Lexer<'_> {
    fn rest(&self) -> &str {
        &self.src[self.i..self.end]
    }
    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }
    fn span(&self, lo: usize) -> Span {
        Span { lo: lo as u32, hi: self.i as u32 }
    }
    fn take_while(&mut self, f: impl Fn(char) -> bool) -> &str {
        let lo = self.i;
        while let Some(c) = self.peek().filter(|c| f(*c)) {
            self.i += c.len_utf8();
        }
        &self.src[lo..self.i]
    }

    fn next(&mut self) -> Res<Option<Tok>> {
        loop {
            self.take_while(char::is_whitespace);
            if self.rest().starts_with("/*") {
                self.comment()?;
                continue;
            }
            // 1行目の `#!/usr/bin/env un`
            if !self.rest().starts_with("//") && !(self.i == 0 && self.rest().starts_with("#!")) {
                break;
            }
            self.take_while(|c| c != '\n');
        }
        let lo = self.i;
        let Some(c) = self.peek() else { return Ok(None) };
        let t = if c.is_ascii_digit() {
            self.number()?
        } else if self.rest().starts_with("r\"") {
            self.i += 2;
            self.raw(lo)?
        } else if c.is_alphabetic() || c == '_' {
            // `start·3` は、展開の中の名前
            T::Id(self.take_while(|c| c.is_alphanumeric() || c == '_' || c == '·').to_string())
        } else if self.rest().starts_with("\"\"\"") {
            self.i += 3;
            self.string(lo, "\"\"\"")?
        } else if c == '"' {
            self.i += 1;
            self.string(lo, "\"")?
        } else if c == '\'' {
            self.i += 1;
            let c = self.char(lo)?;
            if self.peek() != Some('\'') {
                return err(self.span(lo), "文字は ' で閉じます");
            }
            self.i += 1;
            T::Char(c)
        } else if let Some(p) = PUNCT.iter().find(|p| self.rest().starts_with(**p)) {
            self.i += p.len();
            T::P(p)
        } else {
            self.i += c.len_utf8();
            return err(self.span(lo), format!("使えない文字です: {c}"));
        };
        Ok(Some(Tok { t, span: self.span(lo) }))
    }

    /// `/* .. */`。入れ子にもできる
    fn comment(&mut self) -> Res<()> {
        let (lo, mut depth) = (self.i, 0);
        loop {
            if self.rest().starts_with("/*") {
                depth += 1;
                self.i += 2;
            } else if self.rest().starts_with("*/") {
                depth -= 1;
                self.i += 2;
                if depth == 0 {
                    return Ok(());
                }
            } else {
                let Some(c) = self.peek() else { return err(Span { lo: lo as u32, hi: lo as u32 + 2 }, "/* が閉じていません") };
                self.i += c.len_utf8();
            }
        }
    }
    fn number(&mut self) -> Res<T> {
        let lo = self.i;
        let radix = match self.rest().get(..2) {
            Some("0x") => 16,
            Some("0b") => 2,
            Some("0o") => 8,
            _ => 10,
        };
        if radix != 10 {
            self.i += 2;
            // `0b0001u4` の `u4` は桁ではなく型
            let digits = self.take_while(|c| c == '_' || c.is_digit(radix)).replace('_', "");
            let suffix = self.take_while(|c| c.is_alphanumeric()).to_string();
            return match i128::from_str_radix(&digits, radix) {
                Ok(n) => Ok(T::Int(n, (!suffix.is_empty()).then_some(suffix))),
                Err(_) => err(self.span(lo), "整数として読めません"),
            };
        }
        let mut digits = self.take_while(|c| c == '_' || c.is_ascii_digit()).replace('_', "");
        // `1..n` や `t.0.1` と区別するため、`.` の次が数字のときだけ小数
        let mut it = self.rest().chars();
        let after_dot = self.i > 0 && self.src[..lo].ends_with('.') && !self.src[..lo].ends_with("..");
        if it.next() == Some('.') && it.next().is_some_and(|c| c.is_ascii_digit()) && !after_dot {
            self.i += 1;
            digits = format!("{digits}.{}", self.take_while(|c| c == '_' || c.is_ascii_digit()).replace('_', ""));
            digits += &self.exponent();
            self.rest().starts_with("f64").then(|| self.i += 3);
            return Ok(T::Float(digits.parse().unwrap()));
        }
        let exp = if after_dot { String::new() } else { self.exponent() };
        if !exp.is_empty() {
            return Ok(T::Float((digits + &exp).parse().unwrap()));
        }
        let suffix = self.take_while(|c| c.is_alphanumeric()).to_string();
        if suffix == "f64" {
            return Ok(T::Float(digits.parse().unwrap()));
        }
        match digits.parse() {
            Ok(n) => Ok(T::Int(n, (!suffix.is_empty()).then_some(suffix))),
            Err(_) => err(self.span(lo), "整数が大きすぎます"),
        }
    }

    /// `1e-3` の `e-3`。無ければ空
    fn exponent(&mut self) -> String {
        let r = self.rest();
        let Some(s) = r.strip_prefix(['e', 'E']) else { return String::new() };
        let sign = s.starts_with(['+', '-']) as usize;
        let n = s[sign..].chars().take_while(char::is_ascii_digit).count();
        if n == 0 {
            return String::new();
        }
        let out = r[..1 + sign + n].to_string();
        self.i += out.len();
        out
    }
    fn char(&mut self, lo: usize) -> Res<char> {
        let Some(c) = self.peek() else { return err(self.span(lo), "閉じていません") };
        self.i += c.len_utf8();
        if c != '\\' {
            return Ok(c);
        }
        let Some(c) = self.peek() else { return err(self.span(lo), "閉じていません") };
        self.i += c.len_utf8();
        Ok(match c {
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            '0' => '\0',
            '\\' | '"' | '\'' => c,
            'u' if self.peek() == Some('{') => {
                let at = self.i - 2;
                self.i += 1;
                let n = self.take_while(|c| c.is_ascii_hexdigit()).to_string();
                let close = self.peek() == Some('}');
                self.i += close as usize;
                let Some(c) = u32::from_str_radix(&n, 16).ok().and_then(char::from_u32).filter(|_| close) else {
                    return err_help(self.span(at), "この番号の文字はありません", "\\u{3042} のように、16進で書きます");
                };
                c
            }
            _ => return err(self.span(self.i - c.len_utf8() - 1), format!("\\{c} という書き方はありません")),
        })
    }

    fn raw(&mut self, lo: usize) -> Res<T> {
        let s = self.take_while(|c| c != '"').to_string();
        if self.peek().is_none() {
            return err(self.span(lo), "文字列が閉じていません");
        }
        self.i += 1;
        Ok(T::Str(vec![Piece::Lit(s)]))
    }

    fn string(&mut self, lo: usize, close: &str) -> Res<T> {
        let multi = close.len() == 3;
        let (mut out, mut lit) = (vec![], String::new());
        loop {
            if self.rest().starts_with(close) {
                self.i += close.len();
                break;
            }
            let Some(c) = self.peek() else {
                return err(Span { lo: lo as u32, hi: lo as u32 + 1 }, "文字列が閉じていません");
            };
            if c == '\n' && !multi {
                return err_help(self.span(lo), "文字列が閉じていません", "複数行にするときは \"\"\" で囲みます");
            }
            if self.rest().starts_with("{{") || self.rest().starts_with("}}") {
                lit.push(c);
                self.i += 2;
            } else if c == '{' {
                let open = self.i;
                self.i += 1;
                let code = self.code(open)?;
                if !lit.is_empty() {
                    out.push(Piece::Lit(std::mem::take(&mut lit)));
                }
                out.push(Piece::Code(code));
            } else if c == '}' {
                self.i += 1;
                return err_help(self.span(self.i - 1), "対応する { がありません", "文字の } を書くときは }} とします");
            } else {
                lit.push(self.char(lo)?);
            }
        }
        out.push(Piece::Lit(lit));
        if multi {
            dedent(&mut out);
        }
        Ok(T::Str(out))
    }

    /// `{` の次から、対応する `}` までの範囲。中の文字列や括弧は読み飛ばす。
    fn code(&mut self, open: usize) -> Res<Span> {
        let lo = self.i;
        let mut depth = 0;
        loop {
            let at = self.i;
            match self.next()? {
                None => return err(Span { lo: open as u32, hi: open as u32 + 1 }, "{ が閉じていません"),
                Some(Tok { t: T::P("{"), .. }) => depth += 1,
                Some(Tok { t: T::P("}"), .. }) if depth == 0 => {
                    let hi = self.src[at..self.i].rfind('}').unwrap() + at;
                    return Ok(Span { lo: lo as u32, hi: hi as u32 });
                }
                Some(Tok { t: T::P("}"), .. }) => depth -= 1,
                Some(_) => {}
            }
        }
    }
}

/// `"""` の文字列から、最初の改行と、閉じる側に揃えた字下げを取り除く。
fn dedent(p: &mut [Piece]) {
    let indent = match p.last() {
        Some(Piece::Lit(s)) => s.rsplit_once('\n').map(|x| x.1.to_string()).filter(|s| s.trim().is_empty()),
        _ => None,
    };
    if let Some(ind) = &indent {
        for x in p.iter_mut() {
            if let Piece::Lit(s) = x {
                *s = s.replace(&format!("\n{ind}"), "\n");
            }
        }
        if let Some(Piece::Lit(s)) = p.last_mut() {
            s.pop();
        }
    }
    if let Some(Piece::Lit(s)) = p.first_mut()
        && let Some(r) = s.strip_prefix('\n') {
            *s = r.to_string();
        }
}
