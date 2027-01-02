//! 文字列・文字・小数・整数の、最初からあるメソッドの表。動かし方もここに書く。
//!
//! 配列や `Option` のように、中身の型を選ばないものは `std.un` に、この言語で書いてある。

use crate::run::Value;
use crate::types::{IntTy, Ty, USIZE, rc};
use std::rc::Rc;

macro_rules! table {
    ($($of:ident { $($name:literal $x:ident ($($a:ident),*) -> $r:expr;)* })*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum X { $($($x,)*)* FromU32, ToChar, Args }
        /// 戻り値の型
        pub fn ret(x: X) -> Ty {
            match x {
                $($(X::$x => $r,)*)*
                X::FromU32 => opt(Ty::Char),
                X::ToChar => Ty::Char,
                X::Args => list(Ty::String),
            }
        }
        /// `t` のメソッド `m` の、引数と戻り値の型
        pub fn find(t: &Ty, m: &str) -> Option<(X, Vec<Ty>, Ty)> {
            Some(match (kind(t)?, m) {
                $($((stringify!($of), $name) => (X::$x, vec![$($a()),*], $r),)*)*
                _ => return None,
            })
        }
    };
}
fn s() -> Ty {
    Ty::Ref(rc(Ty::Str))
}
fn n() -> Ty {
    USIZE
}
fn f() -> Ty {
    Ty::F64
}
fn u32_() -> Ty {
    Ty::Int(IntTy { signed: false, bits: 32, size: false })
}
fn opt(t: Ty) -> Ty {
    Ty::Opt(rc(t))
}
fn list(t: Ty) -> Ty {
    Ty::Vec(rc(t))
}
fn kind(t: &Ty) -> Option<&'static str> {
    Some(match t {
        Ty::String | Ty::Str => "Str",
        Ty::Char => "Char",
        Ty::F64 => "F64",
        Ty::Int(_) | Ty::IVar(_) => "Int",
        _ => return None,
    })
}

table! {
    Str {
        "is_empty" IsEmpty() -> Ty::Bool;
        "ends_with" EndsWith(s) -> Ty::Bool;
        "lines" Lines() -> list(s());
        "split_whitespace" Words() -> list(s());
        "replace" Replace(s, s) -> Ty::String;
        "find" FindStr(s) -> opt(USIZE);
        "repeat" Repeat(n) -> Ty::String;
        "to_uppercase" Upper() -> Ty::String;
        "to_lowercase" Lower() -> Ty::String;
        "trim_start" TrimStart() -> s();
        "trim_end" TrimEnd() -> s();
        "strip_prefix" StripPrefix(s) -> opt(s());
        "strip_suffix" StripSuffix(s) -> opt(s());
        "split_once" SplitOnce(s) -> opt(Ty::Tup(vec![s(), s()]));
    }
    Char {
        "is_alphabetic" IsAlpha() -> Ty::Bool;
        "is_numeric" IsNumeric() -> Ty::Bool;
        "is_ascii_digit" IsDigit() -> Ty::Bool;
        "is_alphanumeric" IsAlnum() -> Ty::Bool;
        "is_whitespace" IsSpace() -> Ty::Bool;
        "is_uppercase" IsUpper() -> Ty::Bool;
        "is_lowercase" IsLower() -> Ty::Bool;
        "is_ascii_punctuation" IsPunct() -> Ty::Bool;
        "to_uppercase" CharUpper() -> Ty::Char;
        "to_lowercase" CharLower() -> Ty::Char;
    }
    F64 {
        "pow" PowF(f) -> Ty::F64;
        "sin" Sin() -> Ty::F64;
        "cos" Cos() -> Ty::F64;
        "tan" Tan() -> Ty::F64;
        "asin" Asin() -> Ty::F64;
        "acos" Acos() -> Ty::F64;
        "atan" Atan() -> Ty::F64;
        "atan2" Atan2(f) -> Ty::F64;
        "exp" Exp() -> Ty::F64;
        "ln" Ln() -> Ty::F64;
        "log2" Log2() -> Ty::F64;
        "log10" Log10() -> Ty::F64;
        "trunc" Trunc() -> Ty::F64;
        "is_nan" IsNan() -> Ty::Bool;
    }
    Int {
        "count_ones" CountOnes() -> u32_();
        "leading_zeros" LeadingZeros() -> u32_();
        "trailing_zeros" TrailingZeros() -> u32_();
    }
}

/// `f64::PI` などの値
pub fn float(n: &str) -> Option<f64> {
    use std::f64::consts as c;
    Some(match n {
        "PI" => c::PI,
        "E" => c::E,
        "MAX" => f64::MAX,
        "MIN" => f64::MIN,
        "EPSILON" => f64::EPSILON,
        "INFINITY" => f64::INFINITY,
        "NAN" => f64::NAN,
        _ => return None,
    })
}

/// 1文字のまま変えられないもの (`ß` を大文字にすると `SS`) は、そのまま返す
fn one(mut it: impl Iterator<Item = char>, c: char) -> Value {
    let x = it.next();
    Value::Char(if it.next().is_some() { c } else { x.unwrap_or(c) })
}

/// コマンドの、ファイル名より後ろの引数
pub static ARGS: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();

/// 動かす。失敗するのは、結果がメモリに入らないときだけ
pub fn eval(x: X, v: &Value, a: &[Value]) -> Result<Value, String> {
    let str_ = |s: &str| Value::str(s);
    let bool_ = |b: bool| Ok(Value::Bool(b));
    let some = |v: Option<Value>| v.map_or(Value::None, |v| Value::Some(Rc::new(v)));
    if let X::Args = x {
        return Ok(Value::arr(ARGS.get().into_iter().flatten().map(|s| str_(s))));
    }
    Ok(match v {
        Value::Str(s) => {
            let arg = |i: usize| a[i].s();
            match x {
                X::IsEmpty => return bool_(s.is_empty()),
                X::EndsWith => return bool_(s.ends_with(arg(0))),
                X::Lines => Value::arr(s.lines().map(str_)),
                X::Words => Value::arr(s.split_whitespace().map(str_)),
                X::Replace => str_(&s.replace(arg(0), arg(1))),
                X::FindStr => some(s.find(arg(0)).map(|i| Value::Int(i as i128))),
                X::Repeat => {
                    let n = a[0].int();
                    if (s.len() as i128).saturating_mul(n) > 1 << 36 {
                        return Err("文字列が大きすぎて、メモリに入りません".into());
                    }
                    if s.is_empty() { str_("") } else { str_(&s.repeat(n as usize)) }
                }
                X::Upper => str_(&s.to_uppercase()),
                X::Lower => str_(&s.to_lowercase()),
                X::TrimStart => str_(s.trim_start()),
                X::TrimEnd => str_(s.trim_end()),
                X::StripPrefix => some(s.strip_prefix(arg(0)).map(str_)),
                X::StripSuffix => some(s.strip_suffix(arg(0)).map(str_)),
                X::SplitOnce => some(s.split_once(arg(0)).map(|(a, b)| Value::Tup(Rc::new(vec![str_(a), str_(b)])))),
                _ => unreachable!("{x:?}"),
            }
        }
        Value::Char(c) => {
            return bool_(match x {
                X::IsAlpha => c.is_alphabetic(),
                X::IsNumeric => c.is_numeric(),
                X::IsDigit => c.is_ascii_digit(),
                X::IsAlnum => c.is_alphanumeric(),
                X::IsSpace => c.is_whitespace(),
                X::IsUpper => c.is_uppercase(),
                X::IsLower => c.is_lowercase(),
                X::IsPunct => c.is_ascii_punctuation(),
                X::CharUpper => return Ok(one(c.to_uppercase(), *c)),
                X::CharLower => return Ok(one(c.to_lowercase(), *c)),
                _ => unreachable!("{x:?}"),
            });
        }
        Value::F64(n) => {
            let b = || a[0].f64();
            Value::F64(match x {
                X::IsNan => return bool_(n.is_nan()),
                X::PowF => n.powf(b()),
                X::Atan2 => n.atan2(b()),
                X::Sin => n.sin(),
                X::Cos => n.cos(),
                X::Tan => n.tan(),
                X::Asin => n.asin(),
                X::Acos => n.acos(),
                X::Atan => n.atan(),
                X::Exp => n.exp(),
                X::Ln => n.ln(),
                X::Log2 => n.log2(),
                X::Log10 => n.log10(),
                X::Trunc => n.trunc(),
                _ => unreachable!("{x:?}"),
            })
        }
        Value::Int(n) => {
            // 後ろの引数は、型の幅
            let bits = || a[0].int() as u32;
            let low = || *n as u128 & (u128::MAX >> (128 - bits()));
            Value::Int(match x {
                X::CountOnes => low().count_ones() as i128,
                X::LeadingZeros => (low().leading_zeros() - (128 - bits())) as i128,
                X::TrailingZeros => low().trailing_zeros().min(bits()) as i128,
                X::ToChar => return Ok(Value::Char(*n as u8 as char)),
                X::FromU32 => return Ok(some(u32::try_from(*n).ok().and_then(char::from_u32).map(Value::Char))),
                _ => unreachable!("{x:?}"),
            })
        }
        v => unreachable!("{x:?} {v:?}"),
    })
}

/// `{x:>8.2}` の `>8.2`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Spec {
    fill: Option<char>,
    align: Option<char>,
    pub zero: bool,
    width: usize,
    pub digits: Option<usize>,
    pub radix: Option<char>,
}
impl Spec {
    /// 読めなければ `None`
    pub fn parse(s: &str) -> Option<Spec> {
        let mut c: std::collections::VecDeque<char> = s.trim().chars().collect();
        let mut p = Spec::default();
        let is = |c: Option<&char>| matches!(c, Some('<' | '>' | '^'));
        if is(c.get(1)) {
            p.fill = c.pop_front();
        }
        if is(c.front()) {
            p.align = c.pop_front();
        }
        if c.front() == Some(&'0') {
            p.zero = true;
            c.pop_front();
        }
        let num = |c: &mut std::collections::VecDeque<char>| {
            let mut s = String::new();
            while c.front().is_some_and(char::is_ascii_digit) {
                s.push(c.pop_front().unwrap());
            }
            if s.is_empty() { Some(None) } else { s.parse::<usize>().ok().filter(|n| *n <= 1000).map(Some) }
        };
        p.width = num(&mut c)?.unwrap_or(0);
        if c.front() == Some(&'.') {
            c.pop_front();
            p.digits = Some(num(&mut c)??);
        }
        if let Some('x' | 'X' | 'b' | 'o') = c.front() {
            p.radix = c.pop_front();
        }
        (c.is_empty() && !(s.trim().is_empty()) && !(p.zero && p.align.is_some())).then_some(p)
    }
    pub fn show(&self, v: &Value, text: String) -> String {
        let body = match (v, self.digits, self.radix) {
            (Value::F64(n), Some(d), _) => format!("{n:.d$}"),
            (Value::Int(n), _, Some(r)) => {
                let (sign, n) = (if *n < 0 { "-" } else { "" }, n.unsigned_abs());
                sign.to_string() + &match r {
                    'x' => format!("{n:x}"),
                    'X' => format!("{n:X}"),
                    'b' => format!("{n:b}"),
                    _ => format!("{n:o}"),
                }
            }
            _ => text,
        };
        let pad = self.width.saturating_sub(body.chars().count());
        if self.zero {
            let (sign, rest) = body.strip_prefix('-').map_or(("", &body[..]), |r| ("-", r));
            return format!("{sign}{}{rest}", "0".repeat(pad));
        }
        // 数は右、ほかは左に寄せる
        let num = matches!(v, Value::Int(_) | Value::F64(_));
        let left = match self.align.unwrap_or(if num { '>' } else { '<' }) {
            '<' => 0,
            '>' => pad,
            _ => pad / 2,
        };
        let fill = |n: usize| self.fill.unwrap_or(' ').to_string().repeat(n);
        format!("{}{body}{}", fill(left), fill(pad - left))
    }
}
