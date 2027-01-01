//! 型と、型の推論(単一化)。

use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntTy {
    pub signed: bool,
    pub bits: u16,
    /// `usize` / `isize`
    pub size: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Int(IntTy),
    /// 型の違う整数どうしの計算の途中。入れる先の型が要る
    Math,
    F64,
    Bool,
    Char,
    /// 所有する文字列
    String,
    /// `&str` の中身
    Str,
    Tup(Vec<Ty>),
    /// 固定長の配列
    Arr(Rc<Ty>),
    Vec(Rc<Ty>),
    Deque(Rc<Ty>),
    /// `&[T]` の中身
    Slice(Rc<Ty>),
    Opt(Rc<Ty>),
    Ref(Rc<Ty>),
    Mut(Rc<Ty>),
    Range(Rc<Ty>),
    /// `xs.pad(0)`。`for` で回すだけの並び
    Pad(Rc<Ty>),
    /// struct と enum。番号は宣言の順
    Adt(usize),
    /// `dyn Animal`。子ならどれでも入る
    Dyn(usize),
    /// `dyn Show`。trait を持つ型ならどれでも入る
    DynT(usize),
    /// 名前の順に並べてあるので、`A | B` と `B | A` は等しい
    Union(Rc<Vec<Ty>>),
    /// `return` などの、値が来ないもの
    Never,
    /// まだ決まっていない型
    Var(usize),
    /// まだ決まっていない整数の型。決まらなければ `i64`
    IVar(usize),
}

impl IntTy {
    pub fn parse(s: &str) -> Option<IntTy> {
        if !crate::parse::is_int_name(s) {
            return None;
        }
        Some(match s {
            "usize" => IntTy { signed: false, bits: 64, size: true },
            "isize" => IntTy { signed: true, bits: 64, size: true },
            _ => IntTy { signed: s.starts_with('i'), bits: s[1..].parse().ok()?, size: false },
        })
    }
    /// 計算は `i128` で行うので、`u128` の上半分はまだ扱えない
    pub fn range(self) -> (i128, i128) {
        let b = self.bits as u32;
        match (self.signed, b) {
            (true, 128) => (i128::MIN, i128::MAX),
            (false, 127..) => (0, i128::MAX),
            (true, _) => (-(1 << (b - 1)), (1 << (b - 1)) - 1),
            (false, _) => (0, (1 << b) - 1),
        }
    }
    pub fn contains(self, o: IntTy) -> bool {
        let ((a, b), (c, d)) = (self.range(), o.range());
        a <= c && d <= b
    }
    pub fn name(self) -> String {
        let s = if self.signed { "i" } else { "u" };
        if self.size { format!("{s}size") } else { format!("{s}{}", self.bits) }
    }
}

pub const USIZE: Ty = Ty::Int(IntTy { signed: false, bits: 64, size: true });
pub const I64: Ty = Ty::Int(IntTy { signed: true, bits: 64, size: false });

pub fn unit() -> Ty {
    Ty::Tup(vec![])
}
pub fn rc(t: Ty) -> Rc<Ty> {
    Rc::new(t)
}
/// `&str`
pub fn str_ref() -> Ty {
    Ty::Ref(rc(Ty::Str))
}

/// 型の変数に何が入るかの表。
#[derive(Default)]
pub struct Infer {
    t: Vec<Option<Ty>>,
    /// 型と trait の名前、そのまま複製できる型か
    pub names: Vec<String>,
    pub traits: Vec<String>,
    pub copy_adt: Vec<bool>,
}

impl Infer {
    pub fn var(&mut self) -> Ty {
        self.t.push(None);
        Ty::Var(self.t.len() - 1)
    }
    pub fn ivar(&mut self) -> Ty {
        self.t.push(None);
        Ty::IVar(self.t.len() - 1)
    }
    /// 変数なら、決まっている中身に置き換える(外側だけ)
    pub fn get(&self, t: &Ty) -> Ty {
        let mut t = t.clone();
        while let Ty::Var(i) | Ty::IVar(i) = t {
            match &self.t[i] {
                Some(u) => t = u.clone(),
                None => break,
            }
        }
        t
    }
    /// 中まで全部置き換える。決まらなかった整数は `i64`
    pub fn full(&self, t: &Ty) -> Ty {
        let r = |t: &Rc<Ty>| rc(self.full(t));
        match self.get(t) {
            Ty::IVar(_) => I64,
            Ty::Tup(v) => Ty::Tup(v.iter().map(|t| self.full(t)).collect()),
            Ty::Arr(t) => Ty::Arr(r(&t)),
            Ty::Vec(t) => Ty::Vec(r(&t)),
            Ty::Deque(t) => Ty::Deque(r(&t)),
            Ty::Slice(t) => Ty::Slice(r(&t)),
            Ty::Opt(t) => Ty::Opt(r(&t)),
            Ty::Ref(t) => Ty::Ref(r(&t)),
            Ty::Mut(t) => Ty::Mut(r(&t)),
            Ty::Range(t) => Ty::Range(r(&t)),
            Ty::Pad(t) => Ty::Pad(r(&t)),
            t => t,
        }
    }
    /// 2つを同じ型にする。できなければ false
    pub fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.get(a), self.get(b));
        match (&a, &b) {
            _ if a == b => true,
            (Ty::Var(i), t) | (t, Ty::Var(i)) => {
                if self.occurs(*i, t) {
                    return false;
                }
                self.t[*i] = Some(t.clone());
                true
            }
            (Ty::IVar(i), t @ (Ty::Int(_) | Ty::IVar(_))) | (t @ Ty::Int(_), Ty::IVar(i)) => {
                self.t[*i] = Some(t.clone());
                true
            }
            (Ty::Never, _) | (_, Ty::Never) => true,
            (Ty::Tup(x), Ty::Tup(y)) => x.len() == y.len() && x.iter().zip(y).all(|(x, y)| self.unify(x, y)),
            (Ty::Arr(x), Ty::Arr(y))
            | (Ty::Vec(x), Ty::Vec(y))
            | (Ty::Deque(x), Ty::Deque(y))
            | (Ty::Slice(x), Ty::Slice(y))
            | (Ty::Opt(x), Ty::Opt(y))
            | (Ty::Ref(x), Ty::Ref(y))
            | (Ty::Mut(x), Ty::Mut(y))
            | (Ty::Range(x), Ty::Range(y))
            | (Ty::Pad(x), Ty::Pad(y)) => self.unify(x, y),
            _ => false,
        }
    }
    fn occurs(&self, i: usize, t: &Ty) -> bool {
        match self.get(t) {
            Ty::Var(j) => i == j,
            Ty::Tup(v) => v.iter().any(|t| self.occurs(i, t)),
            Ty::Arr(t) | Ty::Vec(t) | Ty::Deque(t) | Ty::Slice(t) | Ty::Opt(t) | Ty::Ref(t) | Ty::Mut(t) | Ty::Range(t) | Ty::Pad(t) => self.occurs(i, &t),
            _ => false,
        }
    }
    /// 使っても元が残る(複製される)型か。まだ決まっていなければ `None`
    pub fn copy(&self, t: &Ty) -> Option<bool> {
        match self.get(t) {
            Ty::Int(_) | Ty::Math | Ty::IVar(_) | Ty::F64 | Ty::Bool | Ty::Char | Ty::Ref(_) | Ty::Range(_) | Ty::Never => Some(true),
            Ty::Tup(v) => v.iter().try_fold(true, |a, t| Some(a & self.copy(t)?)),
            Ty::Opt(t) => self.copy(&t),
            Ty::Adt(i) => Some(self.copy_adt[i]),
            Ty::Union(v) => v.iter().try_fold(true, |a, t| Some(a & self.copy(t)?)),
            Ty::Var(_) => None,
            _ => Some(false),
        }
    }
    /// エラーに出す名前
    pub fn show(&self, t: &Ty) -> String {
        match self.get(t) {
            Ty::Int(i) => i.name(),
            Ty::Math => "計算の途中の整数".into(),
            Ty::F64 => "f64".into(),
            Ty::Bool => "bool".into(),
            Ty::Char => "char".into(),
            Ty::String => "String".into(),
            Ty::Str => "str".into(),
            Ty::Tup(v) => format!("({})", v.iter().map(|t| self.show(t)).collect::<Vec<_>>().join(", ")),
            Ty::Arr(t) => format!("[{}; _]", self.show(&t)),
            Ty::Vec(t) => format!("Vec<{}>", self.show(&t)),
            Ty::Deque(t) => format!("Deque<{}>", self.show(&t)),
            Ty::Slice(t) => format!("[{}]", self.show(&t)),
            Ty::Opt(t) => format!("Option<{}>", self.show(&t)),
            Ty::Ref(t) => format!("&{}", self.show(&t)),
            Ty::Mut(t) => format!("&mut {}", self.show(&t)),
            Ty::Range(t) => format!("{} の範囲", self.show(&t)),
            Ty::Pad(t) => format!("{} の並び", self.show(&t)),
            Ty::Adt(i) => self.names[i].clone(),
            Ty::Dyn(i) => format!("dyn {}", self.names[i]),
            Ty::DynT(i) => format!("dyn {}", self.traits[i]),
            Ty::Union(v) => v.iter().map(|t| self.show(t)).collect::<Vec<_>>().join(" | "),
            Ty::Never => "!".into(),
            Ty::Var(_) => "_".into(),
            Ty::IVar(_) => "整数".into(),
        }
    }
}
