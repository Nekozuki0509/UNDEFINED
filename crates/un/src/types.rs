//! 型と、型の推論(単一化)。

use crate::diag::Span;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct IntTy {
    pub signed: bool,
    pub bits: u16,
    /// `usize` / `isize`
    pub size: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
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
    Map(Rc<Ty>, Rc<Ty>),
    Set(Rc<Ty>),
    /// 関数とクロージャ
    Fn(Rc<Vec<Ty>>, Rc<Ty>, Fx),
    /// struct と enum。番号は宣言の順。後ろは型の引数
    Adt(usize, Args),
    /// `dyn Animal`。子ならどれでも入る
    Dyn(usize, Args),
    /// `dyn Show`。trait を持つ型ならどれでも入る
    DynT(usize),
    /// 名前の順に並べてあるので、`A | B` と `B | A` は等しい
    Union(Rc<Vec<Ty>>),
    /// `return` などの、値が来ないもの
    Never,
    /// 型の引数。今読んでいる宣言の中での番号
    Param(usize),
    /// 型の引数に書いた数
    N(i128),
    /// 型の引数に書いた変数。この番号の変数に数が入っている
    Rt(usize),
    /// まだ決まっていない型
    Var(usize),
    /// まだ決まっていない整数の型。決まらなければ `i64`
    IVar(usize),
}

pub type Args = Rc<Vec<Ty>>;

/// 関数を呼んだときに起きうるエラー。中は error の型の番号か、下の特別な番号。
/// 型が同じかを比べるときは見ない。使えるかどうかは `Infer::flow` が調べる
#[derive(Clone, Debug, Default)]
pub struct Fx(pub Rc<BTreeSet<usize>>);

impl PartialEq for Fx {
    fn eq(&self, _: &Fx) -> bool {
        true
    }
}
impl Eq for Fx {}
impl std::hash::Hash for Fx {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}
impl Fx {
    pub fn new(s: impl IntoIterator<Item = usize>) -> Fx {
        Fx(Rc::new(s.into_iter().collect()))
    }
}
/// `fails _`。どのエラーかわからない
pub const ANY: usize = usize::MAX;
/// `fails _` と書いた k 番目の引数に渡された関数のエラー。呼ぶ所で、渡したもののエラーに変わる
pub fn of_arg(k: usize) -> usize {
    ANY - 1 - k
}
/// `fails` を書いていない関数の型。そこに入る関数のエラーを集める。番号は、ソースの位置から決まる
pub fn slot(s: Span) -> usize {
    (1 << 62) + ((s.lo as usize) << 31) + s.hi as usize
}
/// 引数で受け取った関数の型に付ける、その関数の中だけの `slot`。
/// `Vec[g, |x| ..]` のように、引数と同じ型の所へ別の関数を入れても、渡されたもののエラーとは混ざらない。
/// 番号が `slot` より小さいので、`flow` はこちらに足す
pub fn local(s: usize) -> usize {
    s - (1 << 62) + (1 << 61)
}
pub fn is_slot(i: usize) -> bool {
    (1 << 61..ANY / 2).contains(&i)
}
/// `slot` の逆
pub fn slot_span(i: usize) -> Span {
    let i = if i < 1 << 62 { i - (1 << 61) } else { i - (1 << 62) };
    Span { lo: (i >> 31) as u32, hi: (i & ((1 << 31) - 1)) as u32 }
}
/// 名前を書かないと受けられないエラーの番号は、型の番号にこれを足したもの
pub const CRIT: usize = 1 << 40;
pub fn is_crit(i: usize) -> bool {
    (CRIT..2 * CRIT).contains(&i)
}
/// 大事かどうかを除いた、型の番号
pub fn kind(i: usize) -> usize {
    if is_crit(i) { i - CRIT } else { i }
}
/// `w` と書いた所で、`i` が起きてもよいか。大事なものは、`_` には入らない
pub fn covers(w: &BTreeSet<usize>, i: usize) -> bool {
    w.contains(&i) || (!is_crit(i) && (w.contains(&ANY) || w.contains(&i.wrapping_add(CRIT))))
}
/// どのエラーかわからないもの
pub fn is_open(i: usize) -> bool {
    i > ANY / 2
}

impl Ty {
    /// 中の型を全部置き換えたもの。
    pub fn map(&self, f: &mut dyn FnMut(&Ty) -> Ty) -> Ty {
        let mut r = |t: &Rc<Ty>| rc(f(t));
        match self {
            Ty::Arr(t) => Ty::Arr(r(t)),
            Ty::Vec(t) => Ty::Vec(r(t)),
            Ty::Deque(t) => Ty::Deque(r(t)),
            Ty::Slice(t) => Ty::Slice(r(t)),
            Ty::Opt(t) => Ty::Opt(r(t)),
            Ty::Ref(t) => Ty::Ref(r(t)),
            Ty::Mut(t) => Ty::Mut(r(t)),
            Ty::Range(t) => Ty::Range(r(t)),
            Ty::Pad(t) => Ty::Pad(r(t)),
            Ty::Set(t) => Ty::Set(r(t)),
            Ty::Map(k, v) => Ty::Map(r(k), r(v)),
            Ty::Tup(v) => Ty::Tup(v.iter().map(f).collect()),
            Ty::Union(v) => Ty::Union(Rc::new(v.iter().map(f).collect())),
            Ty::Adt(i, a) => Ty::Adt(*i, Rc::new(a.iter().map(f).collect())),
            Ty::Dyn(i, a) => Ty::Dyn(*i, Rc::new(a.iter().map(f).collect())),
            Ty::Fn(a, z, e) => {
                let a = a.iter().map(&mut *f).collect();
                Ty::Fn(Rc::new(a), rc(f(z)), e.clone())
            }
            t => t.clone(),
        }
    }
    /// 中に、条件に合う型があるか。
    pub fn any(&self, f: &dyn Fn(&Ty) -> bool) -> bool {
        let mut hit = f(self);
        self.map(&mut |t| {
            hit = hit || t.any(f);
            Ty::Never
        });
        hit
    }
    /// 入れ子の深さ。
    pub fn depth(&self) -> usize {
        let mut d = 0;
        self.map(&mut |t| {
            d = d.max(t.depth() + 1);
            Ty::Never
        });
        d
    }
    /// 型の引数に、実際の型を入れる。
    pub fn subst(&self, a: &[Ty]) -> Ty {
        match self {
            Ty::Param(i) => a[*i].clone(),
            t => t.map(&mut |t| t.subst(a)),
        }
    }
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
#[derive(Clone, Default)]
pub struct Infer {
    t: Vec<Option<Ty>>,
    /// 位置ごとの、そこに入る関数のエラー。前に読んだときの分から始めて、増えるだけ
    pub slots: Rc<HashMap<usize, BTreeSet<usize>>>,
    /// 関数の型が出てきたか。出てこなければ、`flow` を調べる手間を省く
    pub fns: bool,
    /// 型と trait の名前、そのまま複製できる型か
    pub names: Vec<String>,
    pub traits: Vec<String>,
    pub copy_adt: Vec<bool>,
    /// 今読んでいる宣言の、型の引数の名前
    pub params: Vec<String>,
    /// 型の引数に使った変数の名前
    pub rts: std::collections::HashMap<usize, String>,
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
            // 試しに読んだときの変数は、もう無いことがある
            match self.t.get(i) {
                Some(Some(u)) => t = u.clone(),
                _ => break,
            }
        }
        t
    }
    /// 中まで全部置き換える。決まらなかった整数は `i64`
    pub fn full(&self, t: &Ty) -> Ty {
        match self.get(t) {
            Ty::IVar(_) => I64,
            t => t.map(&mut |t| self.full(t)),
        }
    }
    /// 2つを同じ型にする。できなければ false
    pub fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.get(a), self.get(b));
        match (&a, &b) {
            _ if !self.fns && a == b => true,
            (Ty::Var(i), Ty::Var(j)) | (Ty::IVar(i), Ty::IVar(j)) if i == j => true,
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
            (Ty::Tup(x), Ty::Tup(y)) => self.unify_all(x, y),
            (Ty::Adt(i, x), Ty::Adt(j, y)) | (Ty::Dyn(i, x), Ty::Dyn(j, y)) => i == j && self.unify_all(x, y),
            (Ty::Fn(x, r, e), Ty::Fn(y, s, f)) => self.unify_all(x, y) && self.unify(r, s) && self.flow(e, f) && self.flow(f, e),
            (Ty::Map(x, r), Ty::Map(y, s)) => self.unify(x, y) && self.unify(r, s),
            (Ty::Arr(x), Ty::Arr(y))
            | (Ty::Vec(x), Ty::Vec(y))
            | (Ty::Deque(x), Ty::Deque(y))
            | (Ty::Set(x), Ty::Set(y))
            | (Ty::Slice(x), Ty::Slice(y))
            | (Ty::Opt(x), Ty::Opt(y))
            | (Ty::Ref(x), Ty::Ref(y))
            | (Ty::Mut(x), Ty::Mut(y))
            | (Ty::Range(x), Ty::Range(y))
            | (Ty::Pad(x), Ty::Pad(y)) => self.unify(x, y),
            _ => a == b,
        }
    }
    /// `got` で失敗する関数を、`want` の所へ入れる。`want` に `fails` を書いていなければ、その分を足す
    fn flow(&mut self, got: &Fx, want: &Fx) -> bool {
        let Some(s) = want.0.iter().find(|i| is_slot(**i)) else {
            return self.resolve(&got.0).iter().all(|i| covers(&want.0, *i));
        };
        // 引数の関数のエラーは、その関数の外ではどれかわからない
        let new: BTreeSet<usize> = got.0.iter().map(|i| if is_open(*i) { ANY } else { *i }).filter(|i| i != s).collect();
        if self.slots.get(s).is_none_or(|old| !new.is_subset(old)) {
            Rc::make_mut(&mut self.slots).entry(*s).or_default().extend(new);
        }
        true
    }
    /// 集めた分を、エラーの種類に直す
    pub fn resolve(&self, s: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut todo: Vec<usize> = s.iter().copied().collect();
        let (mut seen, mut out) = (BTreeSet::new(), BTreeSet::new());
        while let Some(i) = todo.pop() {
            if !is_slot(i) {
                out.insert(i);
            } else if seen.insert(i) {
                todo.extend(self.slots.get(&i).into_iter().flatten());
            }
        }
        out
    }
    pub fn unify_all(&mut self, x: &[Ty], y: &[Ty]) -> bool {
        x.len() == y.len() && x.iter().zip(y).all(|(x, y)| self.unify(x, y))
    }
    fn occurs(&self, i: usize, t: &Ty) -> bool {
        self.full(t).any(&|t| *t == Ty::Var(i))
    }
    /// 使っても元が残る(複製される)型か。まだ決まっていなければ `None`
    pub fn copy(&self, t: &Ty) -> Option<bool> {
        match self.get(t) {
            Ty::Int(_) | Ty::Math | Ty::IVar(_) | Ty::F64 | Ty::Bool | Ty::Char | Ty::Ref(_) | Ty::Range(_) | Ty::Fn(..) | Ty::Never => Some(true),
            Ty::Tup(v) => v.iter().try_fold(true, |a, t| Some(a & self.copy(t)?)),
            Ty::Opt(t) => self.copy(&t),
            Ty::Adt(i, _) => Some(self.copy_adt[i]),
            Ty::Union(v) => v.iter().try_fold(true, |a, t| Some(a & self.copy(t)?)),
            Ty::Var(_) => None,
            _ => Some(false),
        }
    }
    fn list(&self, v: &[Ty], sep: &str) -> String {
        v.iter().map(|t| self.show(t)).collect::<Vec<_>>().join(sep)
    }
    fn args(&self, a: &[Ty]) -> String {
        if a.is_empty() { String::new() } else { format!("<{}>", self.list(a, ", ")) }
    }
    /// ` fails NotFound`。失敗しないなら空
    fn show_fails(&self, e: &Fx) -> String {
        let e = self.resolve(&e.0);
        let v: Vec<String> = e.iter().filter_map(|i| Some(format!("{}{}", if is_crit(*i) { "@critical " } else { "" }, self.names.get(kind(*i))?.trim()))).collect();
        let mut v = v;
        if e.iter().any(|i| is_open(*i)) {
            v.push("_".into());
        }
        match &v[..] {
            [] => String::new(),
            [x] => format!(" fails {x}"),
            _ => format!(" fails ({})", v.join(" | ")),
        }
    }
    /// 持ち主として渡すか、借りるだけなら、失敗の少ない関数を、失敗の多い関数として使える。その分だけ `want` に合わせる
    pub fn relax(&mut self, got: &Ty, want: &Ty) -> Ty {
        if !self.fns {
            return got.clone();
        }
        let (g, w) = (self.get(got), self.get(want));
        let mut go = |a: &Rc<Ty>, b: &Rc<Ty>| rc(self.relax(a, b));
        match (&g, &w) {
            (Ty::Fn(p, r, e), Ty::Fn(_, s, f)) => {
                let r = go(r, s);
                Ty::Fn(p.clone(), r, if self.flow(e, f) { f.clone() } else { e.clone() })
            }
            (Ty::Tup(x), Ty::Tup(y)) if x.len() == y.len() => Ty::Tup(x.iter().zip(y).map(|(x, y)| self.relax(x, y)).collect()),
            (Ty::Arr(x), Ty::Arr(y)) => Ty::Arr(go(x, y)),
            (Ty::Vec(x), Ty::Vec(y)) => Ty::Vec(go(x, y)),
            (Ty::Deque(x), Ty::Deque(y)) => Ty::Deque(go(x, y)),
            (Ty::Slice(x), Ty::Slice(y)) => Ty::Slice(go(x, y)),
            (Ty::Opt(x), Ty::Opt(y)) => Ty::Opt(go(x, y)),
            (Ty::Ref(x), Ty::Ref(y)) => Ty::Ref(go(x, y)),
            (Ty::Map(k, x), Ty::Map(_, y)) => Ty::Map(k.clone(), go(x, y)),
            _ => g,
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
            Ty::Tup(v) => format!("({})", self.list(&v, ", ")),
            Ty::Arr(t) => format!("[{}; _]", self.show(&t)),
            Ty::Vec(t) => format!("Vec<{}>", self.show(&t)),
            Ty::Deque(t) => format!("Deque<{}>", self.show(&t)),
            Ty::Set(t) => format!("Set<{}>", self.show(&t)),
            Ty::Map(k, v) => format!("Map<{}, {}>", self.show(&k), self.show(&v)),
            Ty::Slice(t) => format!("[{}]", self.show(&t)),
            Ty::Opt(t) => format!("Option<{}>", self.show(&t)),
            Ty::Ref(t) => format!("&{}", self.show(&t)),
            Ty::Mut(t) => format!("&mut {}", self.show(&t)),
            Ty::Range(t) => format!("{} の範囲", self.show(&t)),
            Ty::Pad(t) => format!("{} の並び", self.show(&t)),
            Ty::Fn(a, r, e) => format!("fn({}) -> {}{}", self.list(&a, ", "), self.show(&r), self.show_fails(&e)),
            Ty::Adt(i, a) => self.names[i].clone() + &self.args(&a),
            Ty::Dyn(i, a) => format!("dyn {}{}", self.names[i], self.args(&a)),
            Ty::DynT(i) => format!("dyn {}", self.traits[i]),
            Ty::Union(v) => self.list(&v, " | "),
            Ty::Param(i) => self.params.get(i).cloned().unwrap_or("?".into()),
            Ty::N(n) => n.to_string(),
            Ty::Rt(i) => self.rts.get(&i).cloned().unwrap_or("?".into()),
            Ty::Never => "!".into(),
            Ty::Var(_) => "_".into(),
            Ty::IVar(_) => "整数".into(),
        }
    }
}
