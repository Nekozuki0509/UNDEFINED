//! 記号のままの値と、ある時点での状態。

use super::solve::{F, *};
use super::*;
use crate::types::{IntTy, Ty};
use std::collections::BTreeMap;
use std::rc::Rc;

/// 今までに行った足し算と引き算の回数を表す、特別な番号。
/// 「小さな値から始めて、小さな定数を足していくだけの値は、あふれない」を示すのに使う
pub const CLOCK: Atom = 0;
/// 1つのプログラムが行う足し算の回数の上限。1秒に10億回でも9年かかる
pub const MAX_STEPS: i128 = 1 << 58;
/// 1回に足す「小さな定数」と、始まりの「小さな値」
pub const SMALL: (i128, i128) = (16, 1 << 40);
/// 配列は1要素1バイト以上なので、長さはこれを超えない
const MAX_LEN: i128 = (1 << 63) - 1;

#[derive(Clone, Debug, PartialEq)]
pub enum V {
    Int(Lin),
    Bool(F),
    /// 中身があるための条件と、中身
    Opt(F, Rc<V>),
    Tup(Rc<Vec<V>>),
    /// struct や enum の値。わかっていれば、値の番号
    Obj(Option<usize>, Rc<Vec<V>>),
    /// 配列。長さと、どの要素にも言えること
    Arr(Lin, Rc<Sh>),
    Str(Lin),
    /// 始まり、終わり、逆順か
    Range(Lin, Option<Lin>, bool),
    Pad(Rc<V>),
    /// struct の最後に付く、実行時に決まる型の引数の数。`Dsu<n>` の n など
    Nums(Rc<Vec<Lin>>),
    /// Map と Set。型、キーごとの「入っている」という条件、どの値にも言えること
    Map(Ty, Rc<Vec<(KeyId, F)>>, Rc<Sh>),
    /// 中身はわからないが、同じものかどうかはわかる値。`char` など
    Tag(Ty, Lin),
    /// `&mut` で借りられて、いつ変わるかわからない
    Leak(Ty),
    /// その型の、何もわからない値。`Ty::Never` なら型もわからない
    Any(Ty),
}

/// Map のキー。同じ形なら、必ず同じ値
#[derive(Clone, Debug, PartialEq)]
pub enum KeyId {
    Int(Lin),
    /// 文字列の値は、長さを表す番号で見分ける。写しを作っても番号は同じで、別の文字列なら必ず違う番号になる
    Str(Atom),
    Lit(String),
    /// enum の、中身の無い値
    Con(usize),
    Tup(Vec<KeyId>),
}
pub const UNKNOWN: V = V::Any(Ty::Never);

/// 配列の、どの要素にも言えること。
#[derive(Clone, Debug, PartialEq)]
pub enum Sh {
    /// 要素がまだ無いので、何を言っても成り立つ
    Bot,
    /// 整数。`(true, x)` は x 以下、`(false, x)` は x 以上
    Int { ty: IntTy, bot: bool, facts: Vec<Fact> },
    Tup(Vec<Sh>),
    Obj(Vec<Sh>),
    Arr(Len, Rc<Sh>),
    Opt(Rc<Sh>),
    Any(Ty),
}
pub type Fact = (bool, Lin);
#[derive(Clone, Debug, PartialEq)]
pub enum Len {
    Bot,
    Is(Lin),
    Any,
}

/// わかっていることの並び。枝分かれしても、前の部分は共有する。
#[derive(Clone, Default)]
pub struct Known(Option<Rc<(F, Known)>>);
impl Known {
    pub fn list(&self) -> Vec<F> {
        self.since(&Known(None))
    }
    /// `base` より後に足したもの
    pub fn since(&self, base: &Known) -> Vec<F> {
        let (mut v, mut k) = (vec![], self);
        while let Some(x) = &k.0 {
            if base.0.as_ref().is_some_and(|b| Rc::ptr_eq(b, x)) {
                break;
            }
            v.push(x.0.clone());
            k = &x.1;
        }
        v.reverse();
        v
    }
}

/// `xs[i].0` のような場所。添字の式の値まで同じなら、同じ場所
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Step {
    Field(usize),
    Index(Lin),
}

#[derive(Clone)]
pub struct St {
    pub env: BTreeMap<usize, V>,
    pub known: Known,
    /// ここには来ない
    pub dead: bool,
    /// 今の `CLOCK` の値
    pub clock: Lin,
    /// 一度読んだ配列の要素。同じ所を2回読んだら、同じ値になる
    pub read: Vec<(usize, Vec<Step>, V)>,
}
impl St {
    pub fn new(clock: Lin) -> St {
        St { env: BTreeMap::new(), known: Known(None), dead: false, clock, read: vec![] }
    }
    pub fn assume(&mut self, f: F) {
        match f {
            F::True => {}
            F::False => self.dead = true,
            F::And(v) => v.iter().for_each(|f| self.assume(f.clone())),
            f => self.known = Known(Some(Rc::new((f, self.known.clone())))),
        }
    }
    /// この変数の要素について、覚えていることを忘れる。
    pub fn forget(&mut self, slot: usize) {
        self.read.retain(|r| r.0 != slot);
    }
}

pub fn strip(t: &Ty) -> &Ty {
    match t {
        Ty::Ref(t) | Ty::Mut(t) => strip(t),
        t => t,
    }
}
/// Map のキーとして見分けられる値か。
pub fn key_id(h: &H, v: &V) -> Option<KeyId> {
    if let H::Const(crate::run::Value::Str(s)) = h {
        return Some(KeyId::Lit(s.to_string()));
    }
    fn id(v: &V) -> Option<KeyId> {
        Some(match v {
            V::Int(l) | V::Tag(_, l) => KeyId::Int(l.clone()),
            V::Str(l) if l.c == 0 && matches!(l.t[..], [(_, 1)]) => KeyId::Str(l.t[0].0),
            V::Obj(Some(c), f) if f.is_empty() => KeyId::Con(*c),
            V::Tup(v) if !v.is_empty() => KeyId::Tup(v.iter().map(id).collect::<Option<_>>()?),
            _ => return None,
        })
    }
    id(v)
}
/// 型の引数に使っている変数
fn nums(t: &Ty) -> Vec<usize> {
    let mut v = vec![];
    if let Ty::Adt(_, a) | Ty::Dyn(_, a) = strip(t) {
        a.iter().for_each(|t| find_rts(t, &mut v));
    }
    v
}
fn find_rts(t: &Ty, out: &mut Vec<usize>) {
    if let Ty::Rt(i) = t
        && !out.contains(i)
    {
        out.push(*i);
    }
    t.map(&mut |t| {
        find_rts(t, out);
        Ty::Never
    });
}
pub fn int(v: i128) -> V {
    V::Int(Lin::n(v))
}
pub fn unit_v() -> V {
    V::Tup(Rc::new(vec![]))
}

impl Cx<'_> {
    // ---- 式を作る。128ビットを超えるものは、わからない値にする ----
    pub fn free(&mut self) -> Lin {
        Lin::atom(self.at.free(None, None))
    }
    pub fn add(&mut self, a: &Lin, b: &Lin, k: i128) -> Lin {
        a.add_mul(b, k).unwrap_or_else(|| self.free())
    }
    pub fn plus(&mut self, a: &Lin, k: i128) -> Lin {
        self.add(a, &Lin::n(1), k)
    }
    pub fn flag(&mut self) -> F {
        let b = Lin::atom(self.at.free(Some(0), Some(1)));
        F::Le(Lin::n(1).add_mul(&b, -1).unwrap())
    }
    /// a <= b
    pub fn le(&mut self, a: &Lin, b: &Lin) -> F {
        match a.add_mul(b, -1) {
            Some(l) if l.t.is_empty() || l.c.abs() <= 2 * BIG => le0(l),
            _ => self.flag(),
        }
    }
    pub fn lt(&mut self, a: &Lin, b: &Lin) -> F {
        let a = self.plus(a, 1);
        self.le(&a, b)
    }
    pub fn eq(&mut self, a: &Lin, b: &Lin) -> F {
        if a == b {
            return F::True;
        }
        F::and(vec![self.le(a, b), self.le(b, a)])
    }
    /// lo <= x < hi
    pub fn within(&mut self, lo: &Lin, x: &Lin, hi: &Lin) -> F {
        F::and(vec![self.le(lo, x), self.lt(x, hi)])
    }
    /// 型の範囲に収まるか
    pub fn fits(&mut self, st: &St, x: &Lin, lo: i128, hi: i128) -> F {
        // 端は 2^100 までしか扱わない。それより大きい型では、少し厳しめになる
        let (lo, hi) = (lo.max(-BIG), hi.min(BIG));
        let mut b = self.at.bounds(x);
        if !(b.0.is_some_and(|a| a >= lo) && b.1.is_some_and(|z| z <= hi)) {
            // かけ算を含む式は、証明器に渡す前に、それぞれの範囲から見積もる
            b = self.at.estimate(x, &st.known.list());
        }
        let (a, z) = b;
        let low = if a.is_some_and(|a| a >= lo) { F::True } else { self.le(&Lin::n(lo), x) };
        let high = if z.is_some_and(|z| z <= hi) { F::True } else { self.le(x, &Lin::n(hi)) };
        F::and(vec![low, high])
    }
    pub fn nonneg(&self, x: &Lin) -> bool {
        self.at.bounds(x).0.is_some_and(|l| l >= 0)
    }
    /// 「c なら a、そうでなければ b」という値
    pub fn pick(&mut self, st: &mut St, c: &F, a: &Lin, b: &Lin) -> Lin {
        match c {
            F::True => return a.clone(),
            F::False => return b.clone(),
            _ if a == b => return a.clone(),
            _ => {}
        }
        let ((al, ah), (bl, bh)) = (self.at.bounds(a), self.at.bounds(b));
        let x = Lin::atom(self.at.free(al.zip(bl).map(|(a, b)| a.min(b)), ah.zip(bh).map(|(a, b)| a.max(b))));
        let (p, q) = (self.eq(&x, a), self.eq(&x, b));
        st.assume(F::or(vec![F::and(vec![c.clone(), p]), F::and(vec![c.not(), q])]));
        x
    }

    // ---- 値を作る ----
    pub fn fresh_int(&mut self, t: IntTy) -> Lin {
        let (lo, hi) = t.range();
        Lin::atom(self.at.free(Some(lo), Some(hi)))
    }
    pub fn fresh_len(&mut self) -> Lin {
        Lin::atom(self.at.free(Some(0), Some(MAX_LEN)))
    }
    /// その型の、何もわからない値。
    pub fn fresh(&mut self, t: &Ty) -> V {
        match strip(t) {
            Ty::Int(i) => V::Int(self.fresh_int(*i)),
            Ty::Math => V::Int(self.free()),
            Ty::Bool => V::Bool(self.flag()),
            Ty::Opt(t) => V::Opt(self.flag(), Rc::new(self.fresh(t))),
            Ty::Tup(v) => V::Tup(Rc::new(v.iter().map(|t| self.fresh(t)).collect())),
            Ty::Arr(t) | Ty::Vec(t) | Ty::Deque(t) | Ty::Slice(t) => V::Arr(self.fresh_len(), Rc::new(Sh::Any((**t).clone()))),
            Ty::String | Ty::Str => V::Str(self.fresh_len()),
            t @ (Ty::Map(..) | Ty::Set(_)) => V::Map(t.clone(), Rc::default(), Rc::new(Sh::Any(Self::elem(t)))),
            Ty::Char => V::Tag(Ty::Char, Lin::atom(self.at.free(Some(0), Some(0x10ffff)))),
            // struct は入れ子が終わらないことがあるので、中は要るときに作る
            t => V::Any(t.clone()),
        }
    }
    /// struct のフィールドの型。struct でなければ `None`
    pub fn fields(&self, t: &Ty) -> Option<Vec<Ty>> {
        match strip(t) {
            Ty::Adt(i, a) | Ty::Dyn(i, a) if !self.p.adts[*i].is_enum => Some(self.p.adts[*i].fields.iter().map(|t| t.subst(a)).collect()),
            Ty::Tup(v) => Some(v.clone()),
            _ => None,
        }
    }
    /// 中身の型。配列の要素、Map の値
    pub fn elem(t: &Ty) -> Ty {
        match strip(t) {
            Ty::Arr(t) | Ty::Vec(t) | Ty::Deque(t) | Ty::Slice(t) | Ty::Set(t) | Ty::Opt(t) | Ty::Range(t) | Ty::Pad(t) => (**t).clone(),
            Ty::Map(_, v) => (**v).clone(),
            _ => Ty::Never,
        }
    }
    pub fn field_ty(&self, t: &Ty, i: usize) -> Ty {
        self.fields(t).and_then(|f| f.get(i).cloned()).unwrap_or(Ty::Never)
    }
    /// struct の中を1段だけ開く。
    pub fn open(&mut self, st: &mut St, v: &mut V) {
        if let V::Any(t) = v
            && let Some(f) = self.fields(t)
        {
            let t = &t.clone();
            let n = nums(t).len();
            let mut f: Vec<V> = f.iter().map(|t| self.fresh(t)).collect();
            if n > 0 {
                f.push(V::Nums(Rc::new((0..n).map(|_| self.free()).collect())));
            }
            *v = V::Obj(None, Rc::new(f));
            self.know(st, v, t, None);
        }
    }
    /// `Dsu<n>` の型の変数なら、値の中の数は、今の n と同じ。
    pub fn number(&mut self, st: &mut St, v: &mut V, t: &Ty) {
        let n = nums(t);
        if n.is_empty() {
            return;
        }
        self.open(st, v);
        if let V::Obj(_, f) = v
            && let Some(V::Nums(x)) = Rc::make_mut(f).last_mut()
        {
            for (x, i) in Rc::make_mut(x).iter_mut().zip(n) {
                if let Some(V::Int(l)) = st.env.get(&i).cloned()
                    && l != *x
                {
                    // 前の番号で言っていたことも使えるように、つないでおく
                    let same = self.eq(x, &l);
                    st.assume(same);
                    *x = l;
                }
            }
        }
    }
    /// わからない所を、変数の型を使って作る。
    pub fn typed(&mut self, v: V, t: &Ty) -> V {
        let t = strip(t);
        match v {
            V::Any(Ty::Never) => self.fresh(t),
            V::Map(_, k, sh) => V::Map(t.clone(), k, Rc::new(self.typed_sh(&sh, &Self::elem(t), 0))),
            V::Opt(f, x) => {
                let x = self.typed((*x).clone(), &Self::elem(t));
                V::Opt(f, Rc::new(x))
            }
            V::Tup(v) => V::Tup(Rc::new(v.iter().enumerate().map(|(i, v)| self.typed(v.clone(), &self.field_ty(t, i))).collect())),
            V::Arr(n, sh) => V::Arr(n, Rc::new(self.typed_sh(&sh, &Self::elem(t), 0))),
            v => v,
        }
    }
    fn typed_sh(&self, s: &Sh, t: &Ty, deep: usize) -> Sh {
        let t = strip(t);
        match s {
            Sh::Any(Ty::Never) => Sh::Any(t.clone()),
            Sh::Bot => match t {
                Ty::Int(i) => Sh::Int { ty: *i, bot: true, facts: vec![] },
                Ty::Arr(e) | Ty::Vec(e) | Ty::Deque(e) | Ty::Slice(e) => Sh::Arr(Len::Bot, Rc::new(self.typed_sh(&Sh::Bot, e, deep))),
                Ty::Opt(e) => Sh::Opt(Rc::new(self.typed_sh(&Sh::Bot, e, deep))),
                Ty::Tup(v) => Sh::Tup(v.iter().map(|t| self.typed_sh(&Sh::Bot, t, deep)).collect()),
                Ty::Never => Sh::Bot,
                t => match self.fields(t) {
                    Some(f) if deep < 2 => Sh::Obj(f.iter().map(|t| self.typed_sh(&Sh::Bot, t, deep + 1)).collect()),
                    _ => Sh::Any(t.clone()),
                },
            },
            Sh::Arr(n, e) => Sh::Arr(n.clone(), Rc::new(self.typed_sh(e, &Self::elem(t), deep))),
            Sh::Opt(e) => Sh::Opt(Rc::new(self.typed_sh(e, &Self::elem(t), deep))),
            Sh::Tup(v) => Sh::Tup(v.iter().enumerate().map(|(i, s)| self.typed_sh(s, &self.field_ty(t, i), deep)).collect()),
            Sh::Int { bot, facts, .. } if let Ty::Int(i) = t => Sh::Int { ty: *i, bot: *bot, facts: facts.clone() },
            s => s.clone(),
        }
    }
    /// どの要素にも言えることだけがわかる、1つの要素。
    pub fn one(&mut self, st: &mut St, s: &Sh) -> V {
        match s {
            Sh::Bot => UNKNOWN,
            Sh::Any(t) => self.fresh(t),
            Sh::Int { ty, facts, .. } => {
                let x = self.fresh_int(*ty);
                for (up, l) in tidy(facts) {
                    let f = self.fact(st, *up, l, &x);
                    st.assume(f);
                }
                V::Int(x)
            }
            Sh::Tup(v) => V::Tup(Rc::new(v.iter().map(|s| self.one(st, s)).collect())),
            Sh::Obj(v) => V::Obj(None, Rc::new(v.iter().map(|s| self.one(st, s)).collect())),
            Sh::Arr(n, e) => V::Arr(if let Len::Is(n) = n { n.clone() } else { self.fresh_len() }, e.clone()),
            Sh::Opt(e) => {
                let c = self.flag();
                self.some(st, c, e)
            }
        }
    }
    /// 前に読んだ要素について、言えることをもう一度足す。
    pub fn again(&mut self, st: &mut St, s: &Sh, v: &V) {
        match (s, v) {
            (Sh::Int { facts, .. }, V::Int(x)) => {
                let old = st.known.list();
                for (up, l) in tidy(facts) {
                    let f = self.fact(st, *up, l, x);
                    if !old.contains(&f) {
                        st.assume(f);
                    }
                }
            }
            (Sh::Tup(s) | Sh::Obj(s), V::Tup(v) | V::Obj(_, v)) => s.iter().zip(v.iter()).for_each(|(s, v)| self.again(st, s, v)),
            _ => {}
        }
    }
    fn fact(&mut self, st: &St, up: bool, l: &Lin, x: &Lin) -> F {
        let l = l.subst(CLOCK, &st.clock).unwrap_or_else(|| self.free());
        if up { self.le(x, &l) } else { self.le(&l, x) }
    }

    // ---- 要素に言えること ----
    /// 見えている整数と長さ、数。候補の相手にする
    pub fn terms(&self, env: &BTreeMap<usize, V>, skip: &dyn Fn(usize) -> bool) -> Vec<Lin> {
        fn cells(v: &V, deep: bool, out: &mut Vec<Lin>) {
            match v {
                V::Int(l) | V::Arr(l, _) => out.push(l.clone()),
                V::Obj(_, v) | V::Tup(v) if deep => v.iter().for_each(|v| cells(v, false, out)),
                _ => {}
            }
        }
        let mut t: Vec<Lin> = self.consts.iter().map(|n| Lin::n(*n)).collect();
        for (_, v) in env.iter().filter(|x| !skip(*x.0)) {
            cells(v, true, &mut t);
        }
        let mut out: Vec<Lin> = vec![];
        for l in t {
            for l in [l.add_mul(&Lin::n(1), -1), Some(l)].into_iter().flatten() {
                if !out.contains(&l) {
                    out.push(l);
                }
            }
        }
        out
    }
    pub fn facts(&self, env: &BTreeMap<usize, V>) -> Vec<Fact> {
        let mut v: Vec<Fact> = self.terms(env, &|_| false).into_iter().flat_map(|l| [(true, l.clone()), (false, l)]).collect();
        v.push((true, Lin { c: SMALL.1, t: vec![(CLOCK, SMALL.0)] }));
        v.push((false, Lin { c: -SMALL.1, t: vec![(CLOCK, -SMALL.0)] }));
        v
    }
    /// `v` を、要素の1つとして加える。
    pub fn store(&mut self, st: &St, s: &mut Sh, v: &V) {
        let all = self.facts(&st.env);
        self.store_with(st, s, v, &all);
    }
    pub fn store_with(&mut self, st: &St, s: &mut Sh, v: &V, all: &[Fact]) {
        if let Sh::Bot = s {
            *s = match v {
                V::Int(_) => Sh::Int { ty: IntTy { signed: true, bits: 128, size: false }, bot: true, facts: vec![] },
                V::Tup(v) => Sh::Tup(vec![Sh::Bot; v.len()]),
                V::Obj(None, v) => Sh::Obj(vec![Sh::Bot; v.len()]),
                V::Arr(..) => Sh::Arr(Len::Bot, Rc::new(Sh::Bot)),
                V::Opt(_, x) if **x != UNKNOWN => Sh::Opt(Rc::new(Sh::Bot)),
                V::Any(t) => Sh::Any(t.clone()),
                V::Bool(_) => Sh::Any(Ty::Bool),
                V::Str(_) => Sh::Any(Ty::String),
                V::Map(t, ..) | V::Tag(t, _) => Sh::Any(t.clone()),
                _ => Sh::Any(Ty::Never),
            };
        }
        match (s, v) {
            (Sh::Int { bot, facts, .. }, V::Int(x)) => {
                let c: Vec<Fact> = if *bot { all.to_vec() } else { std::mem::take(facts) };
                let goals: Vec<F> = c.iter().map(|(up, l)| self.fact(st, *up, l, x)).collect();
                let ok = self.prove_each(st, &goals);
                // ゆるいものも残しておく。きついほうが後で崩れたときに要る
                *facts = c.into_iter().zip(ok).filter(|x| x.1).map(|x| x.0).collect();
                *bot = false;
            }
            (Sh::Tup(a) | Sh::Obj(a), V::Tup(b) | V::Obj(_, b)) if a.len() == b.len() => a.iter_mut().zip(b.iter()).for_each(|(a, b)| self.store_with(st, a, b, all)),
            (Sh::Opt(a), V::Opt(c, x)) => {
                // 中身があるときだけ考えればよい
                let mut s2 = st.clone();
                s2.assume(c.clone());
                if !s2.dead {
                    self.store_with(&s2, Rc::make_mut(a), x, all);
                }
            }
            (Sh::Arr(n, e), V::Arr(m, f)) => {
                self.join_len(st, n, &Len::Is(m.clone()));
                self.join_sh(st, Rc::make_mut(e), f);
            }
            (Sh::Any(_), _) => {}
            (s, _) => lose(s),
        }
    }
    fn join_len(&mut self, st: &St, a: &mut Len, b: &Len) {
        match (&*a, b) {
            (Len::Bot, b) => *a = b.clone(),
            (_, Len::Bot) => {}
            (Len::Is(x), Len::Is(y)) => {
                let g = self.eq(x, y);
                if !self.prove(st, &g) {
                    *a = Len::Any;
                }
            }
            _ => *a = Len::Any,
        }
    }
    /// 両方の要素に言えることだけを残す。
    pub fn join_sh(&mut self, st: &St, a: &mut Sh, b: &Sh) {
        match (a, b) {
            (_, Sh::Bot) | (_, Sh::Int { bot: true, .. }) => {}
            (a @ (Sh::Bot | Sh::Int { bot: true, .. }), b) => *a = b.clone(),
            (Sh::Int { facts, .. }, Sh::Int { facts: g, .. }) if facts.iter().all(|f| g.contains(f)) => {}
            (a @ Sh::Int { .. }, b @ Sh::Int { .. }) => {
                let mut s2 = st.clone();
                let v = self.one(&mut s2, b);
                self.store_with(&s2, a, &v, &[]);
            }
            (Sh::Tup(a), Sh::Tup(b)) | (Sh::Obj(a), Sh::Obj(b)) if a.len() == b.len() => a.iter_mut().zip(b).for_each(|(a, b)| self.join_sh(st, a, b)),
            (Sh::Opt(a), Sh::Opt(b)) => self.join_sh(st, Rc::make_mut(a), b),
            (Sh::Arr(n, e), Sh::Arr(m, f)) => {
                self.join_len(st, n, m);
                self.join_sh(st, Rc::make_mut(e), f);
            }
            (Sh::Any(_), _) => {}
            (a, _) => lose(a),
        }
    }

    // ---- 合流 ----
    /// 枝分かれした状態を1つにまとめる。`base` は分かれる前。
    pub fn join(&mut self, base: &St, ends: Vec<(St, V)>) -> (St, V) {
        let mut ends: Vec<_> = ends.into_iter().filter(|e| !e.0.dead).collect();
        if ends.is_empty() {
            let mut s = base.clone();
            s.dead = true;
            return (s, UNKNOWN);
        }
        if ends.len() == 1 {
            let (mut s, v) = ends.pop().unwrap();
            s.env.retain(|k, _| base.env.contains_key(k));
            return (s, v);
        }
        let (sts, vals): (Vec<St>, Vec<V>) = ends.into_iter().unzip();
        let mut eqs: Vec<Vec<F>> = vec![vec![]; sts.len()];
        let mut out = base.clone();
        let live: Vec<usize> = (0..sts.len()).collect();
        for k in base.env.keys() {
            let vs: Vec<&V> = sts.iter().map(|s| s.env.get(k).unwrap_or(&UNKNOWN)).collect();
            let v = self.join_v(&sts, &live, &vs, &mut eqs);
            let v = self.typed(v, &self.f.tys[*k].clone());
            out.env.insert(*k, v);
        }
        let v = self.join_v(&sts, &live, &vals.iter().collect::<Vec<_>>(), &mut eqs);
        out.clock = self.join_int(&live, &sts.iter().map(|s| &s.clock).collect::<Vec<_>>(), &mut eqs);
        out.read = sts[0].read.iter().filter(|r| sts.iter().all(|s| s.read.contains(r))).cloned().collect();
        let alts = sts.iter().zip(eqs).map(|(s, e)| F::and([s.known.since(&base.known), e].concat())).collect();
        out.assume(F::or(alts));
        (out, v)
    }
    fn join_int(&mut self, live: &[usize], ls: &[&Lin], eqs: &mut [Vec<F>]) -> Lin {
        if ls.iter().all(|l| *l == ls[0]) {
            return ls[0].clone();
        }
        let b: Vec<_> = ls.iter().map(|l| self.at.bounds(l)).collect();
        let lo = b.iter().map(|b| b.0).collect::<Option<Vec<_>>>().map(|v| v.into_iter().min().unwrap());
        let hi = b.iter().map(|b| b.1).collect::<Option<Vec<_>>>().map(|v| v.into_iter().max().unwrap());
        let x = Lin::atom(self.at.free(lo, hi));
        for (i, l) in live.iter().zip(ls) {
            let e = self.eq(&x, l);
            eqs[*i].push(e);
        }
        x
    }
    fn join_bool(&mut self, live: &[usize], fs: &[&F], eqs: &mut [Vec<F>]) -> F {
        if fs.iter().all(|f| *f == fs[0]) {
            return fs[0].clone();
        }
        let x = self.flag();
        for (i, f) in live.iter().zip(fs) {
            eqs[*i].push(iff(&x, f));
        }
        x
    }
    fn join_shapes(&mut self, sts: &[St], live: &[usize], v: &[&Rc<Sh>]) -> Sh {
        let mut s = (**v[0]).clone();
        for (i, x) in v.iter().enumerate().skip(1) {
            if matches!(s, Sh::Bot) {
                s = (***x).clone();
                continue;
            }
            // 最初の枝の要素に言えることが、ほかの枝でも言えるか
            self.join_sh(&sts[live[i]], &mut s, x);
        }
        s
    }
    /// `live` は、`vs` のそれぞれがどの枝のものか
    fn join_v(&mut self, sts: &[St], live: &[usize], vs: &[&V], eqs: &mut [Vec<F>]) -> V {
        if vs.iter().all(|v| *v == vs[0]) {
            return vs[0].clone();
        }
        if let Some(l) = vs.iter().find(|v| matches!(v, V::Leak(_))) {
            return (*l).clone();
        }
        // struct は、片方だけ開いていたら揃える
        let wide: Vec<V>;
        let mut vs = vs;
        let refs: Vec<&V>;
        if vs.iter().any(|v| matches!(v, V::Obj(..))) && vs.iter().any(|v| matches!(v, V::Any(_))) {
            wide = vs
                .iter()
                .map(|v| {
                    let mut v = (*v).clone();
                    self.open(&mut sts[0].clone(), &mut v);
                    v
                })
                .collect();
            refs = wide.iter().collect();
            vs = &refs;
        }
        macro_rules! all {
            ($p:pat => $e:expr) => {
                vs.iter().map(|v| if let $p = v { Some($e) } else { None }).collect::<Option<Vec<_>>>()
            };
        }
        let kids = |c: &mut Self, v: Vec<&Rc<Vec<V>>>, eqs: &mut [Vec<F>]| -> Option<Vec<V>> {
            let n = v[0].len();
            v.iter().all(|x| x.len() == n).then(|| (0..n).map(|i| c.join_v(sts, live, &v.iter().map(|x| &x[i]).collect::<Vec<_>>(), eqs)).collect())
        };
        if let Some(l) = all!(V::Int(l) => l) {
            return V::Int(self.join_int(live, &l, eqs));
        }
        if let Some(l) = all!(V::Str(l) => l) {
            return V::Str(self.join_int(live, &l, eqs));
        }
        if let Some(f) = all!(V::Bool(f) => f) {
            return V::Bool(self.join_bool(live, &f, eqs));
        }
        if let Some(v) = all!(V::Opt(f, x) => (f, &**x)) {
            let f = self.join_bool(live, &v.iter().map(|x| x.0).collect::<Vec<_>>(), eqs);
            // 中身の無い枝は、中身の値に関わらない
            let some: Vec<usize> = (0..v.len()).filter(|i| *v[*i].0 != F::False).collect();
            let x = match some.is_empty() {
                true => UNKNOWN,
                false => self.join_v(sts, &some.iter().map(|i| live[*i]).collect::<Vec<_>>(), &some.iter().map(|i| v[*i].1).collect::<Vec<_>>(), eqs),
            };
            return V::Opt(f, Rc::new(x));
        }
        if let Some(v) = all!(V::Map(t, k, s) => (t, k, s)) {
            // 全部の枝で覚えているキーだけを残す
            let mut keys = vec![];
            for (id, _) in v[0].1.iter() {
                let f: Option<Vec<&F>> = v.iter().map(|x| x.1.iter().find(|k| k.0 == *id).map(|k| &k.1)).collect();
                if let Some(f) = f {
                    keys.push((id.clone(), self.join_bool(live, &f, eqs)));
                }
            }
            let s = self.join_shapes(sts, live, &v.iter().map(|x| x.2).collect::<Vec<_>>());
            return V::Map(v[0].0.clone(), Rc::new(keys), Rc::new(s));
        }
        if let Some(v) = all!(V::Tag(t, l) => (t, l)) {
            return V::Tag(v[0].0.clone(), self.join_int(live, &v.iter().map(|x| x.1).collect::<Vec<_>>(), eqs));
        }
        if let Some(v) = all!(V::Nums(v) => v)
            && v.iter().all(|x| x.len() == v[0].len())
        {
            return V::Nums(Rc::new((0..v[0].len()).map(|i| self.join_int(live, &v.iter().map(|x| &x[i]).collect::<Vec<_>>(), eqs)).collect()));
        }
        if let Some(v) = all!(V::Tup(v) => v)
            && let Some(v) = kids(self, v, eqs)
        {
            return V::Tup(Rc::new(v));
        }
        if let Some(v) = all!(V::Obj(c, v) => (c, v))
            && (v.iter().all(|x| x.0 == v[0].0) || v.iter().any(|x| x.0.is_none()))
            && let Some(f) = kids(self, v.iter().map(|x| x.1).collect(), eqs)
        {
            return V::Obj(if v.iter().all(|x| x.0 == v[0].0) { *v[0].0 } else { None }, Rc::new(f));
        }
        if let Some(v) = all!(V::Arr(n, s) => (n, s)) {
            let n = self.join_int(live, &v.iter().map(|x| x.0).collect::<Vec<_>>(), eqs);
            let s = self.join_shapes(sts, live, &v.iter().map(|x| x.1).collect::<Vec<_>>());
            return V::Arr(n, Rc::new(s));
        }
        match vs.iter().find_map(|v| if let V::Any(t) = v { Some(t) } else { None }) {
            Some(t) => V::Any(t.clone()),
            None => UNKNOWN,
        }
    }
}
impl V {
    /// 配列の要素か、Map の値について言えること
    pub fn shape(&self) -> Option<&Rc<Sh>> {
        if let V::Arr(_, s) | V::Map(_, _, s) = self { Some(s) } else { None }
    }
    pub fn shape_mut(&mut self) -> Option<&mut Rc<Sh>> {
        if let V::Arr(_, s) | V::Map(_, _, s) = self { Some(s) } else { None }
    }
}
/// 両方とも成り立つか、両方とも成り立たない
pub fn iff(a: &F, b: &F) -> F {
    F::or(vec![F::and(vec![a.clone(), b.clone()]), F::and(vec![a.not(), b.not()])])
}
/// 数との比較は、一番きついものだけを残す。
fn tidy(v: &[Fact]) -> Vec<&Fact> {
    let best = |up: bool| {
        let n = v.iter().filter(|f| f.0 == up).filter_map(|f| f.1.constant());
        if up { n.min() } else { n.max() }
    };
    let (lo, hi) = (best(false), best(true));
    v.iter().filter(|(up, l)| l.constant().is_none_or(|c| Some(c) == if *up { hi } else { lo })).collect()
}
/// わかっていることを全部忘れる。
pub fn lose(s: &mut Sh) {
    match s {
        Sh::Bot => *s = Sh::Any(Ty::Never),
        Sh::Int { bot, facts, .. } => {
            *bot = false;
            facts.clear();
        }
        Sh::Tup(v) | Sh::Obj(v) => v.iter_mut().for_each(lose),
        Sh::Opt(e) => lose(Rc::make_mut(e)),
        Sh::Arr(n, e) => {
            *n = Len::Any;
            lose(Rc::make_mut(e));
        }
        Sh::Any(_) => {}
    }
}
