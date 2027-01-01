//! ループ。何周しても成り立つことを見つける。
//!
//! 1. 書き換えられる整数と長さについて、候補を全部並べる (`x <= n`、`x <= y`、1周ごとの増え方 など)
//! 2. ループに入る時点で成り立たないものを捨てる
//! 3. 残ったものを仮定して1周し、崩れたものを捨てる。何も崩れなくなるまで繰り返す

use super::effect::*;
use super::solve::{F, *};
use super::*;
use crate::types::Ty;
use std::rc::Rc;

/// 変数の中の、1つの整数か配列の長さ
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Cell {
    pub slot: usize,
    pub path: Vec<usize>,
    pub len: bool,
}
/// 候補の相手。ループの間は変わらないもの
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Src {
    Num(i128),
    Cell(Cell),
    /// 2倍。セグメント木の長さなど
    Twice(Cell),
    /// 小さな値から、小さな定数を足していっただけ
    Clock,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Cand {
    /// `(true, s, d)` なら x <= s + d、`false` なら x >= s + d
    Bound(Cell, bool, Src, i128),
    /// 入る前の値より増えない、減らない
    Start(Cell, bool),
    /// `(true, c)` なら、1周に c までしか増えない。`false` なら、1周に c 以上増える。c が負なら減る
    Step(Cell, bool, i128),
    /// x <= y + d
    Less(Cell, Cell, i128),
    /// x の増えた量は、y の増えた量以下、または同じ
    Grow(Cell, Cell, bool),
    /// 配列のどの要素についても。3つ目は、要素の中の何番目の整数か
    Elem(usize, Vec<usize>, usize, bool, Src, i128),
    /// 配列の中の配列の長さ。関数をまたぐときだけ使う
    Inner(usize, Vec<usize>, usize, Src, i128),
}

impl Cand {
    /// `o` は、これから言えるので要らないか
    pub fn covers(&self, o: &Cand) -> bool {
        match (self, o) {
            (Cand::Step(x, a, n), Cand::Step(y, b, m)) => x == y && a == b && n != m && (n < m) == *a,
            (Cand::Bound(x, a, Src::Num(n), d), Cand::Bound(y, b, Src::Num(m), e)) => x == y && a == b && n + d != m + e && (n + d < m + e) == *a,
            (Cand::Bound(x, a, Src::Cell(s), d), Cand::Bound(y, b, Src::Cell(t), e)) => x == y && a == b && s == t && d != e && (d < e) == *a,
            _ => false,
        }
    }
}

/// `for` で回すもの。
pub struct Iter {
    /// 回数。終わりが決まっていなければ `None`
    pub len: Option<Lin>,
    kind: It,
    /// Map か Set の変数を回すなら、その場所
    map: Option<(usize, Vec<usize>)>,
}
enum It {
    Up(Lin),
    /// 終わりの手前から、下へ
    Down(Lin),
    Elem(Rc<Sh>),
    Pad(Rc<Sh>),
}
impl Iter {
    /// `0..` のように、終わりが無いとわかっているか
    pub fn endless(&self) -> bool {
        self.len.is_none() && matches!(self.kind, It::Up(_))
    }
    pub fn shape(&self) -> Sh {
        if let It::Elem(s) = &self.kind { (**s).clone() } else { Sh::Any(Ty::Never) }
    }
}

/// ループの中で書き換えられるもの
struct Head {
    mods: Rc<Mods>,
    cells: Vec<(Cell, Lin)>,
    invs: Vec<Cand>,
    shapes: Vec<((usize, Vec<usize>), Sh)>,
}

impl<'a> Cx<'a> {
    pub fn mods_of(&mut self, h: &'a H, parts: &[&'a H]) -> Rc<Mods> {
        if let Some(m) = self.mods.get(&(h as *const H)) {
            return m.clone();
        }
        let mut m = Mods::new();
        for b in parts {
            mods(self.p, self.eff, self.f, b, &mut m);
        }
        let m = Rc::new(m);
        self.mods.insert(h, m.clone());
        m
    }

    /// 順番に関係なく何回か動く式を、1回ぶんだけ調べる。結果の全部に言えることと、1つの結果を返す
    pub fn each(&mut self, st: &mut St, h: &'a H, parts: &[&'a H], f: &mut dyn FnMut(&mut Self, &mut St) -> V) -> (Option<Sh>, V) {
        let m = self.mods_of(h, parts);
        self.havoc(st, &m);
        let facts = self.facts(&st.env);
        let mark = self.at.def.len() as Atom;
        let mut s = st.clone();
        let v = f(self, &mut s);
        let mut sh = Sh::Bot;
        if !s.dead {
            self.store_with(&s, &mut sh, &v, &facts);
            outside(&mut sh, mark);
        }
        self.havoc(st, &m);
        (Some(sh), v)
    }
    pub fn iter(&mut self, v0: V) -> Iter {
        match v0.clone() {
            V::Range(a, None, _) => Iter { len: None, kind: It::Up(a), map: None },
            V::Range(a, Some(z), rev) => {
                let n = self.add(&z, &a, -1);
                Iter { len: Some(n), kind: if rev { It::Down(z) } else { It::Up(a) }, map: None }
            }
            V::Arr(n, s) => Iter { len: Some(n), kind: It::Elem(s), map: None },
            V::Pad(x) => Iter { len: None, kind: It::Pad(x.shape().cloned().unwrap_or_else(|| Rc::new(Sh::Any(Ty::Never)))), map: None },
            V::Any(t) | V::Map(t, ..) => {
                let e = match &t {
                    Ty::Map(k, v) => {
                        let sh = if let V::Map(_, _, s) = &v0 { (**s).clone() } else { Sh::Any((**v).clone()) };
                        Sh::Tup(vec![Sh::Any((**k).clone()), sh])
                    }
                    t => Sh::Any(Self::elem(t)),
                };
                Iter { len: Some(self.fresh_len()), kind: It::Elem(Rc::new(e)), map: None }
            }
            _ => Iter { len: Some(self.fresh_len()), kind: It::Elem(Rc::new(Sh::Any(Ty::Never))), map: None },
        }
    }
    fn item(&mut self, st: &mut St, it: &Iter, k: &Lin) -> V {
        match &it.kind {
            It::Up(a) => V::Int(self.add(a, k, 1)),
            It::Down(z) => {
                let x = self.add(z, k, -1);
                V::Int(self.plus(&x, -1))
            }
            It::Elem(s) | It::Pad(s) => self.one(st, s),
        }
    }
    /// どれか1つの要素。
    pub fn nth(&mut self, st: &mut St, it: &Iter) -> V {
        let k = self.fresh_len();
        if let Some(n) = &it.len {
            let f = self.lt(&k, n);
            st.assume(f);
        }
        self.item(st, it, &k)
    }

    pub fn cycle(&mut self, st: &mut St, h: &'a H) -> V {
        let mut its = vec![];
        let parts: Vec<&'a H> = match h {
            H::While(c, b, ..) | H::WhileBind(c, _, _, b, ..) => vec![c, b],
            H::For(v, _, b, _) => {
                for h in v {
                    let v = match h {
                        H::RefMut(p) => {
                            // `for &mut xs |x|` では、どの要素も変わりうる。長さは変わらない
                            let v = self.read(st, p);
                            if let Root::Slot(i, _) = p.root {
                                let m = Mods::from([(i, lead(p).0, How::Elems)]);
                                self.havoc(st, &m);
                            }
                            if let V::Arr(n, _) = v { V::Arr(n, Rc::new(Sh::Any(Ty::Never))) } else { UNKNOWN }
                        }
                        h => self.eval(st, h),
                    };
                    let mut it = self.iter(v);
                    if let H::Read(p) | H::RefMut(p) = h
                        && let Root::Slot(i, _) = p.root
                        && lead(p).1 == p.proj.len()
                    {
                        it.map = Some((i, lead(p).0));
                    }
                    its.push(it);
                }
                vec![b]
            }
            _ => unreachable!(),
        };
        if st.dead {
            return UNKNOWN;
        }
        let mods = self.mods_of(h, &parts);
        for (i, path, _) in mods.iter() {
            if st.env.contains_key(i) {
                self.cell(st, *i, path);
            }
        }
        let entry = st.clone();
        let mut head = self.guess(&entry, mods, h);

        let report = std::mem::replace(&mut self.report, false);
        let live = std::mem::replace(&mut self.live, false);
        loop {
            let (s, k) = self.head(&entry, &head, &its);
            let (backs, _) = self.once(&s, &k, h, &its);
            let mut changed = false;
            for b in backs.iter().filter(|b| !b.dead) {
                let next = self.plus(&k, 1);
                let old = head.invs.len();
                head.invs = self.keep(b, std::mem::take(&mut head.invs), &head.cells, &entry, &next);
                changed |= head.invs.len() != old;
                for ((i, path), sh) in &mut head.shapes {
                    let old = sh.clone();
                    match b.env.get(i).and_then(|v| at_path(v, path)?.shape()) {
                        Some(e) => self.join_sh(b, sh, e),
                        _ => lose(sh),
                    }
                    changed |= old != *sh;
                }
            }
            if !changed {
                break;
            }
        }
        let mut keep: HashSet<Cand> = head.invs.iter().cloned().collect();
        let names = self.sources(&entry, &head.mods);
        for ((i, path), sh) in &head.shapes {
            spec::nodes(&mut sh.clone(), &mut 0, &mut |k, n| {
                let Sh::Int { facts, .. } = n else { return };
                for (x, s, d) in &names {
                    for (up, _) in facts.iter().filter(|f| f.1 == *x) {
                        keep.insert(Cand::Elem(*i, path.clone(), k, *up, s.clone(), *d));
                    }
                }
            });
        }
        self.seen.insert(h, keep);
        (self.report, self.live) = (report, live);
        let (s, k) = self.head(&entry, &head, &its);
        let (_, exits) = self.once(&s, &k, h, &its);
        let mut base = s;
        base.env.retain(|k, _| entry.env.contains_key(k));
        let (s, v) = self.join(&base, exits);
        *st = s;
        v
    }

    /// 変わらない整数と長さ、数。1つずれたものも並べる
    fn sources(&mut self, st: &St, mods: &Mods) -> Vec<(Lin, Src, i128)> {
        let mut v: Vec<(Lin, Src)> = self.consts.iter().map(|n| (Lin::n(*n), Src::Num(*n))).collect();
        for (i, x) in &st.env {
            cells(x, Cell { slot: *i, path: vec![], len: false }, 1, &mut |c, l| {
                let moved = mods.iter().any(|(j, p, how)| {
                    let (a, z) = (p, &c.path);
                    j == i && a.iter().zip(z).all(|(a, z)| a == z) && !(*how == How::Elems && c.len && a == z)
                });
                if !moved {
                    if !c.len && let Some(l) = l.scale(2) {
                        v.push((l, Src::Twice(c.clone())));
                    }
                    v.push((l.clone(), Src::Cell(c)));
                }
            });
        }
        let mut out: Vec<(Lin, Src, i128)> = vec![];
        for (l, s) in v {
            let near: &[i128] = if let Src::Twice(_) = s { &[-1, 0] } else { &[-1, 0, 1] };
            for &d in near {
                if let Some(l) = l.add_mul(&Lin::n(1), d)
                    && !out.iter().any(|o| o.0 == l)
                {
                    out.push((l, s.clone(), d));
                }
            }
        }
        out.push((Lin { c: SMALL.1, t: vec![(CLOCK, SMALL.0)] }, Src::Clock, 1));
        out.push((Lin { c: -SMALL.1, t: vec![(CLOCK, -SMALL.0)] }, Src::Clock, -1));
        out
    }
    /// 候補を並べ、入る時点で成り立つものだけを残す。
    fn guess(&mut self, entry: &St, mods: Rc<Mods>, h: &'a H) -> Head {
        let (mut list, mut shapes) = (vec![], vec![]);
        for (i, path, how) in mods.iter() {
            let Some(v) = entry.env.get(i).and_then(|v| at_path(v, path)) else { continue };
            let at = Cell { slot: *i, path: path.clone(), len: false };
            if *how == How::All {
                cells(v, at.clone(), 2, &mut |c, l| list.push((c, l.clone())));
            } else if let (V::Arr(n, _), How::Len) = (v, how) {
                list.push((Cell { len: true, ..at.clone() }, n.clone()));
            }
            arrays(v, path.clone(), 2, &mut |p, s| {
                if !shapes.iter().any(|(k, _): &((usize, Vec<usize>), Sh)| k.0 == *i && k.1 == p) {
                    shapes.push(((*i, p), s.clone()));
                }
            });
        }
        list.sort_by(|a, b| (a.0.slot, &a.0.path, a.0.len).cmp(&(b.0.slot, &b.0.path, b.0.len)));
        list.dedup();
        let src = self.sources(entry, &mods);
        let old = self.seen.get(&(h as *const H)).cloned();
        let mut c = vec![];
        for (x, _) in &list {
            for (_, s, d) in &src {
                if *s == Src::Clock {
                    c.push(Cand::Bound(x.clone(), *d > 0, s.clone(), 0));
                } else {
                    c.extend([true, false].map(|up| Cand::Bound(x.clone(), up, s.clone(), *d)));
                }
            }
            c.extend([true, false].map(|up| Cand::Start(x.clone(), up)));
            // 1周に2回足すこともあるので、2倍も並べる
            for n in self.consts.iter().filter(|n| (1..BIG / 2).contains(*n)).flat_map(|n| [*n, 2 * n]) {
                c.extend([(true, n), (true, -n), (false, n), (false, -n)].map(|(up, n)| Cand::Step(x.clone(), up, n)));
            }
            for (y, _) in list.iter().filter(|y| y.0 != *x) {
                c.extend([0, 1].map(|d| Cand::Less(x.clone(), y.clone(), d)));
                c.extend([false, true].map(|same| Cand::Grow(x.clone(), y.clone(), same)));
            }
        }
        if let Some(o) = &old {
            c.retain(|c| o.contains(c));
        }
        let invs = self.keep(entry, c, &list, entry, &Lin::n(0));
        for ((i, path), sh) in &mut shapes {
            *sh = spread(sh);
            spec::nodes(sh, &mut 0, &mut |k, n| {
                let Sh::Int { .. } = n else { return };
                let f: Vec<Fact> = (src.iter())
                    .flat_map(|(l, s, d)| {
                        let ups = if *s == Src::Clock { vec![*d > 0] } else { vec![true, false] };
                        ups.into_iter().map(|up| ((up, l.clone()), Cand::Elem(*i, path.clone(), k, up, s.clone(), *d)))
                    })
                    .filter(|(_, c)| old.as_ref().is_none_or(|o| o.contains(c)))
                    .map(|x| x.0)
                    .collect();
                self.strengthen(entry, n, &f);
            });
        }
        Head { mods, cells: list, invs, shapes }
    }
    /// 今の条件から言えることを、候補の中から全部拾う。要素がまだ無ければ、全部成り立つ。
    fn strengthen(&mut self, st: &St, s: &mut Sh, all: &[Fact]) {
        match s {
            Sh::Int { bot: bot @ true, facts, .. } => {
                *facts = all.to_vec();
                *bot = false;
            }
            Sh::Int { ty, .. } => {
                let ty = *ty;
                let mut s2 = st.clone();
                let v = self.one(&mut s2, s);
                let mut more = Sh::Int { ty, bot: true, facts: vec![] };
                self.store_with(&s2, &mut more, &v, all);
                let (Sh::Int { facts, .. }, Sh::Int { facts: more, .. }) = (s, more) else { unreachable!() };
                for f in more {
                    if !facts.contains(&f) {
                        facts.push(f);
                    }
                }
            }
            _ => {}
        }
    }
    fn keep(&mut self, st: &St, c: Vec<Cand>, cells: &[(Cell, Lin)], entry: &St, k: &Lin) -> Vec<Cand> {
        let goals: Vec<F> = c.iter().map(|c| self.say(c, st, cells, entry, k).unwrap_or(F::False)).collect();
        let ok = self.prove_each(st, &goals);
        c.into_iter().zip(ok).filter(|x| x.1).map(|x| x.0).collect()
    }
    /// 候補の相手の値。
    pub fn source(&self, s: &Src, d: i128, up: bool, entry: &St, clock: &Lin) -> Option<Lin> {
        let l = match s {
            Src::Num(n) => Lin::n(*n),
            Src::Cell(c) => value(&entry.env, c)?,
            Src::Twice(c) => value(&entry.env, c)?.scale(2)?,
            Src::Clock => {
                let k = if up { 1 } else { -1 };
                return Lin::n(k * SMALL.1).add_mul(clock, k * SMALL.0);
            }
        };
        l.add_mul(&Lin::n(1), d)
    }
    /// 候補を、状態 `st` での式にする。`k` は、回った回数
    pub fn say(&mut self, c: &Cand, st: &St, cells: &[(Cell, Lin)], entry: &St, k: &Lin) -> Option<F> {
        let now = |c: &Cell| value(&st.env, c);
        let first = |c: &Cell| cells.iter().find(|x| x.0 == *c).map(|x| x.1.clone());
        let (up, x, y) = match c {
            Cand::Bound(x, up, s, d) => {
                (*up, now(x)?, self.source(s, *d, *up, entry, &st.clock)?)
            }
            Cand::Start(x, up) => (*up, now(x)?, first(x)?),
            Cand::Step(x, up, n) => (*up, now(x)?, first(x)?.add_mul(k, *n)?),
            Cand::Less(x, y, d) => (true, now(x)?, now(y)?.add_mul(&Lin::n(1), *d)?),
            Cand::Grow(x, y, same) => {
                let (a, b) = (now(x)?.add_mul(&first(x)?, -1)?, now(y)?.add_mul(&first(y)?, -1)?);
                if *same {
                    return Some(self.eq(&a, &b));
                }
                (true, a, b)
            }
            Cand::Elem(..) | Cand::Inner(..) => return None,
        };
        Some(if up { self.le(&x, &y) } else { self.le(&y, &x) })
    }
    /// 何周かした後の、ループの先頭の状態。
    fn head(&mut self, entry: &St, h: &Head, its: &[Iter]) -> (St, Lin) {
        let mut st = entry.clone();
        self.havoc(&mut st, &h.mods);
        for ((i, path), sh) in &h.shapes {
            if let Some(v) = st.env.get_mut(i)
                && let Some(s) = at_path_mut(v, path).and_then(V::shape_mut)
            {
                *s = Rc::new(sh.clone());
            }
        }
        let k = self.fresh_len();
        for c in h.invs.iter().filter(|c| !h.invs.iter().any(|d| d.covers(c))) {
            if let Some(f) = self.say(c, &st, &h.cells, entry, &k) {
                st.assume(f);
            }
        }
        // k 周できたのは、k 回とも続いたから
        for n in its.iter().filter_map(|i| i.len.as_ref()) {
            let f = F::or(vec![self.le(&k, &Lin::n(0)), self.le(&k, n)]);
            st.assume(f);
        }
        (st, k)
    }
    /// 1周して、先頭に戻る状態と、抜ける状態を返す。
    fn once(&mut self, head: &St, k: &Lin, h: &'a H, its: &[Iter]) -> (Vec<St>, Vec<(St, V)>) {
        let (mut st, mut exits) = (head.clone(), vec![]);
        let (H::While(.., id) | H::WhileBind(.., id) | H::For(.., id)) = h else { unreachable!() };
        let body = match h {
            H::While(c, body, els, _) => {
                let c = self.cond(&mut st, c);
                let mut out = st.clone();
                out.assume(c.not());
                let v = self.eval(&mut out, els);
                exits.push((out, v));
                st.assume(c);
                body
            }
            H::WhileBind(c, opt, p, body, els, _) => {
                let v = self.eval(&mut st, c);
                let mut out = st.clone();
                let c = self.pat_opt(&mut st, *opt, p, v);
                out.assume(c.not());
                let v = self.eval(&mut out, els);
                exits.push((out, v));
                st.assume(c);
                body
            }
            H::For(_, p, body, _) => {
                // 一番短いもので止まる
                let more: Vec<F> = its.iter().filter_map(|i| i.len.as_ref()).map(|n| self.lt(k, n)).collect();
                let more = if more.is_empty() && its.iter().any(|i| matches!(i.kind, It::Pad(_))) { self.flag() } else { F::and(more) };
                let mut out = st.clone();
                out.assume(more.not());
                exits.push((out, unit_v()));
                st.assume(more);
                let mut v: Vec<V> = its.iter().map(|i| self.item(&mut st, i, k)).collect();
                let mods = self.mods[&(h as *const H)].clone();
                for (i, x) in its.iter().zip(&v) {
                    // 回している間に消さなければ、今のキーは入っている
                    let Some((slot, path)) = &i.map else { continue };
                    if mods.iter().any(|m| m.0 == *slot && m.2 >= How::Len) {
                        continue;
                    }
                    if let Some(V::Map(t, keys, _)) = st.env.get_mut(slot).and_then(|v| at_path_mut(v, path)) {
                        let key = match (x, &*t) {
                            (V::Tup(x), Ty::Map(..)) => &x[0],
                            (x, _) => x,
                        };
                        Rc::make_mut(keys).extend(key_id(&H::Continue(0), key).map(|k| (k, F::True)));
                    }
                }
                let v = if v.len() == 1 { v.pop().unwrap() } else { V::Tup(Rc::new(v)) };
                self.pat(&mut st, p, v);
                body
            }
            _ => unreachable!(),
        };
        self.loops.push(Frame { id: *id, ..Frame::default() });
        self.eval(&mut st, body);
        let l = self.loops.pop().unwrap();
        let mut backs = l.cont;
        backs.push(st);
        exits.extend(l.brk);
        (backs, exits)
    }
}

/// 中の整数と配列の長さを、順に渡す。
pub fn cells(v: &V, at: Cell, deep: usize, f: &mut dyn FnMut(Cell, &Lin)) {
    match v {
        V::Int(l) => f(at, l),
        V::Arr(l, _) => f(Cell { len: true, ..at }, l),
        V::Tup(x) | V::Obj(_, x) if deep > 0 => {
            for (i, v) in x.iter().enumerate() {
                let mut at = at.clone();
                at.path.push(i);
                cells(v, at, deep - 1, f);
            }
        }
        _ => {}
    }
}
pub fn arrays(v: &V, path: Vec<usize>, deep: usize, f: &mut dyn FnMut(Vec<usize>, &Sh)) {
    match v {
        V::Arr(_, s) | V::Map(_, _, s) => f(path, s),
        V::Tup(x) | V::Obj(_, x) if deep > 0 => {
            for (i, v) in x.iter().enumerate() {
                let mut p = path.clone();
                p.push(i);
                arrays(v, p, deep - 1, f);
            }
        }
        _ => {}
    }
}
pub fn at_path<'v>(v: &'v V, path: &[usize]) -> Option<&'v V> {
    path.iter().try_fold(v, |v, i| if let V::Tup(f) | V::Obj(_, f) = v { f.get(*i) } else { None })
}
pub fn at_path_mut<'v>(v: &'v mut V, path: &[usize]) -> Option<&'v mut V> {
    path.iter().try_fold(v, |v, i| if let V::Tup(f) | V::Obj(_, f) = v { Rc::make_mut(f).get_mut(*i) } else { None })
}
pub fn value(env: &BTreeMap<usize, V>, c: &Cell) -> Option<Lin> {
    match (at_path(env.get(&c.slot)?, &c.path)?, c.len) {
        (V::Int(l), false) | (V::Arr(l, _), true) => Some(l.clone()),
        _ => None,
    }
}
/// 型しかわからない要素を、中の整数ごとに分ける。
pub fn spread(s: &Sh) -> Sh {
    match s {
        Sh::Any(t) => match strip(t) {
            Ty::Int(i) => Sh::Int { ty: *i, bot: false, facts: vec![] },
            Ty::Tup(v) => Sh::Tup(v.iter().map(|t| spread(&Sh::Any(t.clone()))).collect()),
            Ty::Opt(e) => Sh::Opt(Rc::new(spread(&Sh::Any((**e).clone())))),
            Ty::Arr(e) | Ty::Vec(e) | Ty::Deque(e) | Ty::Slice(e) => Sh::Arr(Len::Any, Rc::new(spread(&Sh::Any((**e).clone())))),
            _ => s.clone(),
        },
        Sh::Arr(n, e) => Sh::Arr(n.clone(), Rc::new(spread(e))),
        Sh::Opt(e) => Sh::Opt(Rc::new(spread(e))),
        Sh::Tup(v) => Sh::Tup(v.iter().map(spread).collect()),
        Sh::Obj(v) => Sh::Obj(v.iter().map(spread).collect()),
        s => s.clone(),
    }
}
/// `mark` より後に作った値は、その回だけのもの。全部の回に言えることだけを残す。
fn outside(s: &mut Sh, mark: Atom) {
    let old = |l: &Lin| l.t.iter().all(|t| t.0 < mark);
    match s {
        Sh::Int { facts, .. } => facts.retain(|f| old(&f.1)),
        Sh::Tup(v) | Sh::Obj(v) => v.iter_mut().for_each(|s| outside(s, mark)),
        Sh::Opt(e) => outside(Rc::make_mut(e), mark),
        Sh::Arr(n, e) => {
            if matches!(n, Len::Is(l) if !old(l)) {
                *n = Len::Any;
            }
            outside(Rc::make_mut(e), mark);
        }
        _ => {}
    }
}
