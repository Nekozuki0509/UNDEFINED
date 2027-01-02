//! 関数をまたぐ推論。引数と戻り値について、成り立つことを見つける。
//!
//! 1. どの呼び出しでも成り立つことを、引数の条件とする。候補を全部並べ、成り立たない呼び出しがあれば捨てる
//! 2. どこから戻っても成り立つことを、戻り値の条件とする。やり方は同じ
//! 3. 何も崩れなくなるまで、全部の関数を調べ直す
//! 4. それでも関数の中で示せない所は、足りない条件を呼ぶ側に求める。守れない呼び出しが、エラーの場所になる

use super::cycle::*;
use super::effect::*;
use super::solve::{F, *};
use super::*;
use crate::types::Ty;
use std::collections::BTreeMap;
use std::rc::Rc;

/// 戻り値を表す、特別な変数の番号
pub const RET: usize = usize::MAX;

#[derive(Default)]
pub struct Spec {
    /// どの呼び出しでも成り立つこと。まだ呼ばれていなければ `None`
    pub pre: Option<Vec<Cand>>,
    /// 戻ったときに成り立つこと。まだ一度も戻っていなければ `None`
    pub post: Option<Vec<Cand>>,
    /// 呼ぶ側に求めること
    pub req: Vec<Req>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Req {
    pub what: What,
    pub kind: Kind,
    /// 求めている関数と、その中の場所
    pub from: Origin,
}
#[derive(Clone, Debug, PartialEq)]
pub enum What {
    /// 式と、その中の値が引数のどれに当たるか
    Say(F, Vec<(Atom, Part)>, Option<String>),
    Cand(Cand, String),
}
#[derive(Clone, Debug, PartialEq)]
pub enum Part {
    Cell(Cell),
    Mul(Atom, Atom),
    Div(Lin, i128),
}

impl<'a> Cx<'a> {
    /// struct を `deep` 段まで開く。呼ぶ側と呼ばれる側で、同じ形にするため
    fn unfold(&mut self, st: &mut St, v: &mut V, deep: usize) {
        if deep == 0 {
            return;
        }
        self.open(st, v);
        if let V::Tup(f) | V::Obj(_, f) = v {
            Rc::make_mut(f).iter_mut().for_each(|v| self.unfold(st, v, deep - 1));
        }
    }
    /// 引数の値から、呼ばれる側の変数の並びを作る。
    fn frame(&mut self, st: &St, f: &FuncH, vals: Vec<V>) -> St {
        let mut s = st.clone();
        s.env.clear();
        s.read.clear();
        for (i, v) in vals.into_iter().enumerate() {
            let mut v = self.typed(v, &f.tys[i]);
            self.unfold(&mut s, &mut v, 2);
            s.env.insert(i, v);
        }
        s
    }
    /// 候補を全部並べる。`now` の中の値を、`from` の中の値と比べる
    pub fn all_cands(&self, now: &BTreeMap<usize, V>, from: &BTreeMap<usize, V>, same: bool) -> Vec<Cand> {
        let mut src: Vec<(Src, i128)> = vec![];
        for n in self.all_consts {
            for d in [-1, 0, 1] {
                let s = (Src::Num(n.saturating_add(d)), 0);
                if !src.contains(&s) {
                    src.push(s);
                }
            }
        }
        each_cell(from, &mut |c, _| {
            src.extend([-1, 0, 1].map(|d| (Src::Cell(c.clone()), d)));
            if !c.len {
                src.push((Src::Twice(c), 0));
            }
        });
        let mut out = vec![];
        each_cell(now, &mut |x, _| {
            for (s, d) in &src {
                if !(same && *s == Src::Cell(x.clone())) {
                    out.extend([true, false].map(|up| Cand::Bound(x.clone(), up, s.clone(), *d)));
                }
            }
            out.extend([true, false].map(|up| Cand::Bound(x.clone(), up, Src::Clock, 0)));
        });
        for (slot, v) in now {
            arrays(v, vec![], 2, &mut |p, sh| {
                nodes(&mut spread(sh), &mut 0, &mut |k, n| {
                    for (s, d) in &src {
                        match n {
                            Sh::Int { .. } => out.extend([true, false].map(|up| Cand::Elem(*slot, p.clone(), k, up, s.clone(), *d))),
                            _ => out.push(Cand::Inner(*slot, p.clone(), k, s.clone(), *d)),
                        }
                    }
                    if let Sh::Int { .. } = n {
                        out.extend([true, false].map(|up| Cand::Elem(*slot, p.clone(), k, up, Src::Clock, 0)));
                    }
                });
            });
        }
        out
    }
    /// 候補のうち、`now` で成り立つと示せるもの。
    pub fn sift(&mut self, now: &St, from: &St, c: Vec<Cand>) -> Vec<Cand> {
        let mut ok = vec![false; c.len()];
        let (mut at, mut goals) = (vec![], vec![]);
        let mut groups: BTreeMap<(usize, Vec<usize>), Vec<usize>> = BTreeMap::new();
        for (i, x) in c.iter().enumerate() {
            match x {
                Cand::Elem(s, p, ..) | Cand::Inner(s, p, ..) => groups.entry((*s, p.clone())).or_default().push(i),
                x => {
                    if let Some(f) = self.say(x, now, &[], from, &Lin::n(0)) {
                        at.push(i);
                        goals.push(f);
                    }
                }
            }
        }
        for (i, r) in at.into_iter().zip(self.prove_each(now, &goals)) {
            ok[i] = r;
        }
        for ((slot, path), ids) in groups {
            let Some(sh) = now.env.get(&slot).and_then(|v| at_path(v, &path)?.shape()) else { continue };
            nodes(&mut spread(sh), &mut 0, &mut |k, n| {
                let mine: Vec<usize> = ids.iter().copied().filter(|i| matches!(&c[*i], Cand::Elem(_, _, j, ..) | Cand::Inner(_, _, j, ..) if *j == k)).collect();
                match n {
                    // 要素が無ければ、何でも成り立つ
                    Sh::Int { bot: true, .. } | Sh::Arr(Len::Bot, _) => mine.iter().for_each(|i| ok[*i] = true),
                    Sh::Int { .. } => {
                        let mut s = now.clone();
                        let V::Int(x) = self.one(&mut s, n) else { return };
                        let goals: Vec<F> = (mine.iter())
                            .map(|i| match &c[*i] {
                                Cand::Elem(_, _, _, up, src, d) => match self.source(src, *d, *up, from, &now.clock) {
                                    Some(l) if *up => self.le(&x, &l),
                                    Some(l) => self.le(&l, &x),
                                    None => F::False,
                                },
                                _ => F::False,
                            })
                            .collect();
                        for (i, r) in mine.iter().zip(self.prove_each(&s, &goals)) {
                            ok[*i] = r;
                        }
                    }
                    Sh::Arr(Len::Is(m), _) => {
                        let goals: Vec<F> = (mine.iter())
                            .map(|i| match &c[*i] {
                                Cand::Inner(_, _, _, src, d) => self.source(src, *d, true, from, &now.clock).map_or(F::False, |l| self.eq(m, &l)),
                                _ => F::False,
                            })
                            .collect();
                        for (i, r) in mine.iter().zip(self.prove_each(now, &goals)) {
                            ok[*i] = r;
                        }
                    }
                    _ => {}
                }
            });
        }
        c.into_iter().zip(ok).filter(|x| x.1).map(|x| x.0).collect()
    }
    /// 条件を仮定する。
    pub fn grant(&mut self, now: &mut St, from: &St, c: &[Cand]) {
        for x in c.iter().filter(|x| !c.iter().any(|y| y.covers(x))) {
            match x {
                Cand::Elem(slot, path, k, up, src, d) => {
                    // 回数との比較は、そのときの回数で読み替えられる形のまま持つ
                    let l = match src {
                        Src::Clock => self.source(src, *d, *up, from, &Lin::atom(CLOCK)),
                        src => self.source(src, *d, *up, from, &now.clock),
                    };
                    self.node(now, *slot, path, *k, &mut |n| {
                        if let (Sh::Int { bot, facts, .. }, Some(l)) = (n, &l)
                            && !*bot
                        {
                            facts.push((*up, l.clone()));
                        }
                    });
                }
                Cand::Inner(slot, path, k, src, d) => {
                    let l = self.source(src, *d, true, from, &now.clock);
                    self.node(now, *slot, path, *k, &mut |n| {
                        if let (Sh::Arr(n @ Len::Any, _), Some(l)) = (n, &l) {
                            *n = Len::Is(l.clone());
                        }
                    });
                }
                x => {
                    if let Some(f) = self.say(x, now, &[], from, &Lin::n(0)) {
                        now.assume(f);
                    }
                }
            }
        }
    }
    fn node(&mut self, st: &mut St, slot: usize, path: &[usize], k: usize, f: &mut dyn FnMut(&mut Sh)) {
        if let Some(sh) = st.env.get_mut(&slot).and_then(|v| at_path_mut(v, path)?.shape_mut()) {
            let mut s = spread(sh);
            nodes(&mut s, &mut 0, &mut |i, n| {
                if i == k {
                    f(n);
                }
            });
            *sh = Rc::new(s);
        }
    }

    // ---- 呼ばれる側 ----
    /// 関数に入った時点の状態。
    pub fn enter(&mut self, extra: &[Cand]) -> St {
        let clock = self.at.free(Some(0), Some(MAX_STEPS));
        let base = St::new(Lin::atom(clock));
        let vals = (0..self.f.params).map(|i| self.fresh(&self.f.tys[i].clone())).collect();
        let mut st = self.frame(&base, self.f, vals);
        let from = st.clone();
        let spec = &self.specs[self.id];
        let pre = if self.alone { vec![] } else { spec.borrow().pre.clone().unwrap_or_default() };
        let req = if self.alone && self.marks.is_some() { vec![] } else { spec.borrow().req.clone() };
        self.grant(&mut st, &from, &pre);
        self.grant(&mut st, &from, extra);
        for r in &req {
            match &r.what {
                What::Say(..) => {
                    let f = self.fill(&r.what, &from).unwrap_or(F::True);
                    st.assume(f);
                }
                What::Cand(c, _) => self.grant(&mut st, &from, std::slice::from_ref(c)),
            }
        }
        self.entry = Some(from);
        self.start = st.known.clone();
        st
    }
    /// 関数から戻る所。
    pub fn leave(&mut self, st: &St, v: V) {
        if st.dead || !self.live || self.inside > 0 {
            return;
        }
        let from = self.entry.clone().unwrap();
        let mut now = st.clone();
        now.env.retain(|i, _| *i < self.f.params && matches!(self.f.tys[*i], Ty::Mut(_)));
        let mut v = self.typed(v, &self.f.ret.clone());
        self.unfold(&mut now, &mut v, 2);
        now.env.insert(RET, v);
        let old = self.specs[self.id].borrow().post.clone();
        let c = old.clone().unwrap_or_else(|| self.all_cands(&now.env, &from.env, false));
        let new = self.sift(&now, &from, c);
        if old.is_none_or(|o| o.len() != new.len()) {
            self.specs[self.id].borrow_mut().post = Some(new);
        }
    }

    // ---- 呼ぶ側 ----
    /// 呼び出しの前に、引数の条件を確かめる。呼ばれる側から見た、引数の並びを返す
    pub fn before(&mut self, st: &mut St, f: usize, vals: &[V], span: Span) -> St {
        let func: &'a FuncH = &self.p.funcs[f];
        let call = self.frame(st, func, vals.to_vec());
        // 開いた struct について言えることは、呼ぶ側でも使う
        st.known = call.known.clone();
        st.dead |= call.dead;
        if self.live && !self.report && !st.dead {
            let old = self.specs[f].borrow().pre.clone();
            if old.as_ref().is_none_or(|o| !o.is_empty()) {
                let c = old.clone().unwrap_or_else(|| self.all_cands(&call.env, &call.env, true));
                let new = self.sift(&call, &call, c);
                if old.is_none_or(|o| o.len() != new.len()) {
                            self.specs[f].borrow_mut().pre = Some(new);
                }
            }
        }
        let reqs = self.specs[f].borrow().req.clone();
        for r in reqs {
            let (goal, text) = match &r.what {
                What::Say(_, _, text) => (self.fill(&r.what, &call).unwrap_or_else(|| self.flag()), text.clone()),
                What::Cand(c, text) => {
                    let ok = !self.sift(&call, &call, vec![c.clone()]).is_empty();
                    (if ok { F::True } else { self.flag() }, Some(text.clone()))
                }
            };
            self.check_for(st, r.kind, span, goal, Some((&r.from, text)));
        }
        call
    }
    /// 呼び出しの後に、戻り値などの条件を仮定する。`outs` は、書き換えられる引数の番号と場所
    pub fn after(&mut self, st: &mut St, f: usize, call: &St, ret: V, outs: &[(usize, usize, Vec<usize>)]) -> V {
        let Some(post) = self.specs[f].borrow().post.clone() else {
            // まだ一度も戻っていない
            st.dead = true;
            return UNKNOWN;
        };
        let mut now = st.clone();
        now.env.clear();
        for (k, slot, path) in outs {
            let mut v = self.cell(st, *slot, path);
            self.unfold(&mut now, &mut v, 2);
            now.env.insert(*k, v);
        }
        let mut ret = ret;
        self.unfold(&mut now, &mut ret, 2);
        now.env.insert(RET, ret);
        self.grant(&mut now, call, &post);
        st.known = now.known;
        st.dead |= now.dead;
        for (k, slot, path) in outs {
            if let Some(V::Leak(_)) = st.env.get(slot) {
                continue;
            }
            if let (Some(v), Some(x)) = (now.env.remove(k), st.env.get_mut(slot).and_then(|v| at_path_mut(v, path))) {
                *x = v;
            }
        }
        now.env.remove(&RET).unwrap_or(UNKNOWN)
    }

    // ---- 呼ぶ側に求めること ----
    /// 示せなかった条件が、引数だけで書けるなら、呼ぶ側に求める形にする。
    pub fn lift(&self, st: &St, goal: &F) -> Option<What> {
        let entry = self.entry.as_ref()?;
        let mut cells: HashMap<Atom, Part> = HashMap::new();
        each_cell(&entry.env, &mut |c, l| {
            if let ([(a, 1)], 0) = (&l.t[..], l.c) {
                cells.entry(*a).or_insert(Part::Cell(c));
            }
        });
        let mut parts: Vec<(Atom, Part)> = vec![];
        if !self.parts(goal, &cells, &mut parts) {
            return None;
        }
        // そこへ来るための条件も、引数だけで書けるものは付ける
        let mut v = vec![goal.clone()];
        for g in st.known.since(&self.start) {
            let n = parts.len();
            if self.parts(&g, &cells, &mut parts) && v.len() < 8 {
                v.insert(0, g.not());
            } else {
                parts.truncate(n);
            }
        }
        Some(What::Say(F::or(v), parts, self.show(st, goal).map(|s| format!("{s} ({} の引数)", self.f.name))))
    }
    fn parts(&self, f: &F, cells: &HashMap<Atom, Part>, out: &mut Vec<(Atom, Part)>) -> bool {
        let mut todo = std::collections::BTreeSet::new();
        f.atoms(&mut todo);
        let mut todo: Vec<Atom> = todo.into_iter().collect();
        let mut add = vec![];
        while let Some(a) = todo.pop() {
            if out.iter().chain(&add).any(|x: &(Atom, Part)| x.0 == a) {
                continue;
            }
            let p = match (cells.get(&a), &self.at.def[a as usize]) {
                (Some(p), _) => p.clone(),
                (_, Def::Mul(x, y)) => {
                    todo.extend([*x, *y]);
                    Part::Mul(*x, *y)
                }
                (_, Def::Div(l, k)) => {
                    todo.extend(l.t.iter().map(|t| t.0));
                    Part::Div(l.clone(), *k)
                }
                _ => return false,
            };
            add.push((a, p));
        }
        out.extend(add);
        true
    }
    /// 求められた条件を、実際の引数で書いた式にする。
    fn fill(&mut self, w: &What, call: &St) -> Option<F> {
        let What::Say(f, parts, _) = w else { return None };
        fn get(c: &mut Cx, a: Atom, parts: &[(Atom, Part)], call: &St) -> Option<Lin> {
            match &parts.iter().find(|p| p.0 == a)?.1 {
                Part::Cell(x) => value(&call.env, x),
                Part::Mul(x, y) => {
                    let (x, y) = (get(c, *x, parts, call)?, get(c, *y, parts, call)?);
                    Some(c.mul(&x, &y))
                }
                Part::Div(l, k) => {
                    let l = lin(c, l, parts, call)?;
                    Some(c.split(&l, *k, true))
                }
            }
        }
        fn lin(c: &mut Cx, l: &Lin, parts: &[(Atom, Part)], call: &St) -> Option<Lin> {
            l.t.iter().try_fold(Lin::n(l.c), |s, (a, k)| s.add_mul(&get(c, *a, parts, call)?, *k))
        }
        fn go(c: &mut Cx, f: &F, parts: &[(Atom, Part)], call: &St) -> Option<F> {
            Some(match f {
                F::Le(l) => {
                    let l = lin(c, l, parts, call)?;
                    c.le(&l, &Lin::n(0))
                }
                F::And(v) => F::and(v.iter().map(|f| go(c, f, parts, call)).collect::<Option<_>>()?),
                F::Or(v) => F::or(v.iter().map(|f| go(c, f, parts, call)).collect::<Option<_>>()?),
                f => f.clone(),
            })
        }
        go(self, f, parts, call)
    }
    /// 呼ぶ側に求める条件として、試してみるもの。弱くて自然なものが先
    pub fn wishes(&mut self) -> Vec<(Cand, String)> {
        let st = self.enter(&[]);
        let pre = self.specs[self.id].borrow().pre.clone().unwrap_or_default();
        let mut c: Vec<Cand> = self.all_cands(&st.env, &st.env, true).into_iter().filter(|c| !pre.contains(c)).collect();
        // 上限は、ほかの引数との比較だけ。下限は 0 と 1 も。長さが何か以下、という条件は不自然なので求めない
        c.retain(|c| match c {
            Cand::Bound(Cell { len: true, .. }, true, ..) | Cand::Bound(_, false, Src::Cell(Cell { len: true, .. }), _) => false,
            Cand::Bound(_, up, s, _) | Cand::Elem(_, _, _, up, s, _) => matches!(s, Src::Cell(_) | Src::Twice(_)) || !*up && matches!(s, Src::Num(0 | 1)),
            Cand::Inner(_, _, _, s, _) => matches!(s, Src::Cell(c) if !c.len),
            _ => false,
        });
        c.sort_by_key(|c| match c {
            // 長さとの比較が一番自然。同じ相手なら、弱いものから
            Cand::Elem(_, _, _, true, Src::Cell(Cell { len: true, .. }), d) | Cand::Bound(_, true, Src::Cell(Cell { len: true, .. }), d) => (0, -d),
            Cand::Bound(_, up, s, d) | Cand::Elem(_, _, _, up, s, d) => (if let Src::Num(n) = s { 2 + n } else { 1 }, if *up { -d } else { *d }),
            _ => (1, 2),
        });
        c.retain(|c| {
            // 今わかっていることと両立しないものは、何でも示せてしまう
            let (mut s, from) = (st.clone(), self.entry.clone().unwrap());
            self.grant(&mut s, &from, std::slice::from_ref(c));
            !s.dead && !self.prove(&s, &F::False)
        });
        c.into_iter().map(|c| (c.clone(), format!("{} ({} の引数)", self.describe(&c), self.f.name))).collect()
    }
    fn field_name(&self, t: &Ty, i: usize) -> String {
        match strip(t) {
            Ty::Adt(k, _) | Ty::Dyn(k, _) => self.p.adts[*k].names.get(i).cloned().unwrap_or(i.to_string()),
            _ => i.to_string(),
        }
    }
    fn describe(&self, c: &Cand) -> String {
        let name = |c: &Cell| {
            let mut s = self.f.names[c.slot].clone();
            let mut t = self.f.tys[c.slot].clone();
            for i in &c.path {
                let n = self.field_name(&t, *i);
                s += &format!(".{n}");
                t = self.field_ty(&t, *i);
            }
            s + if c.len { ".len" } else { "" }
        };
        let src = |s: &Src, d: i128| match s {
            Src::Num(n) => (n + d).to_string(),
            Src::Cell(c) if d == 0 => name(c),
            Src::Cell(c) => format!("{} {} {}", name(c), if d < 0 { "-" } else { "+" }, d.abs()),
            Src::Twice(c) => format!("{} * 2", name(c)),
            Src::Clock => "?".into(),
        };
        let op = |up: bool| if up { "<=" } else { ">=" };
        // x <= y - 1 は x < y と書く
        let side = |up: bool, s: &Src, d: i128| match (s, up, d) {
            (Src::Cell(c), true, -1) => format!("< {}", name(c)),
            (Src::Cell(c), false, 1) => format!("> {}", name(c)),
            _ => format!("{} {}", op(up), src(s, d)),
        };
        match c {
            Cand::Bound(x, up, s, d) => format!("{} {}", name(x), side(*up, s, *d)),
            Cand::Elem(slot, path, _, up, s, d) => format!("{} のどの要素も {}", name(&Cell { slot: *slot, path: path.clone(), len: false }), side(*up, s, *d)),
            Cand::Inner(slot, path, _, s, d) => format!("{} の中の配列の長さが {}", name(&Cell { slot: *slot, path: path.clone(), len: false }), src(s, *d)),
            _ => String::new(),
        }
    }
}

/// 全部の変数の、整数と配列の長さ
fn each_cell(env: &BTreeMap<usize, V>, f: &mut dyn FnMut(Cell, &Lin)) {
    for (i, v) in env {
        cells(v, Cell { slot: *i, path: vec![], len: false }, 2, f);
    }
}
/// 要素の中の整数と、入れ子の配列に、順に番号を付けて渡す。
pub fn nodes(s: &mut Sh, k: &mut usize, f: &mut dyn FnMut(usize, &mut Sh)) {
    if let Sh::Int { .. } | Sh::Arr(..) = s {
        f(*k, s);
        *k += 1;
    }
    match s {
        Sh::Tup(v) | Sh::Obj(v) => v.iter_mut().for_each(|s| nodes(s, k, f)),
        Sh::Arr(_, e) | Sh::Opt(e) => nodes(Rc::make_mut(e), k, f),
        _ => {}
    }
}

/// この関数から呼ばれるかもしれない関数
pub fn callees(p: &Program, h: &H, values: &[usize]) -> Vec<usize> {
    fn walk(p: &Program, h: &H, values: &[usize], out: &mut Vec<usize>) {
        if let H::CallV(..) = h {
            out.extend(values);
        }
        out.extend(targets(p, h).unwrap_or_default());
        if let H::Lambda(k) = h {
            walk(p, &p.lambdas[*k].body, values, out);
        }
        h.kids(&mut |h| walk(p, h, values, out));
    }
    let mut out = vec![];
    walk(p, h, values, &mut out);
    out.sort();
    out.dedup();
    out
}
/// 値として渡される関数。変数に入った関数を呼ぶ所から、呼ばれるかもしれない
pub fn escaped(p: &Program) -> Vec<usize> {
    fn walk(p: &Program, h: &H, out: &mut Vec<usize>) {
        if let H::FnVal(k) = h {
            out.push(p.calls[*k].0);
        }
        h.kids(&mut |h| walk(p, h, out));
    }
    let mut out = vec![];
    p.funcs.iter().for_each(|f| walk(p, &f.body, &mut out));
    p.lambdas.iter().for_each(|l| walk(p, &l.body, &mut out));
    out
}
/// 変数に入った関数を呼ぶとき、動くかもしれない関数。型が同じものだけ
pub fn by_value(p: &Program, values: &[usize], t: &Ty) -> Vec<usize> {
    let fits = |f: &FuncH| match strip(t) {
        Ty::Fn(ps, r, _) => f.ret == **r && f.tys.len() >= ps.len() && f.tys.iter().zip(ps.iter()).all(|(a, b)| a == b) && f.tys[ps.len()..f.params.max(ps.len())].iter().all(|t| matches!(t, Ty::Int(_))),
        _ => true,
    };
    values.iter().copied().filter(|f| fits(&p.funcs[*f])).collect()
}
/// 書き換えられる引数のうち、後の値を追えるもの
pub fn outs(hit: &[(&H, usize)], tys: &[Ty]) -> Vec<(usize, usize, Vec<usize>)> {
    (hit.iter())
        .filter_map(|(a, k)| {
            let (i, proj) = borrowed(a, tys)?;
            let f: Vec<usize> = proj.iter().map_while(|x| if let Proj::Field(i) = x { Some(*i) } else { None }).collect();
            (f.len() == proj.len()).then_some((*k, i, f))
        })
        .collect()
}
