//! struct のフィールドについて、いつも成り立つこと。`parent` のどの要素も `parent.len` より小さい、など。
//!
//! 候補を全部並べておき、値を作る所と、フィールドを書き換える所で、崩れたものを捨てる。
//! 1回の書き換えごとに確かめるので、残ったものは、どの値をいつ見ても成り立つ。
//! 2つのフィールドを続けて書き換えて初めて揃うようなことは、途中で崩れるので残らない。

use super::cycle::*;
use super::effect::*;
use super::value::*;
use super::*;
use crate::types::Ty;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};
use std::rc::Rc;

/// 型の引数ごとの、残っている候補。まだ1つも作られていなければ `None`
#[derive(Default)]
pub struct Invs {
    all: RefCell<Vec<(Ty, Option<Vec<Cand>>)>>,
    /// `&mut` で借りられて、書き換える所を追えないフィールド。struct の番号と、フィールドの番号
    leaks: HashSet<(usize, usize)>,
}
impl Invs {
    pub fn new(p: &Program) -> Invs {
        Invs { all: RefCell::default(), leaks: leaks(p) }
    }
    /// 残っている候補の数。減るだけなので、同じなら中身も同じ
    pub fn sizes(&self) -> Vec<Option<usize>> {
        self.all.borrow().iter().map(|x| x.1.as_ref().map(Vec::len)).collect()
    }
    /// あきらめて、何も成り立たないことにする
    pub fn clear(&self) {
        self.all.borrow_mut().iter_mut().for_each(|x| x.1 = Some(vec![]));
    }
}

/// 値の置き場所と、型の引数の数の置き場所
const VALUE: usize = 0;
const NUMS: usize = 1;

/// 候補に出てくる、値の中のフィールド
fn touches(c: &Cand, k: usize) -> bool {
    let cell = |c: &Cell| c.slot == VALUE && c.path.first() == Some(&k);
    let src = |s: &Src| matches!(s, Src::Cell(c) | Src::Twice(c) if cell(c));
    match c {
        Cand::Bound(x, _, s, _) => cell(x) || src(s),
        Cand::Elem(slot, p, _, _, s, _) | Cand::Inner(slot, p, _, s, _) => (*slot == VALUE && p.first() == Some(&k)) || src(s),
        _ => true,
    }
}

/// 調べる struct 1つぶん。継承していれば、自分で宣言したフィールドだけを受け持つ
struct Own {
    /// 型の引数に使った変数の違いを除いた型
    key: Ty,
    adt: usize,
    fields: std::ops::Range<usize>,
    /// 型の引数の数も使ってよいか
    nums: bool,
}

impl<'a> Cx<'a> {
    /// この型の値が守るもの。自分の分と、親の分
    fn owns(&self, t: &Ty) -> Vec<Own> {
        let (Ty::Adt(i, a) | Ty::Dyn(i, a)) = strip(t) else { return vec![] };
        let (mut i, mut a) = (*i, a.to_vec());
        let mut out = vec![];
        loop {
            let l = &self.p.adts[i];
            if !l.plain {
                return out;
            }
            let first = l.parent.as_ref().map_or(0, |p| self.p.adts[p.0].fields.len());
            out.push(Own { key: renumber(&Ty::Adt(i, Rc::new(a.clone()))), adt: i, fields: first..l.fields.len(), nums: l.parent.is_none() && !l.has_kids });
            let Some((p, pa)) = &l.parent else { return out };
            (i, a) = (*p, pa.iter().map(|t| t.subst(&a)).collect());
        }
    }
    /// `o` が受け持つフィールドと、数だけでできている候補か
    fn mine(&self, o: &Own, c: &Cand) -> bool {
        let n = match c {
            Cand::Elem(..) | Cand::Inner(..) | Cand::Bound(..) => self.p.adts.iter().map(|a| a.fields.len()).max().unwrap_or(0) + 1,
            _ => return false,
        };
        let leaked = |k: usize| self.invs.leaks.iter().any(|(j, f)| *f == k && self.is_under(*j, o.adt));
        (0..n).filter(|k| touches(c, *k)).all(|k| o.fields.contains(&k) && !leaked(k))
    }
    /// `i` は `p` か、その子か
    fn is_under(&self, i: usize, p: usize) -> bool {
        let mut at = Some(i);
        while let Some(i) = at {
            if i == p {
                return true;
            }
            at = self.p.adts[i].parent.as_ref().map(|p| p.0);
        }
        false
    }
    fn frame_of(&self, st: &St, v: &V, o: &Own) -> St {
        let mut s = st.clone();
        s.env = BTreeMap::from([(VALUE, v.clone())]);
        if let V::Obj(_, f) = v
            && let (Some(V::Nums(n)), true) = (f.last(), o.nums)
        {
            s.env.insert(NUMS, V::Tup(Rc::new(n.iter().cloned().map(V::Int).collect())));
        }
        s.read.clear();
        s
    }
    /// 開いた struct の値に、いつも成り立つことを足す。`only` があれば、そのフィールドに関わることだけ
    pub fn know(&mut self, st: &mut St, v: &mut V, t: &Ty, only: Option<usize>) {
        if self.mute || (self.alone && self.marks.is_some()) {
            return;
        }
        for o in self.owns(t) {
            if only.is_some_and(|k| !o.fields.contains(&k)) {
                continue;
            }
            let old = self.invs.all.borrow().iter().find(|x| x.0 == o.key).map(|x| x.1.clone());
            let Some(Some(mut c)) = old else {
                // まだ作られていないので、ここに値が来ることは無い
                if old.is_none() {
                    self.invs.all.borrow_mut().push((o.key, None));
                }
                st.dead = true;
                return;
            };
            if let Some(k) = only {
                c.retain(|c| touches(c, k));
            }
            if c.is_empty() {
                continue;
            }
            let mut now = self.frame_of(st, v, &o);
            let from = now.clone();
            self.grant(&mut now, &from, &c);
            st.known = now.known;
            st.dead |= now.dead;
            if let Some(x) = now.env.remove(&VALUE) {
                *v = x;
            }
        }
    }
    /// 作ったか、書き換えた後の値で、崩れた候補を捨てる。
    pub fn hold(&mut self, st: &St, v: &V, t: &Ty) {
        if !self.live || self.report || st.dead {
            return;
        }
        // まだ空の配列でも、要素の型がわかるようにする
        let mut v = v.clone();
        if let V::Obj(_, f) = &mut v {
            for (k, x) in Rc::make_mut(f).iter_mut().enumerate().filter(|x| !matches!(x.1, V::Nums(_))) {
                *x = self.typed(x.clone(), &self.field_ty(t, k));
            }
        }
        for o in self.owns(t) {
            let old = self.invs.all.borrow().iter().find(|x| x.0 == o.key).and_then(|x| x.1.clone());
            if old.as_ref().is_some_and(Vec::is_empty) {
                continue;
            }
            let now = self.frame_of(st, &v, &o);
            let c = old.clone().unwrap_or_else(|| {
                let mut c = self.all_cands(&now.env, &now.env, true);
                c.retain(|c| self.mine(&o, c));
                c
            });
            let new = self.sift(&now, &now, c);
            if old.is_none_or(|o| o.len() != new.len()) {
                let mut all = self.invs.all.borrow_mut();
                match all.iter_mut().find(|x| x.0 == o.key) {
                    Some(x) => x.1 = Some(new),
                    None => all.push((o.key, Some(new))),
                }
            }
        }
    }
    /// 関数に `&mut` で渡した場所の、外側の struct を確かめる。残ったことは、もう一度足す
    pub fn hold_along(&mut self, st: &mut St, slot: usize, proj: &[Proj]) {
        let mut t = self.f.tys[slot].clone();
        let mut v = st.env.get(&slot).cloned();
        let mut path = vec![];
        for x in proj {
            let Proj::Field(k) = x else {
                // 要素の中は、1つずつは追っていない
                (t, v) = (Self::elem(&t), None);
                continue;
            };
            match &mut v {
                Some(x @ V::Obj(..)) => {
                    self.hold(st, x, &t);
                    self.know(st, x, &t, Some(*k));
                    if let Some(at) = st.env.get_mut(&slot).and_then(|v| at_path_mut(v, &path)) {
                        *at = x.clone();
                    }
                }
                _ => self.breach(st, &t, *k),
            }
            path.push(*k);
            v = v.and_then(|v| at_path(&v, &[*k]).cloned());
            t = self.field_ty(&t, *k);
        }
    }
    /// フィールド `k` が何に変わったかわからない
    fn breach(&mut self, st: &St, t: &Ty, k: usize) {
        if !self.live || self.report || st.dead {
            return;
        }
        for o in self.owns(t) {
            if let Some((_, Some(c))) = self.invs.all.borrow_mut().iter_mut().find(|x| x.0 == o.key) {
                c.retain(|c| !touches(c, k));
            }
        }
    }
}

/// `Dsu<n>` の n を、どの変数でも同じ形にする
fn renumber(t: &Ty) -> Ty {
    fn go(t: &Ty, seen: &mut Vec<usize>) -> Ty {
        if let Ty::Rt(i) = t {
            let k = seen.iter().position(|x| x == i).unwrap_or_else(|| {
                seen.push(*i);
                seen.len() - 1
            });
            return Ty::Rt(k);
        }
        t.map(&mut |t| go(t, seen))
    }
    go(t, &mut vec![])
}

/// 関数に直接渡す以外で `&mut` を作っているフィールド。どこで書き換わるかを追えない
fn leaks(p: &Program) -> HashSet<(usize, usize)> {
    fn obj(p: &Program, tys: &[Ty], q: &PatH, out: &mut HashSet<(usize, usize)>) {
        let mut slots = vec![];
        q.slots(&mut slots);
        if !slots.iter().any(|i| matches!(tys[*i], Ty::Mut(_))) {
            return;
        }
        // `&mut` の値の中から取り出している
        match q {
            PatH::Obj(ids, v) => {
                for (i, a) in p.adts.iter().enumerate().filter(|a| !a.1.is_enum && ids.contains(&a.1.con)) {
                    out.extend((0..a.fields.len()).map(|k| (i, k)));
                }
                v.iter().for_each(|x| obj(p, tys, &x.1, out));
            }
            PatH::Tup(v) | PatH::Or(v) | PatH::And(v) => v.iter().for_each(|q| obj(p, tys, q, out)),
            PatH::Some(q) | PatH::Is(_, q) => obj(p, tys, q, out),
            PatH::Row(a, m, z) => a.iter().chain(m.iter().map(|m| &**m)).chain(z).for_each(|q| obj(p, tys, q, out)),
            _ => {}
        }
    }
    fn cross(p: &Program, tys: &[Ty], at: &Place, out: &mut HashSet<(usize, usize)>) {
        let Root::Slot(i, _) = at.root else { return };
        let mut t = tys[i].clone();
        for x in &at.proj {
            t = match (x, strip(&t)) {
                (Proj::Field(k), Ty::Adt(i, a) | Ty::Dyn(i, a)) => {
                    out.insert((*i, *k));
                    p.adts[*i].fields.get(*k).map_or(Ty::Never, |t| t.subst(a))
                }
                (Proj::Field(k), Ty::Tup(v)) => v.get(*k).cloned().unwrap_or(Ty::Never),
                (Proj::Field(_), _) => Ty::Never,
                (_, t) => Cx::elem(t),
            };
        }
    }
    fn walk(p: &Program, f: &FuncH, h: &H, out: &mut HashSet<(usize, usize)>) {
        h.pats().iter().for_each(|q| obj(p, &f.tys, q, out));
        let mut skip: Vec<*const H> = vec![];
        match h {
            H::Call(_, v, _) | H::Virt(_, v, _) | H::CallV(_, v, _) => {
                let (pre, v) = unpack(v, &f.names);
                skip.extend(v.into_iter().filter(|a| borrowed(a, &f.tys).is_some()).map(|a| a as *const H));
                skip.extend(pre.iter().filter_map(|b| alias(b, &f.names)).map(|a| a.1 as *const H));
            }
            H::Bind(..) => skip.extend(alias(h, &f.names).map(|a| a.1 as *const H)),
            H::Lambda(k) => walk(p, f, &p.lambdas[*k].body, out),
            _ => {}
        }
        h.kids(&mut |k| {
            if let (H::RefMut(at), false) = (k, skip.contains(&(k as *const H))) {
                cross(p, &f.tys, at, out);
            }
            walk(p, f, k, out);
        });
    }
    let mut out = HashSet::new();
    p.funcs.iter().for_each(|f| walk(p, f, &f.body, &mut out));
    out
}
