//! 式を記号のまま計算する。`run` の `eval` と同じ順に並べてある。

use crate::builtin::X;
use super::effect::*;
use super::solve::{F, *};
use super::*;
use crate::run::Value;
use crate::types::{IntTy, Ty};
use std::rc::Rc;

const SHIFT: i128 = 126;

impl<'a> Cx<'a> {
    pub fn eval(&mut self, st: &mut St, h: &'a H) -> V {
        if st.dead {
            return UNKNOWN;
        }
        match h {
            H::Const(v) => constant(v),
            H::Read(p) => self.read(st, p),
            H::Take(i, ..) => self.slot(st, *i),
            H::RefMut(p) => {
                let v = self.read(st, p);
                // 参照がどこで使われるかは追わない。元の変数は、いつでも変わりうるとみなす
                if let Root::Slot(i, _) = p.root {
                    st.env.insert(i, V::Leak(strip(&self.f.tys[i]).clone()));
                    st.forget(i);
                }
                v
            }
            H::Len(p) => match self.read(st, p) {
                V::Arr(n, _) | V::Str(n) => V::Int(n),
                _ => V::Int(self.fresh_len()),
            },
            H::Bin(op @ (Op::And | Op::Or), a, z, _) => {
                let x = self.cond(st, a);
                let go = if *op == Op::And { x.clone() } else { x.not() };
                // 右側は、左側で決まらなかったときだけ動く
                let (mut s, mut out) = (st.clone(), st.clone());
                s.assume(go.clone());
                let y = self.cond(&mut s, z);
                out.assume(go.not());
                let fixed = V::Bool(if *op == Op::And { F::False } else { F::True });
                let v = V::Bool(y.clone());
                if s.env == st.env && s.clock == st.clock && !s.dead {
                    // 何も書き換えていなければ、条件の形を残す
                    for f in s.known.since(&st.known) {
                        st.assume(F::or(vec![go.not(), f]));
                    }
                    st.read = s.read;
                    return V::Bool(if *op == Op::And { F::and(vec![x, y]) } else { F::or(vec![x, y]) });
                }
                // `a is Some(x) && ..` で入れた変数は、条件が成り立つときだけ使われる
                for (k, v) in &s.env {
                    st.env.entry(*k).or_insert_with(|| v.clone());
                    out.env.entry(*k).or_insert_with(|| v.clone());
                }
                let (s, v) = self.join(&st.clone(), vec![(s, v), (out, fixed)]);
                *st = s;
                v
            }
            H::Bin(op, a, z, span) => {
                let (x, y) = (self.eval(st, a), self.eval(st, z));
                self.bin(st, *op, x, y, *span, true)
            }
            H::Not(a) => V::Bool(self.cond(st, a).not()),
            H::Neg(a) => match self.eval(st, a) {
                V::Int(x) => V::Int(self.add(&Lin::n(0), &x, -1)),
                v => v,
            },
            H::Fit(a, t, span) => self.fit(st, a, *t, *span),
            H::ToF(a) => {
                self.eval(st, a);
                V::Any(Ty::F64)
            }
            H::Some(a) => V::Opt(F::True, Rc::new(self.eval(st, a))),
            H::Unwrap(a, span) => {
                let v = self.eval(st, a);
                let (c, x) = self.opt(v);
                self.check(st, Kind::Some, *span, c);
                x
            }
            H::Cond(a, span) => {
                let f = self.cond(st, a);
                self.mark(st, Mark::True(*span), &f);
                self.mark(st, Mark::False(*span), &f.not());
                V::Bool(f)
            }
            H::Else(a, e, span) => {
                // a の途中で失敗すると、そこまでの書き換えは残る
                let m = self.mods_of(h, &[&**a]);
                let (mut ok, mut bad) = (st.clone(), st.clone());
                let look = self.report && self.marks.is_some();
                // 引数の中は else で受けないので、外と同じように調べる
                let out = self.seal.unwrap_or(self.report);
                let seal = self.seal.replace(out);
                let (old, sites) = (std::mem::replace(&mut self.report, look), look.then(|| std::mem::take(&mut self.sites)));
                let v = self.eval(&mut ok, a);
                self.report = old;
                self.seal = seal;
                if let Some(sites) = sites {
                    // 中に失敗する所が1つも無ければ、else は要らない
                    let now = std::mem::replace(&mut self.sites, sites);
                    let fine = now.values().all(|s| s.ok) && !reads(a) && !throws(self.p, a);
                    self.mark(st, Mark::Else(*span), if fine { &F::True } else { &F::False });
                }
                self.havoc(&mut bad, &m);
                let w = self.eval(&mut bad, e);
                self.merge(st, vec![(ok, v), (bad, w)])
            }
            H::Stuck(span) => {
                self.check(st, Kind::Len, *span, F::False);
                st.dead = true;
                UNKNOWN
            }
            H::Rest => unreachable!("検査の終わりまでに、腕に置き換えてある"),
            H::Pass(a, _) | H::Hot(a, _) | H::Cool(a) | H::Inner(a, _) => self.eval(st, a),
            H::Fail(a, ..) => {
                self.eval(st, a);
                st.dead = true;
                UNKNOWN
            }
            H::OrErr(a, ..) => self.eval(st, a),
            H::Arg(a) => self.sealed(|c| c.eval(st, a)),
            H::Sift(a, arms, errs, _) => {
                let ((ok, v), (bad, e)) = self.caught(st, a, errs);
                let mut ends = vec![(ok, v)];
                let mut out = vec![];
                self.arms(bad, e, arms, if errs.hook { &mut out } else { &mut ends });
                self.merge(st, ends)
            }
            H::Catch(a, c) => {
                let v = self.result(st, a, c);
                self.merge(st, v)
            }
            H::Tup(v) => V::Tup(Rc::new(v.iter().map(|h| self.eval(st, h)).collect())),
            H::Call(_, v, _) | H::Virt(_, v, _) | H::CallV(_, v, _) => {
                let fs = match h {
                    H::CallV(f, ..) => {
                        self.eval(st, f);
                        let t = match &**f {
                            H::Read(p) => ty_at(self.p, &self.f.tys, p),
                            H::Take(i, ..) => self.f.tys[*i].clone(),
                            _ => Ty::Never,
                        };
                        spec::by_value(self.p, self.values, &t)
                    }
                    h => targets(self.p, h).unwrap_or_default(),
                };
                self.call(st, h, &fs, v)
            }
            H::Range(a, z, incl, t, span) => {
                let a = self.int(st, a);
                let z = z.as_ref().map(|z| {
                    let z = self.int(st, z);
                    self.plus(&z, *incl as i128)
                });
                let r = self.range(*t);
                let (lo, hi) = (r.lo.max(-BIG), r.hi.min(BIG));
                let mut ok = vec![self.le(&Lin::n(lo), &a)];
                if let Some(z) = &z {
                    // とても遠い終わりには届かないので、初めが小さければ、終わりは型を超えていてもよい
                    let (fits, near) = (self.le(z, &Lin::n(hi + 1)), self.le(&a, &Lin::n(hi - MAX_STEPS)));
                    ok.push(F::or(vec![fits, near]));
                }
                let (mut f, empty) = (F::and(ok), z.as_ref().map_or(F::False, |z| self.le(z, &a)));
                if f != F::True {
                    f = F::or(vec![f, empty]);
                }
                self.check(st, Kind::Over, *span, f);
                V::Range(a, z, false)
            }
            H::MutMethod(m, p, v, span) => {
                let a: Vec<V> = v.iter().map(|h| self.sealed(|c| c.eval(st, h))).collect();
                let id = v.first().and_then(|h| key_id(h, &a[0]));
                let mut out = unit_v();
                self.write(st, p, &mut |c, st, x| {
                    if let V::Map(t, keys, mut sh) = x {
                        let (keys, r) = c.map_method(st, *m, &t, &keys, &sh, id.clone());
                        out = r;
                        match (m, a.get(1)) {
                            (M::Insert, Some(v)) => c.store(st, Rc::make_mut(&mut sh), v),
                            (M::Clear, _) => sh = Rc::new(Sh::Bot),
                            _ => {}
                        }
                        return V::Map(t, Rc::new(keys), sh);
                    }
                    let (x, r) = c.mut_method(st, *m, x, &a, *span);
                    out = r;
                    x
                });
                out
            }
            H::Block(v) => {
                if self.stand_in(st, &v[0]) {
                    // `m[f(x)] += 1` は、場所を変数に入れてから計算する。終わったら元の場所に戻す
                    let (s, _, p) = alias(&v[0], &self.f.names).unwrap();
                    let out = v[1..].iter().fold(UNKNOWN, |_, h| self.eval(st, h));
                    let x = self.slot(st, s);
                    self.write(st, p, &mut |_, _, _| x.clone());
                    return out;
                }
                let mut out = UNKNOWN;
                for h in v {
                    out = self.eval(st, h);
                }
                out
            }
            H::Store(p, v) => {
                let v = self.eval(st, v);
                self.write(st, p, &mut |_, _, _| v.clone());
                unit_v()
            }
            H::StoreSame(p, v, span) => {
                let v = self.eval(st, v);
                self.write(st, p, &mut |_, _, _| v.clone());
                let f = self.flag();
                self.check(st, Kind::Type, *span, f);
                unit_v()
            }
            H::Bind(p, v) => {
                let v = self.eval(st, v);
                self.pat(st, p, v);
                unit_v()
            }
            H::Is(a, p) => {
                let v = self.eval(st, a);
                V::Bool(self.pat(st, p, v))
            }
            H::If(c, t, e) => {
                let c = self.cond(st, c);
                let (mut a, mut z) = (st.clone(), st.clone());
                a.assume(c.clone());
                z.assume(c.not());
                let (v, w) = (self.eval(&mut a, t), self.eval(&mut z, e));
                self.merge(st, vec![(a, v), (z, w)])
            }
            H::IfBind(c, opt, p, t, e) => {
                let v = self.eval(st, c);
                let (mut a, mut z) = (st.clone(), st.clone());
                let f = self.pat_opt(&mut a, *opt, p, v);
                a.assume(f.clone());
                z.assume(f.not());
                let (v, w) = (self.eval(&mut a, t), self.eval(&mut z, e));
                self.merge(st, vec![(a, v), (z, w)])
            }
            H::Match(s, arms, _) => {
                // うまくいったときと失敗したときは、別々に調べる。まとめると、値の条件が消えてしまう
                let heads = match &**s {
                    H::Catch(a, c) => self.result(st, a, c),
                    s => {
                        let v = self.eval(st, s);
                        vec![(st.clone(), v)]
                    }
                };
                let mut ends = vec![];
                for (rest, v) in heads {
                    self.arms(rest, v, arms, &mut ends);
                }
                self.merge(st, ends)
            }
            H::While(..) | H::WhileBind(..) | H::For(..) => self.cycle(st, h),
            H::Break(id, v) => {
                let v = self.eval(st, v);
                let s = st.clone();
                if let (Some(l), false) = (self.loops.iter_mut().rev().find(|l| l.id == *id), s.dead) {
                    l.brk.push((s, v));
                }
                st.dead = true;
                UNKNOWN
            }
            H::Continue(id) => {
                let s = st.clone();
                if let Some(l) = self.loops.iter_mut().rev().find(|l| l.id == *id) {
                    l.cont.push(s);
                }
                st.dead = true;
                UNKNOWN
            }
            H::Return(v) => {
                let v = self.eval(st, v);
                self.leave(st, v);
                st.dead = true;
                UNKNOWN
            }
            H::Wrap(op, a, z, t) => {
                let (x, y) = (self.int(st, a), self.int(st, z));
                let r = self.range(*t);
                if let Op::SAdd | Op::SSub | Op::SMul = op
                    && r.bits < 100
                {
                    let n = match op {
                        Op::SMul => self.mul(&x, &y),
                        op => self.add(&x, &y, if *op == Op::SAdd { 1 } else { -1 }),
                    };
                    // はみ出すことが無い側は、場合分けしない
                    let (lo, hi) = self.at.bounds(&n);
                    let c = if hi.is_some_and(|h| h <= r.hi) { F::True } else { self.le(&n, &Lin::n(r.hi)) };
                    let n = self.pick(st, &c, &n, &Lin::n(r.hi));
                    let c = if lo.is_some_and(|l| l >= r.lo) { F::True } else { self.le(&Lin::n(r.lo), &n) };
                    return V::Int(self.pick(st, &c, &n, &Lin::n(r.lo)));
                }
                V::Int(self.ranged(*t))
            }
            H::BitCat(a, z, t) => {
                let (x, y) = (self.int(st, a), self.int(st, z));
                let k = 1i128.checked_shl(self.range(*t).bits).unwrap_or(i128::MAX);
                V::Int(match x.scale(k) {
                    Some(x) => self.add(&x, &y, 1),
                    None => self.free(),
                })
            }
            H::BitNot(a, t) => {
                let x = self.int(st, a);
                let r = self.range(*t);
                let top = if r.signed { -1 } else { r.hi };
                V::Int(self.add(&Lin::n(top), &x, -1))
            }
            H::InRange(a, lo, hi, incl, span) => {
                let x = self.int(st, a);
                let (lo, hi) = (self.int(st, lo), self.int(st, hi));
                let hi = self.plus(&hi, *incl as i128);
                let g = self.within(&lo, &x, &hi);
                self.check(st, Kind::Range, *span, g);
                V::Int(x)
            }
            H::AllIn(a, r, span) => {
                let v = self.eval(st, a);
                self.all_in(st, &v, r, *span)
            }
            H::Reinterpret(a, t, span) => {
                let x = self.int(st, a);
                let r = self.range(*t);
                let g = self.fits(st, &x, r.lo, r.hi);
                if r.bits >= 127 {
                    self.check_big(st, *span, g.clone());
                }
                if self.prove(st, &g) { V::Int(x) } else { V::Int(self.ranged(*t)) }
            }
            H::HasLen(a, dims, span) => {
                let v = self.eval(st, a);
                let dims: Vec<Lin> = dims.iter().map(|h| self.int(st, h)).collect();
                let V::Arr(n, sh) = v else {
                    let f = self.flag();
                    self.check(st, Kind::Len, *span, f);
                    return v;
                };
                let g = self.eq(&n, &dims[0]);
                self.check(st, Kind::Len, *span, g);
                let sh = self.sized(st, &sh, &dims[1..], *span);
                V::Arr(dims[0].clone(), Rc::new(sh))
            }
            H::ToInt(a, span) => {
                if let H::Const(Value::F64(x)) = **a
                    && x.is_finite()
                {
                    return int(x as i128);
                }
                self.eval(st, a);
                // 大きすぎる数や、数でないもの (NaN) かもしれない
                let f = self.flag();
                self.check(st, Kind::Float, *span, f);
                V::Int(self.free())
            }
            H::Obj(k, v) => {
                let mut f = vec![UNKNOWN; v.len()];
                for (i, h) in v {
                    f[*i] = self.eval(st, h);
                }
                let o = self.p.objs[*k].as_ref();
                if let Some((_, n)) = o
                    && !n.is_empty()
                {
                    let n = n.iter().map(|i| if let V::Int(l) = self.slot(st, *i) { l } else { self.free() }).collect();
                    f.push(V::Nums(Rc::new(n)));
                }
                let v = V::Obj(o.map(|o| o.0.id), Rc::new(f));
                if let Some(t) = o.and_then(|o| o.0.ty.as_ref()) {
                    self.hold(st, &v, t);
                }
                v
            }
            H::Case(a, id, span) => match self.eval(st, a) {
                V::Obj(Some(c), f) if c == *id => f[0].clone(),
                _ => {
                    let f = self.flag();
                    self.check(st, Kind::Type, *span, f);
                    UNKNOWN
                }
            },
            H::Down(a, ids, span, _) => {
                let v = self.eval(st, a);
                if let V::Obj(Some(c), _) = &v
                    && ids.contains(c)
                {
                    return v;
                }
                let f = self.flag();
                self.check(st, Kind::Type, *span, f);
                UNKNOWN
            }
            H::Hof(f, a, p, body, span) => {
                let xs = self.eval(st, a);
                let it = self.iter(xs);
                if it.endless() && matches!(f, F_::Filter | F_::Map | F_::All) {
                    self.check(st, Kind::End, *span, F::False);
                }
                let n = it.len.clone();
                let (s, v) = self.each(st, h, &[&**body], &mut |c, s| {
                    let x = c.nth(s, &it);
                    c.pat(s, p, x);
                    c.eval(s, body)
                });
                match f {
                    F_::Map => {
                        let n = n.unwrap_or_else(|| self.fresh_len());
                        V::Arr(n, Rc::new(s.unwrap_or(Sh::Any(Ty::Never))))
                    }
                    F_::Filter => {
                        let m = self.fresh_len();
                        if let Some(n) = &n {
                            let f = self.le(&m, n);
                            st.assume(f);
                        }
                        V::Arr(m, Rc::new(it.shape()))
                    }
                    F_::Position => {
                        let i = self.fresh_len();
                        if let Some(n) = &n {
                            // 見つかったときだけ、長さより小さい
                            let (f, g) = (self.flag(), self.lt(&i, n));
                            st.assume(F::or(vec![f.not(), g]));
                            return V::Opt(f, Rc::new(V::Int(i)));
                        }
                        V::Opt(self.flag(), Rc::new(V::Int(i)))
                    }
                    _ => {
                        drop(v);
                        V::Bool(self.flag())
                    }
                }
            }
            H::Fold(a, init, pa, px, body, span) => {
                let xs = self.eval(st, a);
                let it = self.iter(xs);
                if it.endless() {
                    self.check(st, Kind::End, *span, F::False);
                }
                self.eval(st, init);
                let (_, v) = self.each(st, h, &[&**body], &mut |c, s| {
                    c.pat(s, pa, UNKNOWN);
                    let x = c.nth(s, &it);
                    c.pat(s, px, x);
                    c.eval(s, body)
                });
                // 型だけがわかる
                match v {
                    V::Int(_) => V::Int(self.free()),
                    _ => UNKNOWN,
                }
            }
            H::SortKey(p, px, body) => {
                let xs = self.read(st, p);
                let it = self.iter(xs);
                self.each(st, h, &[&**body], &mut |c, s| {
                    let x = c.nth(s, &it);
                    c.pat(s, px, x);
                    c.eval(s, body)
                });
                if let Root::Slot(i, _) = p.root {
                    st.forget(i);
                }
                unit_v()
            }
            H::MapNew(_, v) => {
                let (mut keys, mut sh) = (vec![], Sh::Bot);
                for (k, v) in v {
                    let id = key_id(k, &self.eval(st, k));
                    if let Some(v) = v {
                        let v = self.eval(st, v);
                        self.store(st, &mut sh, &v);
                    }
                    keys.extend(id.map(|k| (k, F::True)));
                }
                V::Map(Ty::Never, Rc::new(keys), Rc::new(sh))
            }
            H::FnVal(_) => UNKNOWN,
            H::Lambda(k) => {
                // 中身は、いつ何回呼ばれるかわからない。外の値は写しを持つので、書き換えは外に出ない
                let l: &'a Lambda = &self.p.lambdas[*k];
                let mut s = st.clone();
                self.tick(&mut s);
                for p in &l.params {
                    self.pat(&mut s, p, UNKNOWN);
                }
                let loops = std::mem::take(&mut self.loops);
                self.inside += 1;
                self.eval(&mut s, &l.body);
                self.inside -= 1;
                self.loops = loops;
                UNKNOWN
            }
            H::List(v) => {
                let mut sh = Sh::Bot;
                for h in v {
                    let x = self.eval(st, h);
                    self.store(st, &mut sh, &x);
                }
                V::Arr(Lin::n(v.len() as i128), Rc::new(sh))
            }
            H::Fill(v, n, span) => {
                let v = self.eval(st, v);
                let n = self.int(st, n);
                let f = self.le(&Lin::n(0), &n);
                let f = if self.nonneg(&n) { F::True } else { f };
                self.check(st, Kind::Len, *span, f);
                let mut sh = Sh::Bot;
                self.store(st, &mut sh, &v);
                V::Arr(n, Rc::new(sh))
            }
            H::FillFn(i, v, n, span) => {
                let n = self.int(st, n);
                let f = if self.nonneg(&n) { F::True } else { self.le(&Lin::n(0), &n) };
                self.check(st, Kind::Len, *span, f);
                let (s, _) = self.each(st, h, &[&**v], &mut |c, s| {
                    let k = c.fresh_len();
                    let f = c.lt(&k, &n);
                    s.assume(f);
                    s.env.insert(*i, V::Int(k));
                    c.eval(s, v)
                });
                V::Arr(n, Rc::new(s.unwrap_or(Sh::Any(Ty::Never))))
            }
            H::Fmt(v) => {
                v.iter().for_each(|h| drop(self.eval(st, h)));
                V::Str(self.fresh_len())
            }
            H::Print(v) => {
                v.iter().for_each(|h| drop(self.eval(st, h)));
                unit_v()
            }
            H::Method(m, v, span) => {
                let inside = !matches!(m, M::Slice | M::Cat);
                let a: Vec<V> = v.iter().enumerate().map(|(i, h)| if i > 0 && inside { self.sealed(|c| c.eval(st, h)) } else { self.eval(st, h) }).collect();
                if let (M::Contains | M::Get, V::Map(..)) = (m, &a[0]) {
                    let at = match &v[0] {
                        H::Read(p @ Place { root: Root::Slot(i, _), proj }) if lead(p).1 == proj.len() && !matches!(st.env.get(i), Some(V::Leak(_))) => Some((*i, lead(p).0)),
                        _ => None,
                    };
                    let f = self.has_key(st, at, &a[0], key_id(&v[1], &a[1]));
                    return if *m == M::Contains { V::Bool(f) } else { {
                        let sh = a[0].shape().unwrap().clone();
                        self.some(st, f, &sh)
                    } };
                }
                self.method(st, *m, a, *span)
            }
            H::Assert(c, span) => {
                // `unreachable()`
                if let H::Const(Value::Bool(false)) = **c {
                    st.assume(F::False);
                    return unit_v();
                }
                let c = self.cond(st, c);
                self.mark(st, Mark::Fail(*span), &c.not());
                self.mark(st, Mark::Hold(*span), &c);
                if !self.skip.contains(span) {
                    st.assume(c);
                }
                unit_v()
            }
            H::Input(t, _) => {
                let sh = self.input(st, t);
                self.one(st, &sh)
            }
        }
    }
    /// 処理の都合で作った参照なら、今の値を変数に入れる。
    fn stand_in(&mut self, st: &mut St, h: &'a H) -> bool {
        let Some((s, _, p)) = alias(h, &self.f.names) else { return false };
        let v = self.read(st, p);
        let v = self.typed(v, &self.f.tys[s].clone());
        st.env.insert(s, v);
        st.forget(s);
        true
    }
    pub fn merge(&mut self, st: &mut St, ends: Vec<(St, V)>) -> V {
        let (s, v) = self.join(&st.clone(), ends);
        *st = s;
        v
    }
    pub fn int(&mut self, st: &mut St, h: &'a H) -> Lin {
        match self.eval(st, h) {
            V::Int(x) => x,
            _ => self.free(),
        }
    }
    pub fn cond(&mut self, st: &mut St, h: &'a H) -> F {
        match self.eval(st, h) {
            V::Bool(f) => f,
            _ => self.flag(),
        }
    }
    fn range(&self, t: TyId) -> IntRange {
        self.p.ints[t].as_ref().expect("整数の型").0
    }
    fn ranged(&mut self, t: TyId) -> Lin {
        let r = self.range(t);
        Lin::atom(self.at.free(Some(r.lo), Some(r.hi)))
    }
    /// 中身があるための条件と、中身。
    pub fn opt(&mut self, v: V) -> (F, V) {
        match v {
            V::Opt(f, x) => (f, (*x).clone()),
            _ => (self.flag(), UNKNOWN),
        }
    }
    /// 後のいつかにする。足し算の回数は、減らない
    pub fn tick(&mut self, st: &mut St) {
        let c = Lin::atom(self.at.free(Some(0), Some(MAX_STEPS)));
        let f = self.le(&st.clock, &c);
        st.assume(f);
        st.clock = c;
    }
    fn sized(&mut self, st: &mut St, sh: &Sh, dims: &[Lin], span: Span) -> Sh {
        let Some((d, rest)) = dims.split_first() else { return sh.clone() };
        let (n, e) = match sh {
            Sh::Arr(n, e) => (n.clone(), e.clone()),
            Sh::Any(t) => (Len::Any, Rc::new(Sh::Any(Self::elem(t)))),
            _ => (Len::Any, Rc::new(Sh::Any(Ty::Never))),
        };
        let g = match &n {
            Len::Is(n) => self.eq(n, d),
            Len::Bot => F::True,
            Len::Any => self.flag(),
        };
        self.check(st, Kind::Len, span, g);
        Sh::Arr(Len::Is(d.clone()), Rc::new(self.sized(st, &e, rest, span)))
    }
    /// 中の整数が、書いた範囲に入るか。入ると確かめた後の値を返す
    fn all_in(&mut self, st: &mut St, v: &V, r: &'a Ranges, span: Span) -> V {
        match (r, v) {
            (Ranges::Free, v) => v.clone(),
            (Ranges::Int(lo, hi, incl), v) => {
                let (lo, hi) = (self.int(st, lo), self.int(st, hi));
                let hi = self.plus(&hi, *incl as i128);
                let g = match v {
                    V::Int(x) => self.within(&lo, x, &hi),
                    _ => self.flag(),
                };
                self.check(st, Kind::Range, span, g);
                v.clone()
            }
            (Ranges::Tup(rs), V::Tup(v)) if v.len() == rs.len() => V::Tup(Rc::new(v.iter().zip(rs).map(|(v, r)| self.all_in(st, v, r, span)).collect())),
            (Ranges::Each(r), V::Arr(n, sh)) => V::Arr(n.clone(), Rc::new(self.each_in(st, sh, r, span))),
            _ => {
                let f = self.flag();
                self.check(st, Kind::Range, span, f);
                v.clone()
            }
        }
    }
    fn each_in(&mut self, st: &mut St, sh: &Sh, r: &'a Ranges, span: Span) -> Sh {
        let sh = cycle::spread(sh);
        match (r, &sh) {
            (Ranges::Free, _) | (_, Sh::Bot | Sh::Int { bot: true, .. }) => sh,
            (Ranges::Int(lo, hi, incl), Sh::Int { ty, facts, .. }) => {
                let (lo, hi) = (self.int(st, lo), self.int(st, hi));
                let top = self.plus(&hi, *incl as i128);
                // どれか1つの要素で調べる。通れば、どの要素にも言える
                let mut s = st.clone();
                let V::Int(x) = self.one(&mut s, &sh) else { unreachable!() };
                let g = self.within(&lo, &x, &top);
                self.check(&mut s, Kind::Range, span, g);
                let mut facts = facts.clone();
                let last = self.plus(&top, -1);
                facts.extend([(false, lo), (true, last)]);
                Sh::Int { ty: *ty, bot: false, facts }
            }
            (Ranges::Tup(rs), Sh::Tup(v)) if v.len() == rs.len() => Sh::Tup(v.iter().zip(rs).map(|(s, r)| self.each_in(st, s, r, span)).collect()),
            (Ranges::Each(r), Sh::Arr(n, e)) => Sh::Arr(n.clone(), Rc::new(self.each_in(st, e, r, span))),
            _ => {
                let f = self.flag();
                self.check(st, Kind::Range, span, f);
                sh
            }
        }
    }
    /// 結果が型に収まるか。
    fn fit(&mut self, st: &mut St, a: &'a H, t: TyId, span: Span) -> V {
        let r = self.range(t);
        let v = match a {
            // 計算の途中が128ビットを超えないことは、ここで収まることに含まれる
            H::Bin(op @ (Op::Add | Op::Sub | Op::Mul), x, y, s) => {
                let (x, y) = (self.eval(st, x), self.eval(st, y));
                self.bin(st, *op, x, y, *s, false)
            }
            // 小数から変えたものは、大きさも含めて、変える所で調べた
            H::ToInt(x, _) if !matches!(**x, H::Const(_)) => {
                self.eval(st, a);
                return V::Int(self.ranged(t));
            }
            a => self.eval(st, a),
        };
        let x = match v {
            V::Int(x) => x,
            V::Any(Ty::F64) => return v,
            // 型を追えなくなった値。調べずに通してはいけない
            _ => self.free(),
        };
        if let (H::Bin(Op::Add | Op::Sub, ..), true) = (a, r.bits >= 64) {
            st.clock = self.plus(&st.clock.clone(), 1);
        }
        let g = self.fits(st, &x, r.lo, r.hi);
        if r.hi > BIG {
            self.check_big(st, span, g);
        } else {
            self.check(st, Kind::Over, span, g);
        }
        V::Int(x)
    }

    // ---- 場所 ----
    fn slot(&mut self, st: &mut St, i: usize) -> V {
        if let Some(V::Leak(t)) = st.env.get(&i) {
            let t = t.clone();
            return self.fresh(&t);
        }
        let t = self.f.tys[i].clone();
        if let Some(mut v) = st.env.get(&i).cloned() {
            let old = v.clone();
            self.number(st, &mut v, &t);
            if v != old {
                st.env.insert(i, v.clone());
            }
            return v;
        }
        let v = self.fresh(&t);
        st.env.insert(i, v.clone());
        v
    }
    /// `s.a.b` の値。struct は、開いたものを変数に戻しておく
    pub fn cell(&mut self, st: &mut St, i: usize, path: &[usize]) -> V {
        let mut root = self.slot(st, i);
        let leak = matches!(st.env.get(&i), Some(V::Leak(_)));
        let v = self.dig(st, &mut root, path);
        if !leak {
            st.env.insert(i, root);
        }
        v
    }
    fn dig(&mut self, st: &mut St, v: &mut V, path: &[usize]) -> V {
        let Some((k, rest)) = path.split_first() else { return v.clone() };
        self.open(st, v);
        match v {
            V::Tup(f) | V::Obj(_, f) if *k < f.len() => self.dig(st, &mut Rc::make_mut(f)[*k], rest),
            _ => UNKNOWN,
        }
    }
    pub fn read(&mut self, st: &mut St, p: &'a Place) -> V {
        let (root, mut v, n) = match &p.root {
            Root::Temp(h) => (None, self.eval(st, h), 0),
            Root::Slot(i, _) => {
                let (path, n) = lead(p);
                let leak = matches!(st.env.get(i), Some(V::Leak(_)));
                (if leak { None } else { Some(*i) }, self.cell(st, *i, &path), n)
            }
        };
        let mut key: Vec<Step> = lead(p).0.into_iter().map(Step::Field).collect();
        for x in &p.proj[n..] {
            v = match x {
                Proj::Field(k) => {
                    key.push(Step::Field(*k));
                    self.dig(st, &mut v, &[*k])
                }
                Proj::Index(h, span) => {
                    let (sh, i) = self.at(st, v, h, *span);
                    key.push(Step::Index(i));
                    self.element(st, root, &key, &sh)
                }
                Proj::Key(h, span) => {
                    let id = key_id(h, &self.eval(st, h));
                    let at = match &p.root {
                        Root::Slot(i, _) if key.len() == n && !matches!(st.env.get(i), Some(V::Leak(_))) => Some((*i, lead(p).0)),
                        _ => None,
                    };
                    let f = self.has_key(st, at, &v, id);
                    self.check(st, Kind::Key, *span, f);
                    self.map_val(st, v)
                }
                Proj::Entry(k, d) => {
                    let id = key_id(k, &self.eval(st, k));
                    let d = self.eval(st, d);
                    if let V::Map(_, _, sh) = &mut v {
                        self.store(st, Rc::make_mut(sh), &d);
                    }
                    if let (Root::Slot(i, _), V::Map(t, keys, sh)) = (&p.root, &v) {
                        let keys = self.grown(st, keys, id);
                        if let Some(x) = st.env.get_mut(i).and_then(|x| cycle::at_path_mut(x, &lead(p).0)) {
                            // 値の中の Map に足したときは、外側の Map のことはそのまま
                            if let (V::Map(..), true) = (&*x, key.len() == n) {
                                *x = V::Map(t.clone(), Rc::new(keys), sh.clone());
                            }
                        }
                    }
                    self.map_val(st, v)
                }
            };
            if let Proj::Key(..) | Proj::Entry(..) = x {
                // この先は覚えられない
                key.push(Step::Index(self.free()));
            }
        }
        v
    }
    /// キーがあるときの値。無いときは、先に止まっている
    fn map_val(&mut self, st: &mut St, v: V) -> V {
        match &v {
            V::Map(_, _, sh) => self.one(st, sh),
            V::Any(t) => self.fresh(&Self::elem(t)),
            _ => UNKNOWN,
        }
    }
    /// このキーが入っている、という条件。初めてのキーなら、覚えておく
    fn has_key(&mut self, st: &mut St, root: Option<(usize, Vec<usize>)>, v: &V, id: Option<KeyId>) -> F {
        let (V::Map(_, keys, _), Some(id)) = (v, id) else { return self.flag() };
        if let Some(k) = keys.iter().find(|k| k.0 == id) {
            return k.1.clone();
        }
        let f = self.flag();
        if let Some((i, path)) = root
            && let Some(V::Map(_, keys, _)) = st.env.get_mut(&i).and_then(|v| cycle::at_path_mut(v, &path))
            && keys.len() < 32
        {
            Rc::make_mut(keys).push((id, f.clone()));
        }
        f
    }
    /// キーが増えただけの Map。前に入っていたキーは、今も入っている
    pub fn grown(&mut self, st: &mut St, keys: &[(KeyId, F)], new: Option<KeyId>) -> Vec<(KeyId, F)> {
        let mut out = vec![];
        for (k, f) in keys.iter().filter(|k| new.as_ref() != Some(&k.0)) {
            let g = if *f == F::True { F::True } else { self.flag() };
            st.assume(F::or(vec![f.not(), g.clone()]));
            out.push((k.clone(), g));
        }
        out.extend(new.map(|k| (k, F::True)));
        out
    }
    /// 添字を調べて、要素に言えることと、添字の値を返す。
    fn at(&mut self, st: &mut St, v: V, h: &'a H, span: Span) -> (Rc<Sh>, Lin) {
        let i = self.int(st, h);
        let (n, sh) = match v {
            V::Arr(n, sh) => (n, sh),
            V::Any(t) => (self.fresh_len(), Rc::new(Sh::Any(Self::elem(&t)))),
            _ => (self.fresh_len(), Rc::new(Sh::Any(Ty::Never))),
        };
        self.in_len(st, &i, &n, span);
        (sh, i)
    }
    /// 0 <= i < n
    fn in_len(&mut self, st: &mut St, i: &Lin, n: &Lin, span: Span) {
        let low = if self.nonneg(i) { F::True } else { self.le(&Lin::n(0), i) };
        let g = F::and(vec![low, self.lt(i, n)]);
        self.check(st, Kind::Index, span, g);
    }
    fn element(&mut self, st: &mut St, root: Option<usize>, key: &[Step], sh: &Sh) -> V {
        let Some(r) = root else { return self.one(st, sh) };
        if let Some(x) = st.read.iter().find(|x| x.0 == r && x.1 == key) {
            // 前に読んだのが `&&` の右側などなら、要素に言えることは、そこでしか足していない
            let v = x.2.clone();
            self.again(st, sh, &v);
            return v;
        }
        let mut v = self.one(st, sh);
        self.open(st, &mut v);
        if !st.dead {
            st.read.push((r, key.to_vec(), v.clone()));
        }
        v
    }
    /// 場所を書き換える。`f` は、前の値から新しい値を作る。
    pub fn write(&mut self, st: &mut St, p: &'a Place, f: &mut dyn FnMut(&mut Self, &mut St, V) -> V) {
        let Root::Slot(i, _) = p.root else { return };
        let leak = matches!(st.env.get(&i), Some(V::Leak(_)));
        let t = self.f.tys[i].clone();
        let mut v = self.slot(st, i);
        let mut notes = vec![];
        self.change(st, i, &mut v, &t, &p.proj, &mut vec![], &mut notes, f);
        if leak || st.dead {
            return;
        }
        st.env.insert(i, v);
        st.forget(i);
        st.read.extend(notes.into_iter().map(|(k, v)| (i, k, v)));
    }
    #[allow(clippy::too_many_arguments)]
    fn change(&mut self, st: &mut St, root: usize, v: &mut V, t: &Ty, proj: &'a [Proj], key: &mut Vec<Step>, notes: &mut Vec<(Vec<Step>, V)>, f: &mut dyn FnMut(&mut Self, &mut St, V) -> V) {
        let Some((x, rest)) = proj.split_first() else {
            let new = f(self, st, v.clone());
            *v = self.typed(new, t);
            return;
        };
        match x {
            Proj::Field(k) => {
                self.open(st, v);
                key.push(Step::Field(*k));
                let whole = t;
                let t = self.field_ty(t, *k);
                match v {
                    V::Tup(x) | V::Obj(_, x) if *k < x.len() => self.change(st, root, &mut Rc::make_mut(x)[*k], &t, rest, key, notes, f),
                    _ => self.change(st, root, &mut UNKNOWN.clone(), &t, rest, key, notes, f),
                }
                self.hold(st, v, whole);
            }
            Proj::Index(h, span) => {
                let (sh, i) = self.at(st, v.clone(), h, *span);
                key.push(Step::Index(i));
                let mut e = self.element(st, Some(root), key, &sh);
                let here = key.clone();
                self.change(st, root, &mut e, &Self::elem(t), rest, key, notes, f);
                if let V::Arr(_, s) = v {
                    self.store(st, Rc::make_mut(s), &e);
                }
                notes.push((here, e));
            }
            Proj::Key(h, span) => {
                let id = key_id(h, &self.eval(st, h));
                let g = self.has_key(st, None, v, id);
                self.check(st, Kind::Key, *span, g);
                key.push(Step::Index(self.free()));
                let mut e = self.map_val(st, v.clone());
                self.change(st, root, &mut e, &Self::elem(t), rest, key, notes, f);
                if let V::Map(_, _, sh) = v {
                    self.store(st, Rc::make_mut(sh), &e);
                }
            }
            Proj::Entry(k, d) => {
                let id = key_id(k, &self.eval(st, k));
                let d = self.eval(st, d);
                if let V::Map(_, keys, sh) = v {
                    *keys = Rc::new(self.grown(st, &keys.clone(), id));
                    self.store(st, Rc::make_mut(sh), &d);
                }
                key.push(Step::Index(self.free()));
                let mut e = self.map_val(st, v.clone());
                self.change(st, root, &mut e, &Self::elem(t), rest, key, notes, f);
                if let V::Map(_, _, sh) = v {
                    self.store(st, Rc::make_mut(sh), &e);
                }
            }
        }
    }

    // ---- 忘れる ----
    /// 書き換えられるかもしれない所を、型だけがわかる値にする。
    pub fn havoc(&mut self, st: &mut St, m: &Mods) {
        for (i, path, how) in m {
            let Some(mut v) = st.env.get(i).cloned() else { continue };
            if let V::Leak(_) = v {
                continue;
            }
            let t = self.f.tys[*i].clone();
            // キーが増えるだけなら、前からあるキーは残る
            let old = match (how, cycle::at_path(&v, path)) {
                (How::Keys | How::Elems, Some(V::Map(t, k, _))) => Some((t.clone(), k.clone())),
                _ => None,
            };
            self.blur(st, &mut v, &t, path, *how);
            if let (Some((t, k)), Some(x)) = (old, cycle::at_path_mut(&mut v, path)) {
                let sh = Rc::new(Sh::Any(Self::elem(&t)));
                *x = V::Map(t, if *how == How::Keys { Rc::new(self.grown(st, &k, None)) } else { k }, sh);
            }
            st.env.insert(*i, v);
            st.forget(*i);
        }
        // 全部忘れてから、残ることを足す。途中で足すと、古いフィールドとの関係を言ってしまう
        for (i, path, _) in m {
            if let Some(mut v) = st.env.get(i).cloned() {
                self.know_along(st, &mut v, &self.f.tys[*i].clone(), path);
                st.env.insert(*i, v);
            }
        }
        self.tick(st);
    }
    fn know_along(&mut self, st: &mut St, v: &mut V, t: &Ty, path: &[usize]) {
        if let (Some((k, rest)), V::Tup(f) | V::Obj(_, f)) = (path.split_first(), &mut *v)
            && *k < f.len()
        {
            self.know_along(st, &mut Rc::make_mut(f)[*k], &self.field_ty(t, *k), rest);
            self.know(st, v, t, Some(*k));
        }
    }
    pub fn blur(&mut self, st: &mut St, v: &mut V, t: &Ty, path: &[usize], how: How) {
        if let Some((k, rest)) = path.split_first() {
            self.open(st, v);
            let t = self.field_ty(t, *k);
            match v {
                V::Tup(f) | V::Obj(_, f) if *k < f.len() => {
                    self.blur(st, &mut Rc::make_mut(f)[*k], &t, rest, how);
                }
                _ => *v = UNKNOWN,
            }
            return;
        }
        let t = strip(t);
        *v = match (&*v, t) {
            // `[T; n]` の長さは変わらない
            (V::Arr(n, s), Ty::Arr(e)) => V::Arr(n.clone(), Rc::new(blur_sh(s, e))),
            (V::Arr(n, s), _) if how == How::Elems => V::Arr(n.clone(), Rc::new(blur_sh(s, &Self::elem(t)))),
            (V::Tup(f) | V::Obj(None, f), _) if let Some(ts) = self.fields(t) => {
                let mut g = f.clone();
                for (v, t) in Rc::make_mut(&mut g).iter_mut().zip(&ts) {
                    self.blur(st, v, t, &[], how);
                }
                if let V::Tup(_) = v {
                    V::Tup(g)
                } else {
                    let mut x = V::Obj(None, g);
                    self.know(st, &mut x, t, None);
                    x
                }
            }
            _ => self.fresh(t),
        };
    }

    // ---- パターン ----
    pub fn pat_opt(&mut self, st: &mut St, opt: bool, p: &PatH, v: V) -> F {
        if !opt {
            return self.pat(st, p, v);
        }
        let (c, x) = self.opt(v);
        let f = self.pat(st, p, x);
        F::and(vec![c, f])
    }
    /// パターンに合う条件を返す。変数には、合ったときの値を入れる。
    pub fn pat(&mut self, st: &mut St, p: &PatH, v: V) -> F {
        match p {
            PatH::Wild => F::True,
            PatH::Bind(i) => {
                let v = self.typed(v, &self.f.tys[*i].clone());
                st.env.insert(*i, v);
                st.forget(*i);
                F::True
            }
            PatH::Lit(x) => match (constant(x), v) {
                (V::Int(a), V::Int(b)) | (V::Tag(_, a), V::Tag(_, b)) => self.eq(&a, &b),
                (V::Bool(a), V::Bool(b)) => iff(&a, &b),
                _ => self.flag(),
            },
            PatH::Range(a, z) => match v {
                V::Int(x) | V::Tag(_, x) => F::and(vec![self.le(&Lin::n(*a), &x), self.le(&x, &Lin::n(*z))]),
                _ => self.flag(),
            },
            PatH::Or(ps) => {
                let mut slots = vec![];
                ps[0].slots(&mut slots);
                let (mut hit, mut got) = (vec![], vec![]);
                for p in ps {
                    hit.push(self.pat(st, p, v.clone()));
                    got.push(slots.iter().map(|i| st.env.get(i).cloned()).collect::<Vec<_>>());
                }
                // どのパターンで入ったかで、値が違う
                for (k, i) in slots.iter().enumerate() {
                    if got.iter().all(|g| g[k] == got[0][k]) {
                        continue;
                    }
                    let new = self.fresh(&self.f.tys[*i].clone());
                    if let V::Int(x) = &new {
                        for (n, g) in got.iter().enumerate() {
                            let Some(V::Int(y)) = &g[k] else { continue };
                            let mut f: Vec<F> = hit[..n].to_vec();
                            f.extend([hit[n].not(), self.eq(x, y)]);
                            st.assume(F::or(f));
                        }
                    }
                    st.env.insert(*i, new);
                    st.forget(*i);
                }
                F::or(hit)
            }
            PatH::And(ps) => F::and(ps.iter().map(|p| self.pat(st, p, v.clone())).collect()),
            PatH::Row(a, m, z) => {
                let (n, sh) = match v {
                    V::Arr(n, sh) => (n, sh),
                    _ => (self.fresh_len(), Rc::new(Sh::Any(Ty::Never))),
                };
                let k = Lin::n((a.len() + z.len()) as i128);
                let mut f = vec![if m.is_some() { self.le(&k, &n) } else { self.eq(&k, &n) }];
                for p in a.iter().chain(z) {
                    let x = match &*sh {
                        Sh::Any(Ty::Never) => UNKNOWN,
                        sh => self.one(st, sh),
                    };
                    f.push(self.pat(st, p, x));
                }
                if let Some(m) = m {
                    // 合ったときの長さ
                    let l = self.fresh_len();
                    let rest = self.add(&n, &k, -1);
                    let same = self.eq(&l, &rest);
                    st.assume(F::or(vec![f[0].not(), same]));
                    f.push(self.pat(st, m, V::Arr(l, sh)));
                }
                F::and(f)
            }
            PatH::Tup(ps) => {
                let f = ps.iter().enumerate().map(|(i, p)| self.pat(st, p, part(&v, i))).collect();
                F::and(f)
            }
            PatH::Some(p) => {
                let (c, x) = self.opt(v);
                F::and(vec![c, self.pat(st, p, x)])
            }
            PatH::None => self.opt(v).0.not(),
            PatH::Is(ids, p) => {
                let c = self.is_a(&v, ids);
                // 子として見るなら、親の型でわかっていたフィールドだけでは足りない
                F::and(vec![c.clone(), self.pat(st, p, if c == F::True { v } else { UNKNOWN })])
            }
            PatH::Obj(ids, ps) => {
                let mut v = v;
                let c = self.is_a(&v, ids);
                self.open(st, &mut v);
                let mut f = vec![c];
                for (i, p) in ps {
                    f.push(self.pat(st, p, part(&v, *i)));
                }
                F::and(f)
            }
        }
    }
    /// うまくいった場合と、エラーになった場合
    fn caught(&mut self, st: &St, a: &'a H, errs: &Errs) -> ((St, V), (St, V)) {
        let m = self.mods_of(a, &[a]);
        let (mut ok, mut bad) = (st.clone(), st.clone());
        let v = self.eval(&mut ok, a);
        self.havoc(&mut bad, &m);
        let e = self.fresh(&self.p.tys[errs.ty]);
        ((ok, v), (bad, e))
    }
    /// 上の2つを、`Result` の値にしたもの
    fn result(&mut self, st: &St, a: &'a H, c: &Catch) -> Vec<(St, V)> {
        let ((ok, v), (bad, e)) = self.caught(st, a, &c.errs);
        let id = |k: usize| self.p.objs[k].as_ref().map(|o| o.0.id);
        vec![(ok, V::Obj(id(c.ok), Rc::new(vec![v]))), (bad, V::Obj(id(c.err), Rc::new(vec![e])))]
    }
    /// 腕を順に調べて、それぞれの終わりを `ends` に足す
    fn arms(&mut self, mut rest: St, v: V, arms: &'a [(Option<PatH>, Option<H>, H)], ends: &mut Vec<(St, V)>) {
        for (p, g, h) in arms {
            let mut a = rest.clone();
            let mut f = p.as_ref().map_or(F::True, |p| self.pat(&mut a, p, v.clone()));
            a.assume(f.clone());
            if f == F::False {
                continue;
            }
            if let Some(g) = g {
                let g = self.cond(&mut a, g);
                a.assume(g.clone());
                f = F::and(vec![f, g]);
            }
            rest.assume(f.not());
            let x = self.eval(&mut a, h);
            ends.push((a, x));
        }
    }
    /// 外側の `else` では受けない所
    fn sealed<X>(&mut self, f: impl FnOnce(&mut Self) -> X) -> X {
        let old = (self.report, self.seal.take());
        self.report = old.1.unwrap_or(old.0);
        let v = f(self);
        (self.report, self.seal) = old;
        v
    }
    fn is_a(&mut self, v: &V, ids: &[usize]) -> F {
        match v {
            V::Obj(Some(c), _) => return if ids.contains(c) { F::True } else { F::False },
            V::Any(Ty::Adt(i, _)) if !self.p.adts[*i].is_enum && ids.contains(&self.p.adts[*i].con) => return F::True,
            _ => {}
        }
        self.flag()
    }

    // ---- 計算 ----
    /// `whole` は、結果が128ビットを超えないかをここで調べるか
    fn bin(&mut self, st: &mut St, op: Op, x: V, y: V, span: Span, whole: bool) -> V {
        use Op::*;
        // 型を追えなくなった値は、どんな整数かわからないものとして扱う
        let (x, y) = match (x, y) {
            (UNKNOWN, y @ V::Int(_)) => (V::Int(self.free()), y),
            (x @ V::Int(_), UNKNOWN) => (x, V::Int(self.free())),
            (UNKNOWN, UNKNOWN) => (V::Int(self.free()), V::Int(self.free())),
            x => x,
        };
        let (a, z) = match (x, y) {
            (V::Int(a), V::Int(z)) => (a, z),
            // 文字も、番号として比べられる
            (V::Tag(_, a), V::Tag(_, z)) if let Eq | Ne | Lt | Le | Gt | Ge = op => (a, z),
            (V::Bool(a), V::Bool(z)) if let Eq | Ne = op => {
                let f = iff(&a, &z);
                return V::Bool(if op == Eq { f } else { f.not() });
            }
            (V::Opt(f, _), V::Opt(F::False, _)) | (V::Opt(F::False, _), V::Opt(f, _)) if let Eq | Ne = op => {
                return V::Bool(if op == Eq { f.not() } else { f });
            }
            _ if let Eq | Ne | Lt | Le | Gt | Ge = op => return V::Bool(self.flag()),
            _ => return V::Any(Ty::F64),
        };
        let f = match op {
            Eq => self.eq(&a, &z),
            Ne => self.eq(&a, &z).not(),
            Lt => self.lt(&a, &z),
            Le => self.le(&a, &z),
            Gt => self.lt(&z, &a),
            Ge => self.le(&z, &a),
            _ => return V::Int(self.arith(st, op, a, z, span, whole)),
        };
        V::Bool(f)
    }
    fn arith(&mut self, st: &mut St, op: Op, a: Lin, z: Lin, span: Span, whole: bool) -> Lin {
        use Op::*;
        match op {
            Add | Sub | Mul => {
                let r = match op {
                    Mul => self.mul(&a, &z),
                    op => self.add(&a, &z, if op == Add { 1 } else { -1 }),
                };
                if whole {
                    let g = self.fits(st, &r, -BIG, BIG);
                    self.check_big(st, span, g);
                }
                return r;
            }
            Div | Rem => {
                let f = match self.at.bounds(&z) {
                    (Some(l), _) if l > 0 => F::True,
                    (Some(0), _) => self.le(&Lin::n(1), &z),
                    _ => self.eq(&z, &Lin::n(0)).not(),
                };
                self.check(st, Kind::Zero, span, f);
                match z.constant() {
                    Some(k) if k > 0 => return self.split(&a, k, op == Div),
                    _ => {}
                }
            }
            BitAnd => {
                for (x, m) in [(&a, &z), (&z, &a)] {
                    if let Some(m) = m.constant()
                        && m > 0
                        && (m & (m + 1)) == 0
                    {
                        return self.split(x, m + 1, false);
                    }
                }
            }
            Shl => {
                let g = F::and(vec![if self.nonneg(&z) { F::True } else { self.le(&Lin::n(0), &z) }, self.le(&z, &Lin::n(SHIFT))]);
                self.check(st, Kind::Over, span, g);
                let p = self.pow2(&z);
                if z.constant().is_none() && let (_, Some(k @ 0..=99)) = self.at.estimate(&z, &st.known.list()) {
                    let f = self.le(&p, &Lin::n(1 << k));
                    st.assume(f);
                }
                let r = self.mul(&a, &p);
                if whole && a.constant() != Some(1) {
                    let g = self.fits(st, &r, -BIG, BIG);
                    self.check_big(st, span, g);
                }
                return r;
            }
            Shr => {
                let g = if self.nonneg(&z) { F::True } else { self.le(&Lin::n(0), &z) };
                self.check(st, Kind::Over, span, g);
                if let Some(k @ 0..100) = z.constant() {
                    return self.split(&a, 1 << k, true);
                }
            }
            _ => {}
        }
        if let BitOr | BitXor = op
            && self.nonneg(&a)
            && self.nonneg(&z)
        {
            let (a, z) = if a <= z { (a, z) } else { (z, a) };
            return Lin::atom(self.at.get(Def::BitOr(a, z, op == BitOr)));
        }
        if let Some(r) = self.same.get(&(op, a.clone(), z.clone())) {
            let r = r.clone();
            self.about(st, op, &a, &z, &r);
            return r;
        }
        let r = self.free();
        self.same.insert((op, a.clone(), z.clone()), r.clone());
        self.about(st, op, &a, &z, &r);
        r
    }
    /// 正確には表せない計算の結果について、言えること。
    fn about(&mut self, st: &mut St, op: Op, a: &Lin, z: &Lin, r: &Lin) {
        let zero = Lin::n(0);
        let (pa, pz) = (self.nonneg(a), self.nonneg(z));
        let low = self.le(&zero, r);
        match op {
            Op::Rem => {
                // 余りは必ず0以上
                let (f, g) = (self.le(z, &zero), self.lt(r, z));
                st.assume(low);
                st.assume(F::or(vec![f, g]));
                if !pz {
                    let (f, g) = (self.le(&zero, z), self.add(r, z, 1));
                    let g = self.lt(&g, &zero);
                    st.assume(F::or(vec![f, g]));
                }
                if pa {
                    let f = self.le(r, a);
                    st.assume(f);
                }
            }
            Op::Div | Op::Shr if pa => {
                let (f, g) = (if op == Op::Div { self.le(z, &zero) } else { F::False }, self.le(r, a));
                st.assume(F::or(vec![f, F::and(vec![low, g])]));
            }
            Op::BitAnd if pa || pz => {
                st.assume(low);
                for (p, x) in [(pa, a), (pz, z)] {
                    if p {
                        let f = self.le(r, x);
                        st.assume(f);
                    }
                }
            }
            Op::Div => {
                // 割る数が正なら、商は a と 0 の間
                let (f, neg, up) = (self.le(z, &zero), self.lt(a, &zero), self.le(r, a));
                let (down, high) = (self.le(a, r), self.lt(r, &zero));
                st.assume(F::or(vec![f.clone(), neg.clone(), F::and(vec![low, up])]));
                st.assume(F::or(vec![f, neg.not(), F::and(vec![down, high])]));
            }
            _ => {}
        }
    }
    /// 正の数で割った商か余り。
    pub fn split(&mut self, a: &Lin, k: i128, quot: bool) -> Lin {
        let q = match a.constant() {
            Some(a) => Lin::n(a.div_euclid(k)),
            None if k == 1 => a.clone(),
            None => {
                let b = self.at.bounds(a);
                let q = self.at.get(Def::Div(a.clone(), k));
                // 割られる数の範囲から、商の範囲がわかる
                self.at.lo[q as usize] = b.0.map(|x| x.div_euclid(k));
                self.at.hi[q as usize] = b.1.map(|x| x.div_euclid(k));
                Lin::atom(q)
            }
        };
        if quot {
            return q;
        }
        // 余りの範囲は証明器が知っているが、すぐわかるように別の値を置く
        q.scale(-k).and_then(|q| q.add_mul(a, 1)).unwrap_or_else(|| self.free())
    }
    fn pow2(&mut self, e: &Lin) -> Lin {
        match e.constant() {
            Some(k @ 0..=126) => Lin::n(1 << k),
            _ => Lin::atom(self.at.get(Def::Pow2(e.clone()))),
        }
    }
    pub fn mul(&mut self, a: &Lin, z: &Lin) -> Lin {
        for (a, z) in [(a, z), (z, a)] {
            if let Some(k) = a.constant() {
                return z.scale(k).unwrap_or_else(|| self.free());
            }
        }
        // 展開する
        let go = |c: &mut Self| -> Option<Lin> {
            let mut out = Lin::n(a.c.checked_mul(z.c)?).add_mul(&Lin { c: 0, t: a.t.clone() }, z.c)?.add_mul(&Lin { c: 0, t: z.t.clone() }, a.c)?;
            for (x, k) in &a.t {
                for (y, m) in &z.t {
                    let p = c.at.get(Def::Mul(*x.min(y), *x.max(y)));
                    out = out.add_mul(&Lin::atom(p), k.checked_mul(*m)?)?;
                }
            }
            Some(out)
        };
        if a.t.len() * z.t.len() > 12 {
            return self.free();
        }
        go(self).unwrap_or_else(|| self.free())
    }

    // ---- 呼び出し ----
    fn call(&mut self, st: &mut St, h: &'a H, fs: &[usize], args: &'a [H]) -> V {
        let mut hit: Vec<(&'a H, usize)> = vec![];
        let mut vals = vec![];
        let (pre, args) = unpack(args, &self.f.names);
        for b in pre {
            if !self.stand_in(st, b) {
                self.eval(st, b);
            }
        }
        for (k, a) in args.into_iter().enumerate() {
            vals.push(match (borrowed(a, &self.f.tys), a) {
                (Some(_), H::RefMut(p)) => self.read(st, p),
                (Some((i, _)), _) => self.slot(st, i),
                _ => self.eval(st, a),
            });
            if borrowed(a, &self.f.tys).is_some() {
                hit.push((a, k));
            }
        }
        // 書き換えられる引数
        let (mut m, mut raw) = (Mods::new(), Mods::new());
        for (a, k) in &hit {
            let (i, proj) = borrowed(a, &self.f.tys).unwrap();
            let f: Vec<usize> = proj.iter().map_while(|x| if let Proj::Field(i) = x { Some(*i) } else { None }).collect();
            // フィールドだけを渡したなら、呼ばれる側は struct のことを知らずに書き換える
            let m = if proj.iter().any(|x| matches!(x, Proj::Field(_))) { &mut raw } else { &mut m };
            for (path, how) in on_arg(self.p, self.eff, h, *k) {
                if f.len() < proj.len() {
                    m.insert((i, f.clone(), inner(proj)));
                } else {
                    m.insert((i, [f.clone(), path].concat(), how));
                }
            }
        }
        let (H::Call(.., span) | H::Virt(.., span) | H::CallV(.., span)) = h else { unreachable!() };
        let mut calls = vec![];
        for f in fs {
            let mut vals = vals.clone();
            if let H::Call(k, ..) = h {
                // 実行時に決まる型の引数は、普通の引数の後に付く
                for i in &self.p.calls[*k].1 {
                    vals.push(self.slot(st, *i));
                }
            }
            if let (H::Virt(sel, ..), Some(V::Obj(_, o))) = (h, vals.first())
                && let Some(V::Nums(n)) = o.last()
                && let Some((_, at)) = self.p.vts.iter().filter_map(|v| v.get(sel)).find(|x| x.0 == *f)
            {
                // 値が持っている数のうち、どれを渡すか
                let n: Vec<V> = at.iter().map(|i| n.get(*i).map_or(UNKNOWN, |l| V::Int(l.clone()))).collect();
                vals.extend(n);
            }
            vals.resize(self.p.funcs[*f].params, UNKNOWN);
            calls.push(self.before(st, *f, &vals, *span));
        }
        self.mute = true;
        self.havoc(st, &raw);
        self.mute = false;
        self.havoc(st, &m);
        // 型の引数ごとに型が違うことがあるので、仮想呼び出しでは数と真偽だけを信じる
        let ret = match fs.first().map(|f| &self.p.funcs[*f].ret) {
            Some(t) if matches!(h, H::Call(..)) || matches!(t, Ty::Int(_) | Ty::Bool) => self.fresh(&t.clone()),
            _ => UNKNOWN,
        };
        let ret = match fs[..] {
            [f] if !matches!(h, H::CallV(..)) => self.after(st, f, &calls[0], ret, &spec::outs(&hit, &self.f.tys)),
            _ => ret,
        };
        for (a, _) in hit {
            let (i, proj) = borrowed(a, &self.f.tys).unwrap();
            self.hold_along(st, i, proj);
        }
        ret
    }

    // ---- 入力 ----
    /// 読み込む値について、どの要素にも言えること。1つの値も、要素が1つの並びと同じに扱う
    fn input(&mut self, st: &mut St, t: &'a ReadTy) -> Sh {
        match t {
            ReadTy::Int(id, r, minus) => {
                let (range, name) = self.p.ints[*id].as_ref().unwrap();
                let ty = IntTy::parse(name).unwrap_or(IntTy { signed: range.signed, bits: range.bits as u16, size: false });
                let minus = minus.as_ref().map(|m| self.int(st, m));
                let mut facts = vec![];
                if let Some(r) = r {
                    let (lo, hi) = (self.int(st, &r.0), self.int(st, &r.1));
                    let hi = self.plus(&hi, r.2 as i128 - 1);
                    for (up, l) in [(false, lo), (true, hi)] {
                        let l = match &minus {
                            Some(m) => self.add(&l, m, -1),
                            None => l,
                        };
                        facts.push((up, l));
                    }
                }
                Sh::Int { ty, bot: false, facts }
            }
            ReadTy::Own(h, t) => {
                self.eval(st, h);
                Sh::Any(t.clone())
            }
            ReadTy::F64 => Sh::Any(Ty::F64),
            ReadTy::Char => Sh::Any(Ty::Char),
            ReadTy::Str => Sh::Any(Ty::String),
            ReadTy::Chars => Sh::Arr(Len::Any, Rc::new(Sh::Any(Ty::Char))),
            ReadTy::Tup(v) => Sh::Tup(v.iter().map(|t| self.input(st, t)).collect()),
            ReadTy::Arr(t, n) => {
                let n = self.int(st, n);
                let f = self.le(&Lin::n(0), &n);
                st.assume(f);
                let e = self.input(st, t);
                Sh::Arr(Len::Is(n), Rc::new(e))
            }
        }
    }

    // ---- メソッド ----
    pub fn some(&mut self, st: &mut St, c: F, sh: &Sh) -> V {
        // 空なら中身は無い。中身に言えることは、あるときだけ成り立てばよい
        let mut s = st.clone();
        s.assume(c.clone());
        let v = self.one(&mut s, sh);
        for f in s.known.since(&st.known).into_iter().filter(|f| *f != c) {
            st.assume(F::or(vec![c.not(), f]));
        }
        V::Opt(c, Rc::new(v))
    }
    fn method(&mut self, st: &mut St, m: M, mut a: Vec<V>, span: Span) -> V {
        let x = a.remove(0);
        match (m, x) {
            (M::Abs, V::Int(x)) => {
                let c = self.le(&Lin::n(0), &x);
                let n = self.add(&Lin::n(0), &x, -1);
                let r = self.pick(st, &c, &x, &n);
                let f = self.le(&Lin::n(0), &r);
                st.assume(f);
                V::Int(r)
            }
            (M::Abs | M::Sqrt | M::Floor | M::Ceil | M::Round, _) => V::Any(Ty::F64),
            (M::Pow, x) => {
                let (V::Int(x), Some(V::Int(k))) = (x, a.first()) else { return V::Any(Ty::F64) };
                let r = match (x.constant(), k.constant()) {
                    (Some(2), _) => self.pow2(k),
                    (_, Some(k @ 0..=4)) => (0..k).fold(Lin::n(1), |r, _| self.mul(&r, &x)),
                    (Some(x), Some(k)) => u32::try_from(k).ok().and_then(|k| x.checked_pow(k)).map_or_else(|| self.free(), Lin::n),
                    _ => self.free(),
                };
                let g = match (x.constant(), self.nonneg(k)) {
                    // 2 の何乗かは、指数だけを見ればよい
                    (Some(2), _) => F::and(vec![self.le(&Lin::n(0), k), self.le(k, &Lin::n(SHIFT))]),
                    _ => self.fits(st, &r, -BIG, BIG),
                };
                self.check_big(st, span, g);
                V::Int(r)
            }
            (M::Min | M::Max, x) => {
                let Some(y) = a.pop() else {
                    let V::Arr(n, sh) = x else { return UNKNOWN };
                    let c = self.le(&Lin::n(1), &n);
                    return self.some(st, c, &sh);
                };
                let (V::Int(x), V::Int(y)) = (&x, &y) else { return if let V::Int(_) = x { V::Int(self.free()) } else { UNKNOWN } };
                let c = if m == M::Min { self.le(x, y) } else { self.le(y, x) };
                V::Int(self.pick(st, &c, x, y))
            }
            (M::Ext(X::FindStr), V::Str(n)) => {
                let (i, f) = (self.fresh_len(), self.flag());
                let g = self.le(&i, &n);
                st.assume(F::or(vec![f.not(), g]));
                V::Opt(f, Rc::new(V::Int(i)))
            }
            (M::Ext(X::CountOnes | X::LeadingZeros | X::TrailingZeros), _) => {
                let bits = a.first().and_then(|b| if let V::Int(b) = b { b.constant() } else { None });
                V::Int(Lin::atom(self.at.free(Some(0), Some(bits.unwrap_or(128)))))
            }
            (M::Ext(X::IsEmpty), V::Str(n)) => V::Bool(self.le(&n, &Lin::n(0))),
            (M::Ext(x), _) => self.fresh(&crate::builtin::ret(x)),
            (M::Fmt(_) | M::ToString | M::Trim | M::Join, _) => V::Str(self.fresh_len()),
            (M::Order(_), _) => V::Bool(self.flag()),
            (M::ToDigit, _) => V::Opt(self.flag(), Rc::new(V::Int(Lin::atom(self.at.free(Some(0), Some(9)))))),
            (M::Code, V::Tag(_, l)) => V::Int(l),
            (M::Code, _) => V::Int(Lin::atom(self.at.free(Some(0), Some(0x10ffff)))),
            (M::Chars, x) => {
                let n = self.fresh_len();
                if let V::Str(b) = x {
                    let f = self.le(&n, &b);
                    st.assume(f);
                }
                V::Arr(n, Rc::new(Sh::Any(Ty::Char)))
            }
            (M::Bytes, x) => {
                let n = if let V::Str(n) = x { n } else { self.fresh_len() };
                V::Arr(n, Rc::new(Sh::Any(Ty::Int(IntTy { signed: false, bits: 8, size: false }))))
            }
            (M::Split, _) => V::Arr(Lin::atom(self.at.free(Some(1), Some(1 << 62))), Rc::new(Sh::Any(Ty::String))),
            (M::StartsWith | M::Contains, _) => V::Bool(self.flag()),
            (M::Parse, _) => match a[0] {
                V::Int(ref t) if t.constant().is_some_and(|t| t >= 0) => V::Int(self.ranged(t.c as usize)),
                _ => V::Any(Ty::F64),
            },
            (M::Find, V::Arr(n, _)) => {
                let (i, f) = (self.fresh_len(), self.flag());
                let g = self.lt(&i, &n);
                st.assume(F::or(vec![f.not(), g]));
                V::Opt(f, Rc::new(V::Int(i)))
            }
            (M::Keys | M::Values, V::Any(t) | V::Map(t, ..)) => {
                let e = match (m, &t) {
                    (M::Keys, Ty::Map(k, _)) => (**k).clone(),
                    _ => Self::elem(&t),
                };
                V::Arr(self.fresh_len(), Rc::new(Sh::Any(e)))
            }
            (M::Get, V::Arr(n, sh)) => {
                let Some(V::Int(i)) = a.first() else { return V::Opt(self.flag(), Rc::new(UNKNOWN)) };
                let c = self.within(&Lin::n(0), i, &n);
                self.some(st, c, &sh)
            }
            (M::Get, v) => {
                let v = self.map_val(st, v);
                V::Opt(self.flag(), Rc::new(v))
            }
            (M::First | M::Last, V::Arr(n, sh)) => {
                let c = self.le(&Lin::n(1), &n);
                self.some(st, c, &sh)
            }
            (M::Sum, V::Arr(n, sh)) => match &*sh {
                Sh::Any(Ty::F64) => V::Any(Ty::F64),
                Sh::Any(Ty::Int(t)) | Sh::Int { ty: t, .. } => {
                    let plus = !t.signed || matches!(&*sh, Sh::Int { facts, .. } if facts.iter().any(|(up, l)| !up && l.constant().is_some_and(|c| c >= 0)));
                    // 1つずつの範囲がわかれば、個数から上と下を決められる
                    let of = |k: usize| if let Some(V::Int(l)) = a.get(k) { l.constant() } else { None };
                    let (mut lo, mut hi) = (of(0), of(1));
                    if let Sh::Int { facts, .. } = &*sh {
                        for (up, l) in facts {
                            match l.constant() {
                                Some(c) if *up => hi = Some(hi.map_or(c, |h| h.min(c))),
                                Some(c) => lo = Some(lo.map_or(c, |l| l.max(c))),
                                None => {}
                            }
                        }
                    }
                    let small = |x: Option<i128>| x.filter(|x| x.abs() <= 1 << 33);
                    let (lo, hi) = (small(lo), small(hi));
                    if t.bits > 64 && (lo.is_none() || hi.is_none()) {
                        let f = self.flag();
                        self.check(st, Kind::Over, span, f);
                    }
                    let s = Lin::atom(self.at.free(plus.then_some(0), None));
                    // 全部メモリにあるものを足すので、2^48 個より多くはない
                    for n in [&n, &Lin::n(1 << 48)] {
                        if let Some(l) = lo.and_then(|k| n.scale(k)) {
                            let f = self.le(&l, &s);
                            st.assume(f);
                        }
                        if let Some(h) = hi.and_then(|k| n.scale(k)) {
                            let f = self.le(&s, &h);
                            st.assume(f);
                        }
                    }
                    V::Int(s)
                }
                _ => UNKNOWN,
            },
            (M::Rev, V::Range(a, z, r)) => {
                if z.is_none() {
                    self.check(st, Kind::End, span, F::False);
                }
                V::Range(a, z, !r)
            }
            (M::Rev, v) => v,
            (M::Pad, V::Arr(n, mut sh)) => {
                // 足りない所は、この値になる
                self.store(st, Rc::make_mut(&mut sh), a.first().unwrap_or(&UNKNOWN));
                V::Pad(Rc::new(V::Arr(n, sh)))
            }
            (M::Pad, v) => V::Pad(Rc::new(v)),
            (M::Slice, V::Arr(n, sh)) => {
                let (Some(V::Int(lo)), end, V::Bool(incl)) = (a.first().cloned(), a[1].clone(), a[2].clone()) else { return V::Arr(self.fresh_len(), sh) };
                let hi = match end {
                    V::Int(z) => self.plus(&z, (incl == F::True) as i128),
                    _ => n.clone(),
                };
                let low = if self.nonneg(&lo) { F::True } else { self.le(&Lin::n(0), &lo) };
                let g = F::and(vec![low, self.le(&lo, &hi), self.le(&hi, &n)]);
                self.check(st, Kind::Index, span, g);
                V::Arr(self.add(&hi, &lo, -1), sh)
            }
            (M::Cat, V::Str(n)) => match a.pop() {
                Some(V::Str(m)) => V::Str(self.add(&n, &m, 1)),
                _ => V::Str(self.fresh_len()),
            },
            (M::Cat, V::Arr(n, mut s)) => match a.pop() {
                Some(V::Arr(m, t)) => {
                    self.join_sh(st, Rc::make_mut(&mut s), &t);
                    V::Arr(self.add(&n, &m, 1), s)
                }
                _ => UNKNOWN,
            },
            _ => UNKNOWN,
        }
    }
    /// Map と Set を書き換えた後のキーと、メソッドの結果。
    fn map_method(&mut self, st: &mut St, m: M, t: &Ty, keys: &[(KeyId, F)], sh: &Sh, id: Option<KeyId>) -> (Vec<(KeyId, F)>, V) {
        let had = id.as_ref().and_then(|id| keys.iter().find(|k| k.0 == *id)).map(|k| k.1.clone());
        let had = had.unwrap_or_else(|| self.flag());
        let mut out = |c: &mut Self, f: F| if let Ty::Set(_) = t { V::Bool(f) } else { c.some(st, f, sh) };
        match m {
            // Set の insert は、新しく入ったときに true
            M::Insert => {
                let r = out(self, if let Ty::Set(_) = t { had.not() } else { had });
                (self.grown(st, keys, id), r)
            }
            M::Remove => {
                let r = out(self, had);
                // 消したものと違うとわかるキーだけは、残っている
                let mut left = vec![];
                for (k, f) in keys {
                    let other = match (k, &id) {
                        (KeyId::Int(a), Some(KeyId::Int(b))) => self.eq(a, b).not(),
                        (KeyId::Lit(a), Some(KeyId::Lit(b))) if a != b => F::True,
                        (KeyId::Con(a), Some(KeyId::Con(b))) if a != b => F::True,
                        _ => continue,
                    };
                    left.push((k.clone(), F::and(vec![f.clone(), other])));
                }
                (left, r)
            }
            _ => (vec![], unit_v()),
        }
    }
    /// 書き換えた後の値と、メソッドの結果。
    fn mut_method(&mut self, st: &mut St, m: M, x: V, a: &[V], span: Span) -> (V, V) {
        let V::Arr(n, mut sh) = x else {
            return match x {
                V::Str(n) => {
                    let k = if let Some(V::Str(k)) = a.first() { k.clone() } else { Lin::atom(self.at.free(Some(1), Some(4))) };
                    (V::Str(self.add(&n, &k, 1)), unit_v())
                }
                x => (x, UNKNOWN),
            };
        };
        let arg = |c: &mut Self, k: usize| if let Some(V::Int(i)) = a.get(k) { i.clone() } else { c.free() };
        match m {
            M::Pop | M::PopFront => {
                let c = self.le(&Lin::n(1), &n);
                let v = self.some(st, c.clone(), &sh);
                let less = self.plus(&n, -1);
                let n = self.pick(st, &c, &less, &Lin::n(0));
                (V::Arr(n, sh), v)
            }
            M::Remove => {
                let i = arg(self, 0);
                self.in_len(st, &i, &n, span);
                let v = self.one(st, &sh);
                (V::Arr(self.plus(&n, -1), sh), v)
            }
            M::Swap => {
                for k in 0..2 {
                    let i = arg(self, k);
                    self.in_len(st, &i, &n, span);
                }
                (V::Arr(n, sh), unit_v())
            }
            M::Insert => {
                let i = arg(self, 0);
                let m = self.plus(&n, 1);
                self.in_len(st, &i, &m, span);
                self.store(st, Rc::make_mut(&mut sh), a.last().unwrap_or(&UNKNOWN));
                (V::Arr(m, sh), unit_v())
            }
            M::Push | M::PushFront => {
                self.store(st, Rc::make_mut(&mut sh), a.last().unwrap_or(&UNKNOWN));
                (V::Arr(self.plus(&n, 1), sh), unit_v())
            }
            // 空になったので、前の要素のことは関係ない。型は、変数から補う
            M::Clear => (V::Arr(Lin::n(0), Rc::new(Sh::Bot)), unit_v()),
            M::Truncate => {
                let k = arg(self, 0);
                let c = self.le(&n, &k);
                let low = self.le(&Lin::n(0), &k);
                let k = self.pick(st, &low, &k, &Lin::n(0));
                (V::Arr(self.pick(st, &c, &n, &k), sh), unit_v())
            }
            M::Cat => match a.first() {
                Some(V::Arr(m, t)) => {
                    self.join_sh(st, Rc::make_mut(&mut sh), t);
                    (V::Arr(self.add(&n, m, 1), sh), unit_v())
                }
                _ => {
                    lose(Rc::make_mut(&mut sh));
                    (V::Arr(self.fresh_len(), sh), unit_v())
                }
            },
            _ => (V::Arr(n, sh), unit_v()),
        }
    }
}
use crate::hir::F as F_;

fn part(v: &V, i: usize) -> V {
    match v {
        V::Tup(f) | V::Obj(_, f) => f.get(i).cloned().unwrap_or(UNKNOWN),
        _ => UNKNOWN,
    }
}
/// 固定長の配列の長さだけを残して、忘れる。
fn blur_sh(s: &Sh, t: &Ty) -> Sh {
    match (s, strip(t)) {
        (Sh::Arr(n, e), Ty::Arr(t)) => Sh::Arr(n.clone(), Rc::new(blur_sh(e, t))),
        (Sh::Tup(v), Ty::Tup(t)) => Sh::Tup(v.iter().zip(t).map(|(s, t)| blur_sh(s, t)).collect()),
        (_, t) => Sh::Any(t.clone()),
    }
}
/// `else` が受けるエラーが、中で起きることがあるか
fn throws(p: &Program, h: &H) -> bool {
    let mut hit = match h {
        H::Pass(..) => return false,
        H::Inner(_, s) => return p.throwing.contains(s),
        H::OrErr(..) | H::Method(M::Parse, ..) => true,
        H::Call(.., s) | H::Virt(.., s) | H::CallV(.., s) | H::Hof(.., s) | H::Fold(.., s) | H::FillFn(.., s) => p.throwing.contains(s),
        _ => false,
    };
    h.kids(&mut |h| hit = hit || throws(p, h));
    hit
}
/// 入力を読むか。入力は、いつでも合わないことがある
fn reads(h: &H) -> bool {
    let mut hit = matches!(h, H::Input(..));
    h.kids(&mut |h| hit = hit || reads(h));
    hit
}
fn constant(v: &Value) -> V {
    match v {
        Value::Int(n) => int(*n),
        Value::Bool(b) => V::Bool(if *b { F::True } else { F::False }),
        Value::F64(_) => V::Any(Ty::F64),
        Value::Char(c) => V::Tag(Ty::Char, Lin::n(*c as i128)),
        Value::Str(s) => V::Str(Lin::n(s.len() as i128)),
        Value::Tup(v) => V::Tup(Rc::new(v.iter().map(constant).collect())),
        Value::None => V::Opt(F::False, Rc::new(UNKNOWN)),
        Value::Some(v) => V::Opt(F::True, Rc::new(constant(v))),
        _ => UNKNOWN,
    }
}
