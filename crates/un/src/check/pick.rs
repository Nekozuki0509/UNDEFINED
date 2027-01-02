//! 呼ぶ関数を選ぶことと、引数を並べること。`From` による変換もここ。

use crate::expand::unmark;
use super::decl::*;
use super::*;

/// 呼ぶ候補。
pub struct Cand {
    pub id: usize,
    /// 持ち主の型の引数
    pub owner: Vec<Ty>,
    /// `T has Show` の T から呼ぶとき、trait の中の `Self` に当たる型
    pub me: Option<Ty>,
}

/// 候補の番号、見えている変数の型、選んだもの。
pub type Tried = (Vec<usize>, Vec<Ty>, Res<usize>);

/// 試しに読む前の状態。
struct Snap {
    inf: Infer,
    lens: [usize; 7],
    vars: Vec<Var>,
    scopes: Vec<HashMap<String, usize>>,
    loops: Vec<(Option<String>, Option<Ty>, bool)>,
    uninit: BTreeSet<usize>,
    caps: BTreeSet<usize>,
    rts: Nums,
    env: (Rc<Vec<Tp>>, Vec<Ty>),
    ret: Ty,
    can: (bool, bool),
    outer: usize,
    pending: usize,
    late: usize,
    hook: Option<(Rc<Hook>, HashMap<String, usize>)>,
    now: BTreeSet<usize>,
    tries: usize,
}

impl Checker {
    /// 試しに読んで、結果だけを見る。型の推論や宣言した変数は、元に戻す。
    pub fn attempt<X>(&mut self, f: impl FnOnce(&mut Self) -> Res<X>) -> Res<X> {
        let i = &self.ins;
        let s = Snap {
            inf: self.inf.clone(),
            lens: [self.tys.len(), i.calls.len(), i.objs.len(), i.later.len(), i.needs.len(), i.lambdas.len(), self.ts.depth],
            vars: self.vars.clone(),
            scopes: self.scopes.clone(),
            loops: self.loops.iter().map(|l| (l.label.clone(), l.ty.clone(), l.broke)).collect(),
            uninit: self.uninit.clone(),
            caps: self.caps.clone(),
            rts: self.rts.clone(),
            env: (self.tps.clone(), self.targs.clone()),
            ret: self.ret.clone(),
            can: (self.can_return, self.can_fail),
            outer: self.outer,
            pending: self.pending.len(),
            late: self.late.len(),
            hook: self.hook.clone(),
            now: self.now.clone(),
            tries: self.tries.len(),
        };
        self.trying += 1;
        let r = f(self);
        self.trying -= 1;
        self.inf = s.inf;
        self.tys.truncate(s.lens[0]);
        self.ins.calls.truncate(s.lens[1]);
        self.ins.objs.truncate(s.lens[2]);
        self.ins.later.truncate(s.lens[3]);
        self.ins.needs.truncate(s.lens[4]);
        self.ins.lambdas.truncate(s.lens[5]);
        self.ts.depth = s.lens[6];
        self.loops = s.loops.into_iter().map(|(label, ty, broke)| Loop { label, ty, broke }).collect();
        (self.vars, self.scopes, self.uninit, self.caps, self.rts) = (s.vars, s.scopes, s.uninit, s.caps, s.rts);
        (self.tps, self.targs) = s.env;
        self.pending.truncate(s.pending);
        self.late.truncate(s.late);
        self.hook = s.hook;
        self.tries.truncate(s.tries);
        self.now = s.now;
        (self.ret, self.outer) = (s.ret, s.outer);
        (self.can_return, self.can_fail) = s.can;
        r
    }

    /// 候補が1つなら、合うかどうかは後で調べる。
    pub fn choose(&mut self, v: &[Cand], ts: &[TyExpr], args: &[Expr], name: &str, span: Span) -> Res<usize> {
        if v.len() == 1 {
            return Ok(0);
        }
        if let Some(k) = self.recall(span) {
            return Ok(k);
        }
        let k = self.choose_strict(v, ts, args, name, span)?;
        self.remember(span, k);
        Ok(k)
    }
    /// `T` のまま読んだときに選んだもの。
    pub fn recall(&self, span: Span) -> Option<usize> {
        if self.reading.1 { None } else { self.picked.get(&(self.reading.0, span)).copied() }
    }
    pub fn remember(&mut self, span: Span, k: usize) {
        if self.reading.1 {
            self.picked.insert((self.reading.0, span), k);
        }
    }
    /// 引数に合う候補を1つ選ぶ。見えている変数の型が同じなら、選ぶものも同じなので、覚えておく
    pub fn choose_strict(&mut self, v: &[Cand], ts: &[TyExpr], args: &[Expr], name: &str, span: Span) -> Res<usize> {
        if self.trying == 0 {
            self.tried.clear();
        }
        let ids: Vec<usize> = v.iter().map(|c| c.id).collect();
        let vars: Vec<Ty> = self.vars.iter().map(|v| self.inf.get(&v.ty)).collect();
        if let Some((.., r)) = self.tried.get(&span).and_then(|x| x.iter().find(|x| x.0 == ids && x.1 == vars)) {
            return r.clone();
        }
        let r = self.pick(v, ts, args, name, span);
        self.tried.entry(span).or_default().push((ids, vars, r.clone()));
        r
    }
    /// 1. 型がぴったり合うもの
    /// 2. 自動の変換をすれば合うもの。2つ以上なら、より細かい型のもの
    fn pick(&mut self, v: &[Cand], ts: &[TyExpr], args: &[Expr], name: &str, span: Span) -> Res<usize> {
        // 引数だけを見たときの型。`.Wolf` のように、それだけでは決まらないものは None
        let mut got = vec![];
        for a in args {
            let e = if let E::Named(_, e) = &a.k { e } else { a };
            got.push(self.attempt(|c| {
                let r = c.expr(e, None)?;
                let (R::Val { ty, .. } | R::Pl { ty, .. }) = &r;
                Ok(c.inf.get(ty)).map(|t| if let Ty::IVar(_) = t { t } else { c.inf.full(&t) })
            }));
        }
        let mut fit = vec![];
        for (k, c) in v.iter().enumerate() {
            let info = self.ts.fns[c.id].clone();
            let skip = is_method(&info.decl) as usize;
            let r = self.attempt(|s| {
                let targs = s.fn_args(c.id, c.owner.clone(), ts, span)?;
                let (ps, _) = match &c.me {
                    Some(t) if info.owner.is_none() => s.sig_own(c.id, t, &targs[targs.len() - info.own..])?,
                    _ => s.sig_of(c.id, &targs),
                };
                s.args_for(c.id, &targs, &ps, (skip > 0).then(unit_h), args, span)?;
                Ok(ps.iter().map(|t| s.inf.full(t)).collect::<Vec<_>>())
            });
            if let Ok(ps) = r {
                // 大きい型から小さい型へは、実行時に入るかを調べる変換なので、選ぶときには使わない
                let ps: Vec<Ty> = (args.iter().enumerate())
                    .map(|(n, a)| match &a.k {
                        E::Named(x, _) => info.decl.params.iter().position(|p| unmark(&p.0) == x).unwrap(),
                        _ => n + skip,
                    })
                    .map(|n| ps[n].clone())
                    .collect();
                if got.iter().zip(&ps).any(|(g, p)| matches!((g.as_ref().map(|t| self.unref(t)), p), (Ok(Ty::Int(g)), Ty::Int(p)) if !p.contains(g))) {
                    continue;
                }
                // 型を書いていない整数は i64 と見る
                let exact = got.iter().zip(&ps).all(|(g, p)| g.as_ref().is_ok_and(|g| p == g || (matches!(g, Ty::IVar(_)) && *p == I64)));
                fit.push((k, exact, ps));
            }
        }
        let best: Vec<_> = if fit.iter().any(|f| f.1) { fit.iter().filter(|f| f.1).collect() } else { fit.iter().collect() };
        // 型を書いていない整数は、どちらが細かいとも言えないので、他の引数だけで比べる
        let finer = |a: &[Ty], z: &[Ty]| (got.iter().zip(a.iter().zip(z))).all(|(g, (a, z))| matches!(g, Ok(Ty::IVar(_))) || self.finer(a, z));
        let finest: Vec<_> = best.iter().filter(|a| best.iter().all(|z| a.0 == z.0 || (finer(&a.2, &z.2) && !finer(&z.2, &a.2)))).collect();
        match (&best[..], &finest[..]) {
            ([x], _) => Ok(x.0),
            (_, [x]) => Ok(x.0),
            ([], _) => {
                // 引数そのものが間違っているなら、それを知らせる
                let all: Vec<Ty> = got.into_iter().collect::<Res<_>>()?;
                let show = |c: &Self, v: &[Ty]| format!("({})", v.iter().map(|t| c.show(t)).collect::<Vec<_>>().join(", "));
                let have = v.iter().map(|c| show(self, &self.sigs[c.id].0[is_method(&self.ts.fns[c.id].decl) as usize..])).collect::<Vec<_>>().join("、");
                err_help(span, format!("{} に合う {name} がありません", show(self, &all)), format!("あるのは {have} です"))
            }
            _ => err_help(span, format!("{name} の候補が2つ以上あります"), if is_method(&self.ts.fns[v[0].id].decl) { format!("引数に型を付けるか、x.型かtraitの名前::{name}() と書きます") } else { "5u64 のように、引数に型を付けます".into() }),
        }
    }
    /// `a` の値は全部 `z` にも入るか。細かいほうを選ぶのに使う
    fn finer(&self, a: &Ty, z: &Ty) -> bool {
        match (a, z) {
            _ if a == z => true,
            (Ty::Int(x), Ty::Int(y)) => y.contains(*x),
            (Ty::Int(_), Ty::F64) => true,
            (Ty::Ref(x), Ty::Ref(y)) => self.finer(x, y),
            (Ty::String, Ty::Str) => true,
            (Ty::Union(x), Ty::Union(y)) => x.iter().all(|t| y.contains(t)),
            (x, Ty::Union(y)) => y.contains(x),
            (x, Ty::Opt(y)) => self.finer(x, y),
            _ => self.sub(a, z),
        }
    }

    /// 引数を、宣言の順に並べる。名前つき、既定値、可変長を扱う。`ps` は `self` も含む型。`me` は `self` に渡すもの
    pub fn args_for(&mut self, id: usize, targs: &[Ty], ps: &[Ty], me: Option<H>, args: &[Expr], span: Span) -> Res<Vec<H>> {
        let info = self.ts.fns[id].clone();
        let d = &*info.decl;
        let skip = is_method(d) as usize;
        let n = ps.len() - skip;
        let all = ps;
        let (names, ps, defs) = (&d.params[skip..], &ps[skip..], &d.defs[skip..]);
        let plain = args.iter().take_while(|a| !matches!(a.k, E::Named(..))).count();
        let (pos, named) = args.split_at(plain);
        if let Some(a) = named.iter().find(|a| !matches!(a.k, E::Named(..))) {
            return err(a.span, "名前の付いた引数の後に、名前の無い引数は書けません");
        }
        let fixed = n - d.many as usize;
        let need = defs[..fixed].iter().filter(|d| d.is_none()).count();
        if (pos.len() > n && !d.many) || (named.is_empty() && pos.len() < need) {
            let want = if d.many { format!(" {need} 個以上") } else if need < n { format!(" {need}〜{n} 個") } else { format!(" {n} 個") };
            return err(span, format!("{} の引数は{want}ですが、{} 個渡しています", d.name, args.len()));
        }
        let mut out: Vec<Option<H>> = (0..n).map(|_| None).collect();
        let mut passed = vec![];
        for (k, a) in pos.iter().take(fixed).enumerate() {
            if let E::Spread(_) = a.k {
                return err(a.span, format!("... で展開できるのは、可変長引数の所だけです。{} は違います", names[k].0));
            }
            out[k] = Some(sealed(self.pass(a, &ps[k], k + skip, &mut passed)?));
        }
        for a in named {
            let E::Named(x, e) = &a.k else { unreachable!() };
            let Some(k) = names.iter().position(|p| p.0 == *x) else { return err(a.span, format!("{} に {x} という引数はありません", d.name)) };
            if out[k].is_some() {
                return err(a.span, format!("{x} を2回渡しています"));
            }
            out[k] = Some(sealed(self.pass(e, &ps[k], k + skip, &mut passed)?));
        }
        // 既定値は、self と前の引数を使える。使う既定値までの引数を変数に入れてから、まとめて渡す
        let last = (0..fixed).rev().find(|k| out[*k].is_none()).filter(|k| k + skip > 0);
        let (mut binds, mut seen) = (vec![], HashMap::new());
        let hold = |s: &mut Self, h: &mut Option<H>, name: &str, ty: &Ty| {
            let (slot, id) = (s.vars.len(), s.id(ty, span));
            s.vars.push(Var { name: format!(" {name}"), ty: ty.clone(), mutable: false, at: None, errs: None, range: None });
            let h = h.replace(H::Take(slot, id, span)).unwrap();
            ((name.to_string(), slot), H::Bind(PatH::Bind(slot), Box::new(h)))
        };
        let mut me = me;
        if last.is_some() && me.is_some() {
            let (x, b) = hold(self, &mut me, "self", &all[0]);
            seen.extend([x]);
            binds.push(b);
        }
        for k in 0..fixed {
            if out[k].is_none() {
                let Some(e) = &defs[k] else { return err(span, format!("{} の {} がありません", d.name, names[k].0)) };
                let h = self.outside(span, (info.tps.clone(), targs.to_vec()), |s| {
                    s.scopes.push(seen.clone());
                    s.pass(e, &ps[k], k + skip, &mut passed)
                })?;
                out[k] = Some(h);
            }
            if last.is_some_and(|l| k <= l) {
                let (x, b) = hold(self, &mut out[k], &names[k].0, &ps[k]);
                seen.extend([x]);
                binds.push(b);
            }
        }
        if d.many && out[fixed].is_none() {
            out[fixed] = Some(sealed(self.many(&pos[fixed.min(pos.len())..], &ps[fixed], span)?));
        }
        let mut hs: Vec<H> = me.into_iter().chain(out.into_iter().map(Option::unwrap)).collect();
        if !binds.is_empty() {
            binds.push(hs.remove(0));
            hs.insert(0, H::Block(binds));
        }
        self.passed = passed;
        Ok(hs)
    }
    /// `1, 2, ...list` を1つの `Vec` にする。
    fn many(&mut self, args: &[Expr], t: &Ty, span: Span) -> Res<H> {
        let el = self.elem(t).expect("可変長引数の型");
        let mut parts: Vec<H> = vec![];
        for a in args {
            if let E::Spread(e) = &a.k {
                let r = self.expr(e, None)?;
                let (h, got) = self.value(r, e.span)?;
                let x = self.unref(&got);
                let Some(x) = self.elem(&x) else { return err(e.span, format!("{} は展開できません", self.show(&got))) };
                if let (Ty::Ref(_), false) = (self.inf.get(&got), self.inf.copy(&x) == Some(true)) {
                    return err_help(e.span, "借りているだけなので、中身を渡せません", "複製するなら .clone() を付けます");
                }
                if !self.fits(&x, &el) {
                    return self.mismatch(e.span, &el, &x);
                }
                parts.push(h);
            } else {
                let h = self.to(a, &el)?;
                match parts.last_mut() {
                    Some(H::List(v)) => v.push(h),
                    _ => parts.push(H::List(vec![h])),
                }
            }
        }
        Ok(parts.into_iter().reduce(|a, z| H::Method(M::Cat, vec![a, z], span)).unwrap_or(H::List(vec![])))
    }

    // ---- From ----
    /// `x.into()`。求められた型の `from` から、x の型のものを使う
    pub fn into(&mut self, x: &Expr, want: Option<&Ty>, span: Span) -> Res<R> {
        let mut t = want.map(|t| self.inf.get(t));
        while let Some(Ty::Opt(x)) = &t {
            t = Some(self.inf.get(x));
        }
        let (i, a) = match t {
            Some(Ty::Adt(i, a)) => (i, a),
            Some(Ty::Var(_)) | None => return err_help(span, "どの型に変えるのかわかりません", "let b: 型 = x.into(); のように書きます"),
            Some(t) => {
                let v = self.prim_from(&t);
                if v.is_empty() {
                    return err_help(span, format!("{} に From がありません", self.show(&t)), format!("impl From<..> for {} を書きます", self.show(&t)));
                }
                let c: Vec<Cand> = v.iter().map(|(id, a)| Cand { id: *id, owner: a.clone(), me: None }).collect();
                let args = std::slice::from_ref(x);
                let (id, a) = v[self.choose(&c, &[], args, "from", span)?].clone();
                let targs = self.fn_args(id, a, &[], span)?;
                let (ps, r) = self.sig_of(id, &targs);
                let hs = self.args_for(id, &targs, &ps, None, args, span)?;
                return Ok(val(self.call_h(id, targs, hs, span), r));
            }
        };
        let v = self.conversions_to(i);
        if v.is_empty() {
            return err_help(span, format!("{} に From がありません", self.show(&Ty::Adt(i, a))), "@from(..) を付けるか、impl From<..> for .. を書きます");
        }
        let v: Vec<Cand> = v.into_iter().map(|id| Cand { id, owner: a.to_vec(), me: None }).collect();
        let args = std::slice::from_ref(x);
        let id = v[self.choose(&v, &[], args, "from", span)?].id;
        let targs = self.fn_args(id, a.to_vec(), &[], span)?;
        let (ps, r) = self.sig_of(id, &targs);
        let hs = self.args_for(id, &targs, &ps, None, args, span)?;
        Ok(val(self.call_h(id, targs, hs, span), r))
    }
    /// この型の、`From` の関数。
    fn conversions_to(&self, i: usize) -> Vec<usize> {
        let a = &self.ts.adts[i];
        let from: Vec<usize> = a.traits.iter().filter(|k| self.inf.traits[**k].starts_with("From<")).flat_map(|k| self.ts.traits[*k].statics.iter().map(|s| s.1)).collect();
        let all = a.statics.get("from").cloned().unwrap_or_default();
        all.into_iter().filter(|f| from.iter().any(|g| self.sigs[*g].0 == self.sigs[*f].0)).collect()
    }
    /// 許可された変換のうち、型がぴったり合うもの。1段だけ
    pub fn auto_from(&mut self, got: &Ty, want: &Ty) -> Option<(usize, Vec<Ty>, Ty)> {
        let Ty::Adt(i, a) = self.inf.get(want) else { return None };
        let open = matches!(self.inf.get(got), Ty::IVar(_));
        let got = self.inf.full(got);
        let v = if self.allow_into { self.conversions_to(i) } else { self.ts.adts[i].implicit.clone() };
        let v: Vec<(usize, Ty)> = v.into_iter().map(|f| (f, self.sigs[f].0[0].subst(&a))).collect();
        // 型を書いていない整数は、整数から変えるものが1つだけなら、それを使う
        let ints: Vec<_> = v.iter().filter(|x| matches!(x.1, Ty::Int(_))).collect();
        let hit = if open { (ints.len() == 1).then(|| ints[0]) } else { v.iter().find(|x| x.1 == got) };
        hit.map(|(f, t)| (*f, a.to_vec(), t.clone()))
    }
}
