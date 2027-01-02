//! 関数を値として扱うものと、Map と Set。

use super::*;

impl Checker {
    // ---- クロージャ ----
    /// `|x| x + n`。外の変数は、作った時点の値を読むだけ
    pub fn closure(&mut self, ps: &[(Pat, Option<TyExpr>)], body: &Expr, span: Span, want: Option<&Ty>) -> Res<R> {
        let (wp, wr) = match want.map(|t| self.inf.get(t)) {
            Some(Ty::Fn(p, r, _)) => {
                if p.len() != ps.len() {
                    return err(span, format!("引数が {} 個の関数が必要ですが、{} 個です", p.len(), ps.len()));
                }
                (p.to_vec(), self.inf.get(&r))
            }
            _ => (ps.iter().map(|_| self.inf.var()).collect(), self.inf.var()),
        };
        let start = self.vars.len();
        let outer = std::mem::replace(&mut self.outer, start);
        let caps = std::mem::take(&mut self.caps);
        let loops = std::mem::take(&mut self.loops);
        let can_return = std::mem::replace(&mut self.can_return, true);
        let can_fail = std::mem::replace(&mut self.can_fail, true);
        let now = std::mem::take(&mut self.now);
        let hook = self.hook.take();
        let ret = std::mem::replace(&mut self.ret, wr.clone());
        let uninit = self.uninit.clone();
        let r = self.scoped(|c| {
            let mut params = vec![];
            for ((p, t), w) in ps.iter().zip(&wp) {
                if let Some(t) = t {
                    let t2 = c.ty(t)?;
                    if !c.fits(&t2, w) {
                        return c.mismatch(t.span, w, &t2);
                    }
                }
                params.push(c.pat(p, w, false)?);
            }
            Ok((params, c.to(body, &wr)?))
        });
        let now = std::mem::replace(&mut self.now, now);
        self.hook = hook;
        let fx = self.made_here(now, span);
        let (params, h) = r?;
        let used = std::mem::replace(&mut self.caps, caps);
        (self.loops, self.can_return, self.ret, self.uninit) = (loops, can_return, ret, uninit);
        self.outer = outer;
        self.can_fail = can_fail;
        // 入れ子のクロージャが使った、さらに外の変数
        self.caps.extend(used.iter().filter(|i| **i < outer));
        self.ins.lambdas.push(Lambda { caps: used.into_iter().collect(), nums: self.rts.iter().copied().filter(|i| *i < start).collect(), params, slots: self.vars.len(), body: h });
        let t = Ty::Fn(Rc::new(wp), rc(wr), fx);
        self.id(&t, span);
        Ok(val(H::Lambda(self.ins.lambdas.len() - 1), t))
    }
    /// 名前の付いた関数を、値として渡す。
    pub fn fn_value(&mut self, id: usize, span: Span) -> Res<R> {
        let targs = self.fn_args(id, vec![], &[], span)?;
        let (ps, r) = self.sig_of(id, &targs);
        // 関数を受け取る関数を値にすると、どれが渡されるかは、もうわからない
        let any = |s: &BTreeSet<usize>| s.iter().map(|i| if is_open(*i) { ANY } else { *i }).collect::<BTreeSet<_>>();
        let ps = ps.into_iter().map(|t| if let Ty::Fn(p, r, e) = t { Ty::Fn(p, r, Fx::new(any(&e.0))) } else { t }).collect();
        let fx = any(&self.fails_of(id));
        let fx = self.made_here(fx, span);
        Ok(val(H::FnVal(self.call_id(id, targs, span)), Ty::Fn(Rc::new(ps), rc(r), fx)))
    }
    /// 変数やフィールドに入っている関数を呼ぶ。
    pub fn call_value(&mut self, f: &Expr, args: &[Expr], span: Span) -> Res<R> {
        // `(|| { .. })()` は、その場に書いたのと同じ。中の ? は、ここまでしか抜けない
        if let (E::Closure(ps, body, _), true) = (&f.k, args.is_empty())
            && ps.is_empty()
        {
            let ((h, t), s) = self.inner(|c| c.val(body, None))?;
            self.raise(s, "この処理", span);
            return Ok(val(H::Inner(b(h), span), t));
        }
        let r = self.expr(f, None)?;
        let (h, t) = self.value(r, f.span)?;
        match self.unref(&t) {
            Ty::Fn(ps, r, e) => {
                let hs = self.args(&ps, args, "この関数", span)?;
                let name = if let E::Var(n) | E::Member(_, n) = &f.k { n.trim() } else { "この関数" };
                self.raise((*e.0).clone(), name, span);
                self.open_call = (!e.0.is_empty()).then_some(span);
                Ok(val(H::CallV(b(h), hs, span), (*r).clone()))
            }
            Ty::Var(_) => err_help(f.span, "どんな関数かわかりません", "|f: fn(u64) -> u64| のように型を書きます"),
            t => err(f.span, format!("関数ではなく {} なので、呼び出せません", self.show(&t))),
        }
    }

    /// 結果の型から、型の引数を決めておく。
    pub fn hint(&mut self, r: &Ty, want: &Ty) {
        if !matches!(self.inf.get(want), Ty::Ref(_) | Ty::Mut(_) | Ty::Never) {
            self.inf.unify(r, want);
        }
    }

    // ---- 並びを処理するメソッド ----
    /// `xs.filter(|x| ..)` など。並びは借りるだけ。当てはまらなければ `None`
    #[allow(clippy::too_many_arguments)]
    pub fn hof(&mut self, p: &mut Option<Place>, t: &Ty, m: &str, args: &[Expr], mutable: bool, name: &str, span: Span) -> Res<Option<R>> {
        let f = match m {
            "filter" => Some(F::Filter),
            "map" => Some(F::Map),
            "any" => Some(F::Any),
            "all" => Some(F::All),
            "position" => Some(F::Position),
            "fold" | "sort_by_key" => None,
            _ => return Ok(None),
        };
        let el = match t {
            Ty::Range(t) | Ty::Pad(t) => (**t).clone(),
            Ty::Set(t) => self.lent((**t).clone()),
            Ty::Map(k, v) => Ty::Tup(vec![self.lent((**k).clone()), self.lent((**v).clone())]),
            t => match self.elem(t) {
                Some(t) => self.lent(t),
                None => return Ok(None),
            },
        };
        let (fun, rest) = args.split_last().map_or((None, args), |(f, r)| (Some(f), r));
        let Some(fun) = fun.filter(|_| rest.len() == (m == "fold") as usize) else {
            return err_help(span, format!("{m} の引数の数が違います"), if m == "fold" { "fold(最初の値, |a, x| ..)" } else { "|x| .. を1つ渡します" });
        };
        // 関数の名前や変数を渡されたら、|x| f(x) と書いたことにする
        let made;
        let named = !matches!(fun.k, E::Closure(..));
        let (ps, body) = match &fun.k {
            E::Closure(ps, body, _) => (ps, body),
            _ => {
                let var = |n: &str| Expr { k: E::Var(n.into()), span: fun.span };
                let names: &[&str] = if m == "fold" { &[" a", " x"] } else { &[" x"] };
                let call = Expr { k: E::CallV(Box::new(fun.clone()), names.iter().map(|n| var(n)).collect()), span: fun.span };
                made = (names.iter().map(|n| (Pat { k: P::Bind((*n).into(), false), span: fun.span }, None)).collect::<Vec<_>>(), Box::new(call));
                (&made.0, &made.1)
            }
        };
        if ps.len() != rest.len() + 1 {
            return err(fun.span, format!("{m} に渡す関数の引数は {} 個です", rest.len() + 1));
        }
        let mut init = None;
        let mut acc = None;
        if let [e] = rest {
            let (h, t) = self.val(e, None)?;
            init = Some(h);
            acc = Some(t);
        }
        if m == "sort_by_key" {
            self.need_mut(mutable, name, span)?;
            if self.elem(t).is_none() {
                return err(span, format!("{} は並べ替えられません", self.show(t)));
            }
        }
        let want = match f {
            Some(F::Map) => None,
            Some(_) => Some(Ty::Bool),
            None => acc.clone(),
        };
        let ((mut hs, bh, bt), fx) = self.inner(|c| {
            let mut hs = vec![];
            for ((p, te), t) in ps.iter().zip(acc.iter().chain([&el])) {
                if let Some(te) = te {
                    let w = c.ty(te)?;
                    if !c.fits(t, &w) {
                        return c.mismatch(te.span, &w, t);
                    }
                }
                hs.push(c.pat(p, t, false)?);
            }
            if !named {
                let (bh, bt) = c.val(body, want.as_ref())?;
                return Ok((hs, bh, bt));
            }
            // 渡された関数のエラーは、そのまま外へ伝える
            let (r, all) = c.catching(body)?;
            let (bh, bt) = match &want {
                Some(w) => (c.coerce(r, w, body.span)?, w.clone()),
                None => c.value(r, body.span)?,
            };
            if all.is_empty() {
                return Ok((hs, bh, bt));
            }
            c.now.extend(all.into_iter().flat_map(|p| p.2));
            Ok((hs, H::Pass(b(bh), body.span), bt))
        })?;
        self.raise(fx, m, span);
        let px = hs.pop().unwrap();
        Ok(Some(match f {
            Some(f) => {
                let ty = match f {
                    F::Filter => Ty::Vec(rc(el)),
                    F::Map => Ty::Vec(rc(bt)),
                    F::Any | F::All => Ty::Bool,
                    F::Position => Ty::Opt(rc(USIZE)),
                };
                val(H::Hof(f, b(H::Read(p.take().unwrap())), px, b(bh), span), ty)
            }
            None if m == "fold" => val(H::Fold(b(H::Read(p.take().unwrap())), b(init.unwrap()), hs.pop().unwrap(), px, b(bh), span), acc.unwrap()),
            None => {
                self.need(&bt, "Ord", span, "大小を比べられない型です");
                val(H::SortKey(p.take().unwrap(), px, b(bh)), unit())
            }
        }))
    }

    // ---- Map と Set ----
    /// キーを探すときに渡す型。`String` のキーは、`&str` で探せる
    fn key_ty(&self, k: &Ty, span: Span) -> Res<Ty> {
        Ok(match self.inf.get(k) {
            Ty::Var(_) => return err_help(span, "キーの型が決まりません", "Map::new<String, u64>() のように書きます"),
            Ty::String => str_ref(),
            k => self.lent(k),
        })
    }
    pub fn map_lit(&mut self, v: &[(Expr, Expr)], span: Span, want: Option<&Ty>) -> Res<R> {
        let (k, t) = match want.map(|t| self.inf.get(t)) {
            Some(Ty::Map(k, t)) => ((*k).clone(), (*t).clone()),
            _ => (self.inf.var(), self.inf.var()),
        };
        let hs = v.iter().map(|(a, z)| Ok((self.to(a, &k)?, Some(self.to(z, &t)?)))).collect::<Res<_>>()?;
        self.need(&k, "Hash", span, "Map のキーにできない型です");
        Ok(val(H::MapNew(false, hs), Ty::Map(rc(k), rc(t))))
    }
    pub fn set_lit(&mut self, v: &[Expr], span: Span, want: Option<&Ty>) -> Res<R> {
        let t = match want.map(|t| self.inf.get(t)) {
            Some(Ty::Set(t)) => (*t).clone(),
            _ => self.inf.var(),
        };
        let hs = v.iter().map(|e| Ok((self.to(e, &t)?, None))).collect::<Res<_>>()?;
        self.need(&t, "Hash", span, "Set に入れられない型です");
        Ok(val(H::MapNew(true, hs), Ty::Set(rc(t))))
    }
    /// `m[k]` の場所。
    pub fn map_index(&mut self, k: &Ty, i: &Expr) -> Res<Proj> {
        let t = self.key_ty(k, i.span)?;
        Ok(Proj::Key(self.to(i, &t)?, i.span))
    }
    /// `m.entry(k).or_insert(v)`。無ければ v を足した、その場所
    pub fn entry(&mut self, m: &Expr, k: &Expr, v: &Expr, span: Span) -> Res<R> {
        let R::Pl { mut p, ty, via, mutable, name } = self.expr(m, None)? else { return err(m.span, "変数に入っている Map に使います") };
        let Ty::Map(kt, vt) = self.inf.get(&ty) else { return err(m.span, format!("{} に entry はありません", self.show(&ty))) };
        self.need_mut(mutable, &name, m.span)?;
        let (k, v) = (self.to(k, &kt)?, self.to(v, &vt)?);
        self.push_proj(&mut p, Proj::Entry(k, v), span)?;
        Ok(R::Pl { p, ty: (*vt).clone(), via, mutable, name })
    }
    #[allow(clippy::too_many_arguments)]
    pub fn map_method(&mut self, p: Place, t: &Ty, m: &str, args: &[Expr], mutable: bool, name: &str, span: Span) -> Res<R> {
        let (k, v) = match t {
            Ty::Map(k, v) => ((**k).clone(), Some((**v).clone())),
            Ty::Set(k) => ((**k).clone(), None),
            _ => unreachable!(),
        };
        let opt = |t: Ty| Ty::Opt(rc(t));
        let n = match m {
            "insert" => 1 + v.is_some() as usize,
            "get" | "contains" | "remove" => 1,
            _ => 0,
        };
        if args.len() != n {
            return err(span, format!("{m} の引数は {n} 個です"));
        }
        let (k2, r, grow) = match (m, &v) {
            ("get", Some(v)) => (M::Get, opt(self.lent(v.clone())), false),
            ("contains", _) => (M::Contains, Ty::Bool, false),
            ("keys", Some(_)) => return Ok(val(H::Method(M::Keys, vec![H::Read(p)], span), Ty::Vec(rc(self.lent(k))))),
            ("values", Some(v)) => return Ok(val(H::Method(M::Values, vec![H::Read(p)], span), Ty::Vec(rc(self.lent(v.clone()))))),
            ("count", _) => return Ok(val(H::Len(p), USIZE)),
            ("insert", Some(v)) => (M::Insert, opt(v.clone()), true),
            ("insert", None) => (M::Insert, Ty::Bool, true),
            ("remove", Some(v)) => (M::Remove, opt(v.clone()), true),
            ("remove", None) => (M::Remove, Ty::Bool, true),
            ("clear", _) => (M::Clear, unit(), true),
            _ => return err(span, format!("{} に {m} というメソッドはありません", self.show(t))),
        };
        if grow {
            self.need_mut(mutable, name, span)?;
        }
        let mut hs = vec![];
        if let Some(a) = args.first() {
            let t = if m == "insert" { k } else { self.key_ty(&k, a.span)? };
            hs.push(self.to(a, &t)?);
        }
        if let (Some(a), Some(v)) = (args.get(1), &v) {
            hs.push(self.to(a, v)?);
        }
        if grow {
            return Ok(val(H::MutMethod(k2, p, hs, span), r));
        }
        hs.insert(0, H::Read(p));
        Ok(val(H::Method(k2, hs, span), r))
    }
}
