//! 組み込みの型に足した trait。`impl Hello for u8 { .. }`
//!
//! 値の中に型の番号が無いので、どの関数を呼ぶかは、型を調べるときに決める。

use super::decl::{Bound, Named, Tp, is_method};
use super::*;

/// `impl<T> Hello for Vec<T>` の1つ分
pub struct Prim {
    tr: usize,
    /// 型の引数は `Param` のまま
    target: Ty,
    tps: Rc<Vec<Tp>>,
    bounds: Rc<Vec<Bound>>,
    /// 名前、trait の中での番号、関数
    methods: Vec<(String, usize, usize)>,
    statics: Vec<(String, usize)>,
    consts: Vec<Const>,
}

/// 標準ライブラリの `impl` の、trait の代わり
const STD: usize = usize::MAX;

/// `pat` の `Param` を埋めて `t` にできるか。まだ決まっていない型には、何でも当てはまる
fn fit(pat: &Ty, t: &Ty, a: &mut [Option<Ty>]) -> bool {
    let mut all = |v: &[(&Ty, &Ty)]| v.iter().all(|(p, t)| fit(p, t, a));
    match (pat, t) {
        (Ty::Param(i), _) => match &a[*i] {
            Some(x) => x == t,
            None => {
                a[*i] = Some(t.clone());
                true
            }
        },
        (_, Ty::Var(_)) | (Ty::Int(_), Ty::IVar(_) | Ty::Math) | (Ty::String, Ty::Str) => true,
        (Ty::Vec(p), Ty::Vec(t)) | (Ty::Deque(p), Ty::Deque(t)) | (Ty::Set(p), Ty::Set(t)) | (Ty::Opt(p), Ty::Opt(t)) | (Ty::Ref(p), Ty::Ref(t)) => all(&[(p, t)]),
        (Ty::Map(p, q), Ty::Map(t, u)) => all(&[(p, t), (q, u)]),
        (Ty::Tup(p), Ty::Tup(t)) => p.len() == t.len() && all(&p.iter().zip(t).collect::<Vec<_>>()),
        _ => pat == t,
    }
}

impl Checker {
    /// `impl` を読む。対象が自作の型なら、ここでは何もしない
    pub fn add_prim(&mut self, im: &Impl) -> Res<()> {
        let (n, span, args) = &im.target;
        if let Some(Named::Union(_)) = self.ts.names.get(n) {
            return err_help(*span, format!("{n} に trait は足せません"), "中の型ごとに書きます");
        }
        let (tps, bounds) = self.tparams(&im.tps, &[], &[])?;
        self.targs = (0..tps.len()).map(Ty::Param).collect();
        self.inf.params = tps.iter().map(|t| t.name.clone()).collect();
        (self.tps, self.bounds) = (tps.clone(), bounds.clone());
        let target = self.ty(&TyExpr { k: TyK::Name(n.clone(), args.clone()), span: *span })?;
        let free = (0..tps.len()).find(|i| !target.any(&|t| *t == Ty::Param(*i)));
        if let Some(i) = free {
            return err(im.tps[i].span, format!("{} が、{n} の中で使われていません", tps[i].name));
        }
        if let Ty::Param(_) = target {
            return err_help(*span, "どの型にも付ける impl は書けません", "型を1つずつ書きます");
        }
        // 標準ライブラリのもの
        if im.tr.0.is_empty() {
            self.self_ty = Some(target.clone());
            let mut p = Prim { tr: STD, target: target.clone(), tps, bounds, methods: vec![], statics: vec![], consts: vec![] };
            for g in &im.funcs {
                let id = self.add_fn(g, Some(target.clone()), None, false)?;
                p.methods.push((g.name.clone(), STD, id));
            }
            self.prims.push(p);
            return Ok(());
        }
        let tr = self.trait_ref(&im.tr, false)?;
        let own = |t: &Ty| t.any(&|t| matches!(t, Ty::Adt(i, _) | Ty::Dyn(i, _) if *i > fail::ORDER));
        let from = im.tr.0 == "From" && self.ts.trait_ids.iter().any(|((_, a), k)| *k == tr && a.iter().any(own));
        if self.ts.bases[tr] < self.ts.prelude && !from {
            let (k, t) = (&self.inf.traits[tr], self.show(&target));
            return err_help(im.tr.1, format!("{k} も {t} も最初からあるものなので、組み合わせは足せません"), "どちらかは、自分で宣言したものにします");
        }
        if im.implicit {
            return err_help(im.tr.1, format!("{} への変換には、@implicit をまだ付けられません", self.show(&target)), ".into() と書きます");
        }
        let blank = |n: usize| vec![None; n];
        if self.prims.iter().any(|p| p.tr == tr && (fit(&p.target, &target, &mut blank(p.tps.len())) || fit(&target, &p.target, &mut blank(tps.len())))) {
            return err(*span, format!("{} に {} は、もう付いています", self.show(&target), self.inf.traits[tr]));
        }
        self.self_ty = Some(target.clone());
        let t = self.ts.traits[tr].clone();
        for (i, g) in im.funcs.iter().enumerate() {
            let known = t.methods.iter().any(|m| m.0 == g.name) || t.statics.iter().any(|m| m.0 == g.name);
            if !known {
                return err(g.span, format!("{} に {} という関数はありません", im.tr.0, g.name));
            }
            if im.funcs[..i].iter().any(|h| h.name == g.name) {
                return err(g.span, format!("{} は2回定義されています", g.name));
            }
        }
        let mut p = Prim { tr, target: target.clone(), tps, bounds, methods: vec![], statics: vec![], consts: im.consts.clone() };
        for (name, sel, of) in t.methods.iter().cloned().chain(t.statics.iter().map(|(n, of)| (n.clone(), usize::MAX, *of))) {
            let base = self.ts.fns[of].decl.clone();
            let g = match im.funcs.iter().find(|g| g.name == name) {
                Some(g) => g,
                // 既定の本体は、この型のものとして読み直す
                None if base.body.is_some() && self.ts.fns[of].fixed.is_empty() => &*base,
                None if base.body.is_some() => return err(*span, format!("型の引数のある trait の、既定の本体はまだ使えません。{name} を書きます")),
                None => return err_help(*span, format!("{} に、{} の {name} がありません", self.show(&target), im.tr.0), format!("fn {name}(..) を書きます")),
            };
            let id = self.add_fn(g, Some(target.clone()), None, false)?;
            self.same_sig(id, of, &target)?;
            if is_method(g) { p.methods.push((name, sel, id)) } else { p.statics.push((name, id)) }
        }
        for c in &t.consts {
            if p.consts.iter().any(|d| d.name == c.name) {
                continue;
            }
            if c.val.is_none() {
                return err(*span, format!("{} に、{} の定数 {} がありません", self.show(&target), im.tr.0, c.name));
            }
            p.consts.push(c.clone());
        }
        if let Some(c) = im.consts.iter().find(|c| !t.consts.iter().any(|d| d.name == c.name)) {
            return err(c.span, format!("{} に {} という定数はありません", im.tr.0, c.name));
        }
        self.prims.push(p);
        Ok(())
    }

    /// `t` に合う `impl` と、その型の引数
    fn prims_of(&self, t: &Ty, seen: &mut Vec<usize>) -> Vec<(usize, Vec<Ty>)> {
        let t = self.inf.full(t);
        (self.prims.iter().enumerate())
            .filter_map(|(k, p)| {
                let mut a = vec![None; p.tps.len()];
                // 標準ライブラリの Vec のメソッドは、ほかの並びからも呼べる
                let t = match &t {
                    Ty::Arr(x) | Ty::Slice(x) | Ty::Deque(x) if p.tr == STD => &Ty::Vec(x.clone()),
                    t => t,
                };
                if !fit(&p.target, t, &mut a) {
                    return None;
                }
                // 中の型がまだ決まっていなければ、合うとは言えない
                let a: Vec<Ty> = a.into_iter().collect::<Option<_>>()?;
                let ok = p.bounds.iter().zip(&a).all(|(b, t)| matches!(t, Ty::Var(_)) || b.has.iter().all(|k| self.has_trait_in(t, *k, seen)));
                ok.then_some((k, a))
            })
            .collect()
    }
    pub fn prim_has(&self, t: &Ty, k: usize, seen: &mut Vec<usize>) -> bool {
        // 中の型を先に見るので、同じ型に戻ることは無い
        self.prims.iter().any(|p| p.tr == k) && self.prims_of(t, seen).iter().any(|(i, _)| self.prims[*i].tr == k)
    }
    /// 足したメソッドのうち、`name` に合うもの。`sel` があれば、その番号のもの
    fn prim_find(&self, t: &Ty, name: &str, sel: Option<usize>) -> Vec<(usize, usize, Vec<Ty>)> {
        if self.prims.is_empty() {
            return vec![];
        }
        let (tr, n) = name.split_once("::").unwrap_or(("", name));
        let mut out = vec![];
        for (k, a) in self.prims_of(t, &mut vec![]) {
            let p = &self.prims[k];
            if !tr.is_empty() && !self.trait_named(p.tr, tr) {
                continue;
            }
            out.extend(p.methods.iter().filter(|m| m.0 == n && sel.is_none_or(|s| m.1 == s)).map(|m| (k, m.2, a.clone())));
        }
        out
    }
    fn trait_named(&self, k: usize, n: &str) -> bool {
        k != STD && matches!(self.ts.names.get(n), Some(Named::Trait(j)) if self.ts.bases[k] == *j)
    }
    /// 組み込みの型のメソッドを、足した trait から探す。無ければ `None`。
    /// 同じ名前のものが最初からあれば、そちらを使う
    pub fn prim_method(&mut self, a: &Expr, t: &Ty, m: &str, ts: &[TyExpr], args: &[Expr], span: Span) -> Res<Option<R>> {
        let sel = self.recall(span);
        let mut v = self.prim_find(t, m, sel);
        if v.is_empty() && sel.is_some() {
            v = self.prim_find(t, m, None);
        }
        if v.is_empty() {
            if self.prim_other_int(t, m) {
                return err_help(span, format!("i64 に {m} というメソッドはありません"), "型を書いていない整数は i64 です。3u8 のように型を付けます");
            }
            return Ok(None);
        }
        // 標準ライブラリのものは、最初からあるメソッドと同じ
        if sel.is_none() && v.iter().any(|x| self.prims[x.0].tr == STD) {
            v.retain(|x| self.prims[x.0].tr == STD);
        } else if sel.is_none() && !m.contains("::") {
            let built_in = self.attempt(|c| {
                let r = match c.shared_method(a, t, m, args, span)? {
                    Some(r) => r,
                    None => {
                        let r = c.expr(a, None)?;
                        c.built_in(a, r, m, ts, args, span)?
                    }
                };
                Ok(matches!(r, R::Val { .. } | R::Pl { .. }))
            });
            if built_in.is_ok() {
                return Ok(None);
            }
        }
        // 型を書いていない整数は i64 と見る
        if let (Ty::IVar(_) | Ty::Math, true) = (t, v.len() > 1) {
            let i64_ = Ty::Int(IntTy::parse("i64").unwrap());
            if v.iter().any(|x| self.prims[x.0].target == i64_) {
                v.retain(|x| self.prims[x.0].target == i64_);
            }
        }
        if v.len() > 1 {
            let all: Vec<String> = v.iter().map(|x| format!("{} の {}", self.show(&self.prims[x.0].target), self.inf.traits[self.prims[x.0].tr])).collect();
            return err_help(span, format!("{m} の候補が2つ以上あります: {}", all.join("、")), "x.Trait::名前(..) と書くか、変数に型を書きます");
        }
        let (k, f, targs) = v.remove(0);
        let target = self.prims[k].target.subst(&targs);
        let r = self.expr(a, None)?;
        let r = match (r, t) {
            (r, Ty::IVar(_) | Ty::Math) => {
                let (h, t) = self.value(r, a.span)?;
                let h = self.coerce(val(h, t), &target, a.span)?;
                val(h, target.clone())
            }
            (r, _) => r,
        };
        match (self.inf.get(t), &target) {
            (Ty::Arr(x) | Ty::Slice(x) | Ty::Deque(x), Ty::Vec(y)) => self.inf.unify(&x, y),
            _ => self.inf.unify(t, &target),
        };
        let targs = self.fn_args(f, targs, ts, span)?;
        let (ps, ret) = self.sig_of(f, &targs);
        let (pre, me) = self.receiver(r, f, m, span)?;
        let hs = self.args_for(f, &targs, &ps, Some(me), args, span)?;
        let h = self.call_h(f, targs, hs, span);
        Ok(Some(val(if let Some(p) = pre { H::Block(vec![p, h]) } else { h }, ret)))
    }
    /// 組み込みの型 `t` への `From` の関数と、型の引数
    pub fn prim_from(&self, t: &Ty) -> Vec<(usize, Vec<Ty>)> {
        let from = |k: usize| self.trait_named(self.prims[k].tr, "From");
        self.prims_of(t, &mut vec![]).into_iter().filter(|x| from(x.0)).map(|(k, a)| (self.prims[k].statics[0].1, a)).collect()
    }
    /// 型を書いていない整数に、`i64` 以外にだけ足したメソッドを使ったか
    pub fn prim_other_int(&self, t: &Ty, m: &str) -> bool {
        matches!(t, Ty::IVar(_)) && self.prims.iter().any(|p| matches!(p.target, Ty::Int(_)) && p.methods.iter().any(|x| x.0 == m))
    }
    /// `u8` や `Vec` を、`u8::f()` の `u8` として読む
    pub fn prim_path(&mut self, q: &str) -> Option<Ty> {
        if self.prims.is_empty() {
            return None;
        }
        let v = |c: &mut Self| rc(c.inf.var());
        Some(match q {
            "f64" => Ty::F64,
            "bool" => Ty::Bool,
            "char" => Ty::Char,
            "String" => Ty::String,
            "Vec" => Ty::Vec(v(self)),
            "Deque" => Ty::Deque(v(self)),
            "Set" => Ty::Set(v(self)),
            "Option" => Ty::Opt(v(self)),
            "Map" => Ty::Map(v(self), v(self)),
            _ => Ty::Int(IntTy::parse(q)?),
        })
    }
    /// `u8::create()`。無ければ `None`
    pub fn prim_static(&mut self, t: &Ty, f: &str, ts: &[TyExpr], args: &[Expr], span: Span) -> Res<Option<R>> {
        let mut v = vec![];
        let of = self.recall(span);
        for (k, a) in self.prims_of(t, &mut vec![]) {
            // T::create() だったなら、選んであった trait の関数を使う
            let mine = of.is_none_or(|of| self.ts.traits[self.prims[k].tr].statics.iter().any(|s| s.1 == of));
            v.extend(self.prims[k].statics.iter().filter(|s| s.0 == f && mine).map(|s| (k, s.1, a.clone())));
        }
        if v.len() > 1 {
            return err(span, format!("{}::{f} の候補が2つ以上あります", self.show(t)));
        }
        let Some((k, id, targs)) = v.pop() else { return Ok(None) };
        self.inf.unify(t, &self.prims[k].target.subst(&targs));
        let targs = self.fn_args(id, targs, ts, span)?;
        let (ps, r) = self.sig_of(id, &targs);
        let hs = self.args_for(id, &targs, &ps, None, args, span)?;
        Ok(Some(val(self.call_h(id, targs, hs, span), r)))
    }
    /// `u8::NAME`
    pub fn prim_const(&mut self, t: &Ty, n: &str, span: Span) -> Res<Option<R>> {
        let found = self.prims_of(t, &mut vec![]).into_iter().find_map(|(k, a)| {
            let p = &self.prims[k];
            p.consts.iter().find(|c| c.name == n).map(|c| (c.clone(), (p.tps.clone(), a)))
        });
        Ok(match found {
            Some((c, env)) => Some(self.use_const(&c, env, span)?),
            None => None,
        })
    }
}
