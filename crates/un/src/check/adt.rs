//! struct、enum、union、trait の値を使う側。
//! 値の作成、フィールド、メソッド、演算子、子への変換、パターン。

use super::decl::*;
use super::*;

/// 値の種類。組の `match` が、全部の場合を受けているかを調べるのに使う
enum Case {
    Bool(bool),
    Some,
    None,
    Name(String),
    Ty(Ty),
    /// この範囲の整数か文字
    Int(i128, i128),
    All,
}
/// 端を省いた範囲の、終わりの無い側
pub const END: i128 = 1 << 126;

/// 呼ぶ相手。
#[derive(Clone, Copy)]
enum Target {
    /// 実行時の型で決まる。メソッドの番号と、型を調べるための関数
    Virt(usize, usize),
    Fixed(usize),
}

impl Checker {
    // ---- 型の関係 ----
    /// 宣言した型の名前。`args` は型の引数で、関数の中では省ける
    pub fn named(&mut self, n: &str, args: Vec<Ty>, span: Span) -> Res<Option<Ty>> {
        let no_args = |c: &Self| if args.is_empty() { Ok(()) } else { err(span, format!("{n}<{}> の型の引数は要りません", args.iter().map(|t| c.show(t)).collect::<Vec<_>>().join(", "))) };
        Ok(match self.ts.names.get(n).cloned() {
            Some(Named::Adt(i)) => {
                let args = self.adt_args(i, args, span)?;
                Some(Ty::Adt(i, Rc::new(args)))
            }
            Some(Named::Trait(_)) => return err_help(span, format!("{n} は trait なので、そのままでは型になりません"), format!("&dyn {n} のように書きます")),
            Some(Named::Union(t)) => {
                no_args(self)?;
                self.ts.depth += 1;
                if self.ts.depth > 50 {
                    return err(span, format!("{n} の定義が、自分自身を含んでいます"));
                }
                let t = self.ty(&t);
                self.ts.depth -= 1;
                Some(t?)
            }
            None => None,
        })
    }
    /// 数の引数に変数を書いたとき、その変数の型がまだ決まっていなければ、ここで決まる。
    pub fn num_vars(&mut self, tps: &[Tp], args: &[Ty]) {
        for (p, a) in tps.iter().zip(args) {
            if let (Some(n), Ty::Rt(i)) = (&p.num, a) {
                let t = self.vars[*i].ty.clone();
                if let Ty::IVar(_) = self.inf.get(&t) {
                    self.inf.unify(&t, n);
                }
            }
        }
    }
    fn adt_args(&mut self, i: usize, args: Vec<Ty>, span: Span) -> Res<Vec<Ty>> {
        let a = &self.ts.adts[i];
        let (n, want) = (a.name.clone(), a.tps.len());
        let args = if args.is_empty() && want > 0 {
            if !self.infer_args {
                let ps = a.tps.iter().map(|t| t.name.clone()).collect::<Vec<_>>().join(", ");
                return err_help(span, format!("{n} の型の引数がありません"), format!("{n}<{ps}> のように書きます"));
            }
            (0..want).map(|_| self.inf.var()).collect()
        } else if args.len() != want {
            return err(span, format!("{n} の型の引数は {want} 個ですが、{} 個書いています", args.len()));
        } else {
            args
        };
        self.num_vars(&self.ts.adts[i].tps.clone(), &args);
        if want > 0 {
            self.push_need(inst::What::Args(i, Rc::new(args.clone()), span));
        }
        Ok(args)
    }
    pub fn dyn_ty(&mut self, t: &TyExpr) -> Res<Ty> {
        let TyK::Name(n, a) = &t.k else { return err(t.span, "dyn の後には、struct か trait の名前を書きます") };
        match self.ts.names.get(n) {
            Some(Named::Trait(_)) => Ok(Ty::DynT(self.trait_ref(&(n.clone(), t.span, a.clone()), false)?)),
            Some(&Named::Adt(i)) if !self.ts.adts[i].is_enum => {
                let a = a.iter().map(|t| self.ty(t)).collect::<Res<_>>()?;
                Ok(Ty::Dyn(i, Rc::new(self.adt_args(i, a, t.span)?)))
            }
            _ => err(t.span, "dyn の後には、struct か trait の名前を書きます"),
        }
    }
    pub fn union_ty(&mut self, v: &[TyExpr], span: Span) -> Res<Ty> {
        let mut out: Vec<Ty> = vec![];
        for t in v {
            match self.ty(t)? {
                Ty::Union(v) => out.extend(v.iter().cloned()),
                t => out.push(t),
            }
        }
        // 親子が重なったら、親にまとめる
        let all = out.clone();
        for c in &all {
            for p in &all {
                if let (Ty::Adt(a, _), Ty::Adt(z, _)) = (c, p)
                    && a != z
                    && self.is_child(*a, *z)
                {
                    if !self.ts.adts[*z].sealed {
                        return err_help(span, format!("{} は {} の子です", self.show(c), self.show(p)), format!("dyn {} と書けば、どちらも入ります", self.show(p)));
                    }
                    out.retain(|t| t != c);
                }
            }
        }
        if let Some(t) = out.iter().find(|t| matches!(t, Ty::Ref(_) | Ty::Mut(_) | Ty::Str | Ty::Slice(_))) {
            return err(span, format!("| で並べられるのは、所有する型だけです。{} は入れられません", self.show(t)));
        }
        let mut named: Vec<(String, Ty)> = out.into_iter().map(|t| (self.show(&t), t)).collect();
        named.sort_by(|a, b| a.0.cmp(&b.0));
        named.dedup_by(|a, b| a.1 == b.1);
        Ok(if named.len() == 1 { named.pop().unwrap().1 } else { Ty::Union(Rc::new(named.into_iter().map(|x| x.1).collect())) })
    }
    /// `c` は `p` か、その子孫か
    pub fn is_child(&self, c: usize, p: usize) -> bool {
        let mut c = Some(c);
        while let Some(i) = c {
            if i == p {
                return true;
            }
            c = self.ts.adts[i].parent.as_ref().map(|p| p.0);
        }
        false
    }
    /// `got` の値を、そのまま `want` として扱えるか(同じ型のときは false)。
    pub fn sub(&self, got: &Ty, want: &Ty) -> bool {
        let up = |c: usize, a: &[Ty], p: usize, z: &[Ty]| self.lift(c, a, p).is_some_and(|a| a.iter().zip(z).all(|(x, y)| self.inf.full(x) == self.inf.full(y)));
        match (got, want) {
            (Ty::Adt(c, a), Ty::Adt(p, z)) => c != p && self.ts.adts[*p].sealed && up(*c, a, *p, z),
            (Ty::Adt(c, a) | Ty::Dyn(c, a), Ty::Dyn(p, z)) => got != want && up(*c, a, *p, z),
            (Ty::Adt(c, _) | Ty::Dyn(c, _), Ty::DynT(t)) => self.ts.adts[*c].traits.contains(t),
            (Ty::Param(k), Ty::DynT(t)) => self.bounds[*k].has.contains(t) || self.bounds[*k].sup.as_ref().is_some_and(|s| self.sub(s, want)),
            (Ty::Param(k), Ty::Dyn(..)) => self.bounds[*k].sup.as_ref().is_some_and(|s| matches!((s, want), (Ty::Adt(c, a), Ty::Dyn(p, z)) if up(*c, a, *p, z))),
            _ => false,
        }
    }
    /// 子から親へ変えるとき、まだ決まっていない型の引数を、親の側に合わせておく。
    pub fn match_up(&mut self, got: &Ty, want: &Ty) {
        if let (Ty::Adt(c, a) | Ty::Dyn(c, a), Ty::Adt(p, z) | Ty::Dyn(p, z)) = (got, want)
            && c != p
            && let Some(l) = self.lift(*c, a, *p)
        {
            self.inf.unify_all(&l, z);
        }
    }
    /// 実際の値が、子かもしれない型か。
    pub fn may_be_child(&self, t: &Ty) -> bool {
        matches!(self.inf.get(t), Ty::Adt(i, _) if !self.ts.adts[i].kids.is_empty())
    }
    /// union に入れるときの包みの番号。
    fn case(&mut self, t: &Ty) -> usize {
        let t = self.inf.full(t);
        if let Some((_, c)) = self.ts.cases.iter().find(|c| c.0 == t) {
            return *c;
        }
        let id = self.con_id();
        self.ts.cases.push((t, id));
        id
    }
    /// union の型に合わせる。合う型が無ければ `None`
    pub fn into_union(&mut self, r: R, ms: &[Ty], span: Span) -> Res<Result<H, R>> {
        let (R::Val { ty, .. } | R::Pl { ty, .. }) = &r;
        let ty = self.inf.get(ty);
        let lit = matches!(r, R::Val { lit: true, .. });
        if let Ty::Union(v) = &ty {
            // 一部から全体へ。包みは型ごとに同じなので、そのまま使える
            return if v.iter().all(|t| ms.contains(&self.inf.full(t))) { Ok(Ok(self.raw(r, span)?.0)) } else { Ok(Err(r)) };
        }
        let ints: Vec<&Ty> = ms.iter().filter(|t| matches!(t, Ty::Int(_))).collect();
        let m = match &ty {
            Ty::IVar(_) if ints.len() == 1 => Some(ints[0].clone()),
            Ty::IVar(_) if ints.len() > 1 => return err_help(span, "どの整数の型かわかりません", "5u64 のように型を付けます"),
            Ty::Ref(_) if lit => ms.iter().find(|t| **t == Ty::String).cloned(),
            t => ms.iter().find(|m| *m == t).or_else(|| ms.iter().find(|m| self.sub(t, m))).cloned(),
        };
        let Some(m) = m else { return Ok(Err(r)) };
        let h = self.coerce(r, &m, span)?;
        Ok(Ok(H::Obj(self.case_con(&m), vec![(0, h)])))
    }
    /// union の包みの作り方。
    pub fn case_con(&mut self, m: &Ty) -> usize {
        let con = Con { id: self.case(m), ty: None, adt: usize::MAX, name: self.show(m), shape: Shape::Case, nums: 0 };
        self.ins.objs.push(Some((Rc::new(con), vec![])));
        self.ins.objs.len() - 1
    }

    // ---- 値を作る ----
    /// 定数や既定値のように、周りの変数が見えない所の式を読む。`env` は、書いてある宣言の型の引数
    pub fn outside<X>(&mut self, span: Span, env: (Rc<Vec<Tp>>, Vec<Ty>), f: impl FnOnce(&mut Self) -> Res<X>) -> Res<X> {
        self.ts.depth += 1;
        if self.ts.depth > 50 {
            return err(span, "定数か既定値が、自分自身を使っています");
        }
        let env = self.set_env(env.0, env.1);
        let scopes = std::mem::replace(&mut self.scopes, vec![HashMap::new()]);
        let loops = std::mem::take(&mut self.loops);
        let old = (self.can_return, self.can_fail);
        (self.can_return, self.can_fail) = (false, false);
        let r = f(self);
        (self.scopes, self.loops) = (scopes, loops);
        (self.can_return, self.can_fail) = old;
        self.restore_env(env);
        self.ts.depth -= 1;
        r
    }
    pub fn use_const(&mut self, c: &Const, env: (Rc<Vec<Tp>>, Vec<Ty>), span: Span) -> Res<R> {
        let Some(e) = &c.val else { return err(span, format!("{} の値がありません", c.name)) };
        self.outside(span, env, |s| {
            let t = s.ty(&c.ty)?;
            let h = s.to(e, &t)?;
            Ok(val(s.ranged(&c.ty, h)?, t))
        })
    }
    /// 型の名前から、番号と型の引数。引数を書いていなければ、後で決まる
    fn adt_named(&mut self, n: &str, args: Vec<Ty>, span: Span) -> Res<(usize, Vec<Ty>)> {
        let t = if n == "Self" { self.self_ty.clone() } else { self.named(n, args, span)? };
        match t {
            Some(Ty::Adt(i, a)) => Ok((i, a.to_vec())),
            Some(t) => err(span, format!("{} の値は、この書き方では作れません", self.show(&t))),
            None => err(span, format!("{n} という型はありません")),
        }
    }
    /// 求められた型から、enum を取り出す。`.Wolf` 用
    fn wanted_enum(&self, want: Option<&Ty>, name: &str, span: Span) -> Res<(usize, Vec<Ty>)> {
        let mut t = want.map(|t| self.inf.get(t));
        loop {
            match t {
                Some(Ty::Ref(x) | Ty::Opt(x)) => t = Some(self.inf.get(&x)),
                Some(Ty::Adt(i, a)) if self.ts.adts[i].is_enum => return Ok((i, a.to_vec())),
                _ => return err_help(span, format!(".{name} が、どの enum の値かわかりません"), format!("型の名前::{name} と書きます")),
            }
        }
    }
    fn variant(&self, i: usize, name: &str, span: Span) -> Res<usize> {
        match self.ts.adts[i].variants.iter().position(|v| v.name == name) {
            Some(k) => Ok(k),
            None => err(span, format!("{} に {name} という値はありません", self.ts.adts[i].name)),
        }
    }
    /// 型の引数を入れたフィールド。
    fn fields_of(&self, i: usize, v: Option<usize>, args: &[Ty]) -> Vec<FieldT> {
        let a = &self.ts.adts[i];
        let fs = v.map_or(&a.fields, |k| &a.variants[k].fields);
        fs.iter().map(|f| FieldT { ty: f.ty.subst(args), ..f.clone() }).collect()
    }
    /// `Length::Meter(1.5)` と `.Meter(1.5)`
    fn variant_value(&mut self, (i, targs): (usize, Vec<Ty>), name: &str, args: &[Expr], span: Span) -> Res<R> {
        let k = self.variant(i, name, span)?;
        let fields = self.fields_of(i, Some(k), &targs);
        if self.ts.adts[i].variants[k].named {
            return err_help(span, format!("{name} は {{ }} で作ります"), format!("{name} {{ {} }}", fields.iter().map(|f| format!("{}: ..", f.name)).collect::<Vec<_>>().join(", ")));
        }
        if fields.len() != args.len() {
            return err(span, format!("{name} の中身は {} 個ですが、{} 個渡しています", fields.len(), args.len()));
        }
        let mut hs = vec![];
        for (n, (a, f)) in args.iter().zip(&fields).enumerate() {
            hs.push((n, self.field_value(f, a, i, &targs)?));
        }
        Ok(val(self.obj_h(i, Some(k), targs.clone(), hs, span), Ty::Adt(i, Rc::new(targs))))
    }
    /// フィールドに入れる値。`i<args>` は、作っている型
    fn field_value(&mut self, f: &FieldT, e: &Expr, i: usize, args: &[Ty]) -> Res<H> {
        let h = self.to(e, &f.ty)?;
        if !has_len(&f.expr) && !has_range(&f.expr) {
            return Ok(h);
        }
        // `[u8; 3]` のフィールドなら長さも、`[usize<0..n>; n]` なら範囲も調べる
        let env = self.field_env(f, i, args);
        self.outside(f.expr.span, env, |s| {
            let h = s.lens(&f.expr, h)?;
            s.all_in(&f.expr, h, e.span)
        })
    }
    pub fn field_env(&self, f: &FieldT, i: usize, args: &[Ty]) -> (Rc<Vec<Tp>>, Vec<Ty>) {
        (self.ts.adts[f.owner].tps.clone(), self.lift(i, args, f.owner).unwrap_or_default())
    }
    pub fn dot(&mut self, name: &str, args: &[Expr], span: Span, want: Option<&Ty>) -> Res<R> {
        let i = self.wanted_enum(want, name, span)?;
        self.variant_value(i, name, args, span)
    }
    /// `User { name, age: 20, ..v }`
    #[allow(clippy::too_many_arguments)]
    pub fn new_value(&mut self, q: Option<&str>, name: &str, ts: &[TyExpr], inits: &[(String, Span, Expr)], base: Option<&Expr>, span: Span, want: Option<&Ty>) -> Res<R> {
        let ts = ts.iter().map(|t| self.ty(t)).collect::<Res<Vec<_>>>()?;
        let (i, args, v) = match q {
            None => {
                let (i, args) = self.adt_named(name, ts, span)?;
                // 求められた型がわかっていれば、型の引数をそこから決める
                if let Some(Ty::Adt(j, a)) = want.map(|t| self.inf.get(t))
                    && i == j
                {
                    self.inf.unify_all(&args, &a);
                }
                let a = &self.ts.adts[i];
                if a.is_enum {
                    return err(span, format!("{name} は enum なので、{name}::値 の形で作ります"));
                }
                if a.sealed {
                    return err_help(span, format!("{} は @sealed なので、直接は作れません", a.name), "子のどれかを作ります");
                }
                if let Some(n) = self.unwritten(i) {
                    return err(span, format!("{} は {n} の本体が無いので、直接は作れません", a.name));
                }
                (i, args, None)
            }
            Some(q) => {
                let (i, args) = if q.is_empty() { self.wanted_enum(want, name, span)? } else { self.adt_named(q, vec![], span)? };
                let k = self.variant(i, name, span)?;
                if !self.ts.adts[i].variants[k].named {
                    return err(span, format!("{name} に {{ }} は付きません"));
                }
                (i, args, Some(k))
            }
        };
        let fields = self.fields_of(i, v, &args);
        let (mut out, mut pre, mut done) = (vec![], vec![], vec![false; fields.len()]);
        for (n, s, e) in inits {
            let Some(k) = fields.iter().position(|f| f.name == *n) else { return err(*s, format!("{name} に {n} というフィールドはありません")) };
            if std::mem::replace(&mut done[k], true) {
                return err(*s, format!("{n} を2回書いています"));
            }
            self.can_see(&fields[k], *s)?;
            let h = self.field_value(&fields[k], e, i, &args)?;
            out.push((k, h));
        }
        if let Some(e) = base {
            let (h, t) = self.val(e, None)?;
            let t = self.inf.get(&t);
            let n = match &t {
                Ty::Adt(p, pa) if q.is_none() && self.lift(i, &args, *p).is_some_and(|a| self.inf.unify_all(&a, pa)) => self.ts.adts[*p].fields.len(),
                t => return err(e.span, format!(".. の後には {name} か、その親の値を書きます。これは {} です", self.show(t))),
            };
            let slot = self.temp(t, e.span);
            pre.push(H::Bind(PatH::Bind(slot), b(h)));
            for k in (0..n).filter(|k| !done[*k]) {
                out.push((k, H::Read(Place { root: Root::Slot(slot, e.span), proj: vec![Proj::Field(k)] })));
            }
            done[..n].fill(true);
        }
        for (k, f) in fields.iter().enumerate().filter(|(k, _)| !done[*k]) {
            let Some(e) = &f.default else {
                let m = format!("{name} の {} がありません", f.name);
                return if f.pri && !self.sees(f) {
                    err_help(span, m, format!("見えないフィールドなので、..{}::new(..) のように、親の値から埋めます", self.ts.adts[f.owner].name))
                } else {
                    err(span, m)
                };
            };
            let env = self.field_env(f, i, &args);
            let h = self.outside(span, env, |s| s.field_value(f, e, i, &args))?;
            out.push((k, h));
        }
        let h = self.obj_h(i, v, args.clone(), out, span);
        pre.push(h);
        Ok(val(if pre.len() == 1 { pre.pop().unwrap() } else { H::Block(pre) }, Ty::Adt(i, Rc::new(args))))
    }
    fn temp(&mut self, ty: Ty, span: Span) -> usize {
        self.id(&ty, span);
        self.vars.push(Var { name: String::new(), ty, mutable: true, at: None, errs: None, range: None });
        self.vars.len() - 1
    }
    fn sees(&self, f: &FieldT) -> bool {
        !f.pri || self.owner == Some(f.owner)
    }
    fn can_see(&self, f: &FieldT, span: Span) -> Res<()> {
        if self.sees(f) { Ok(()) } else { err(span, format!("{} は pri なので、{} の外からは見えません", f.name, self.ts.adts[f.owner].name)) }
    }

    // ---- フィールドとメソッド ----
    /// `T: Animal` の `T` は、`Animal` として見る。
    fn as_sup(&self, t: &Ty) -> Ty {
        match t {
            Ty::Param(k) => self.bounds[*k].sup.clone().unwrap_or(t.clone()),
            t => t.clone(),
        }
    }
    /// `u.name` の番号と型。struct でなければ `None`
    pub fn field(&self, t: &Ty, name: &str, span: Span) -> Res<Option<(usize, Ty)>> {
        let t = &self.as_sup(t);
        let (Ty::Adt(i, args) | Ty::Dyn(i, args)) = t else {
            if let Ty::DynT(_) | Ty::Param(_) = t {
                return err(span, format!("{} からは、フィールドは見えません", self.show(t)));
            }
            return Ok(None);
        };
        let a = &self.ts.adts[*i];
        if let Some(k) = a.fields.iter().position(|f| f.name == name) {
            self.can_see(&a.fields[k], span)?;
            return Ok(Some((k, a.fields[k].ty.subst(args))));
        }
        if a.vt.keys().any(|s| self.ts.sels[*s] == name) {
            return err_help(span, format!("{name} はメソッドです"), format!("{name}() と書きます"));
        }
        err(span, format!("{} に {name} というフィールドはありません", a.name))
    }
    pub fn has_methods(t: &Ty) -> bool {
        matches!(t, Ty::Adt(..) | Ty::Dyn(..) | Ty::DynT(_) | Ty::Param(_))
    }
    fn trait_methods(&self, k: usize, name: &str) -> Vec<Target> {
        self.ts.traits[k].methods.iter().filter(|m| m.0 == name).map(|(_, s, f)| Target::Virt(*s, *f)).collect()
    }
    /// 名前の合うメソッドを、優先する順のまとまりで返す。無ければエラー
    fn find_methods(&self, t: &Ty, name: &str, span: Span) -> Res<Vec<Vec<Target>>> {
        let none = || err(span, format!("{} に {name} というメソッドはありません", self.show(t)));
        let some = |v: Vec<Target>| if v.is_empty() { none() } else { Ok(vec![v]) };
        match t {
            Ty::DynT(k) => return some(self.trait_methods(*k, name)),
            // 型の引数には、条件に書いたものだけがある
            Ty::Param(k) => {
                let b = &self.bounds[*k];
                let (x, n) = name.split_once("::").unwrap_or(("", name));
                let mut v: Vec<Target> = b.has.iter().filter(|k| x.is_empty() || self.inf.traits[**k] == x).flat_map(|k| self.trait_methods(*k, n)).collect();
                let mut rest = vec![];
                if let Some(s) = &b.sup
                    && let Ok(mut m) = self.find_methods(s, name, span)
                {
                    v.append(&mut m.remove(0));
                    rest = m;
                }
                if v.is_empty() {
                    return err_help(span, format!("{} に {name} というメソッドがあるとは限りません", self.show(t)), format!("<{} has ..> のように、使う trait を書きます", self.show(t)));
                }
                rest.insert(0, v);
                return Ok(rest);
            }
            _ => {}
        }
        let (Ty::Adt(i, _) | Ty::Dyn(i, _)) = t else { return none() };
        if let Some((x, n)) = name.split_once("::") {
            // d.Cry::cry() のように、どちらのものかを書いたとき
            let vt = &self.ts.adts[*i].vt;
            let v: Vec<Target> = match self.ts.names.get(x) {
                Some(Named::Trait(k)) if self.ts.adts[*i].traits.contains(k) => self.ts.traits[*k].methods.iter().filter(|m| m.0 == n).map(|(_, s, _)| Target::Virt(*s, vt[s])).collect(),
                Some(Named::Adt(p)) if self.is_child(*i, *p) => {
                    let v = self.ranked(*p, n, span)?;
                    if !v.is_empty() {
                        return Ok(v.into_iter().map(|v| v.into_iter().map(|(s, _)| Target::Virt(s, vt[&s])).collect()).collect());
                    }
                    vec![]
                }
                _ => return err(span, format!("{} は {x} を持っていません", self.show(t))),
            };
            return if v.is_empty() { err(span, format!("{x} に {n} というメソッドはありません")) } else { Ok(vec![v]) };
        }
        let all = self.ranked(*i, name, span)?;
        if all.is_empty() {
            return if self.ts.adts[*i].statics.contains_key(name) { err_help(span, format!("{name} は self を取らない関数です"), format!("{}::{name}(..) と書きます", self.ts.adts[*i].name)) } else { none() };
        }
        Ok(all.into_iter().map(|v| v.into_iter().map(|(s, f)| Target::Virt(s, f)).collect()).collect())
    }
    /// `picks` を優先する順に分ける。その型自身の本体に書いたものが最優先
    fn ranked(&self, i: usize, name: &str, span: Span) -> Res<Vec<Vec<(usize, usize)>>> {
        let (mine, rest): (Vec<_>, Vec<_>) = self.picks(i, name, span)?.into_iter().partition(|(_, f)| self.ts.fns[*f].body_of == Some(i));
        Ok([mine, rest].into_iter().filter(|v| !v.is_empty()).collect())
    }
    /// 名前の合うメソッドの番号と関数。同じ関数は1つにまとめる
    fn picks(&self, i: usize, name: &str, span: Span) -> Res<Vec<(usize, usize)>> {
        let mut v: Vec<(usize, usize)> = self.ts.adts[i].vt.iter().filter(|(s, _)| self.ts.sels[**s] == name).map(|(s, f)| (*s, *f)).collect();
        v.sort();
        // 親の pri は、親の中でだけ見える
        let all = v.len();
        v.retain(|(_, f)| !self.ts.fns[*f].decl.attrs.pri || self.owner == self.ts.fns[*f].body_of);
        if v.is_empty() && all > 0 {
            return err(span, format!("{name} は pri なので、外からは呼べません"));
        }
        let mut seen = vec![];
        v.retain(|(_, f)| !seen.contains(f) && {
            seen.push(*f);
            true
        });
        Ok(v)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn user_method(&mut self, r: R, t: &Ty, name: &str, ts: &[TyExpr], args: &[Expr], span: Span, want_super: bool) -> Res<R> {
        let known = self.recall(span).filter(|_| !want_super).and_then(|s| match t {
            Ty::Adt(i, _) | Ty::Dyn(i, _) => self.ts.adts[*i].vt.get(&s).map(|f| Target::Virt(s, *f)),
            _ => None,
        });
        let tiers = if let Some(k) = known {
            vec![vec![k]]
        } else if want_super {
            let Some((p, _)) = self.owner.and_then(|i| self.ts.adts[i].parent.clone()) else { return err(span, "super は、継承した struct のメソッドの中だけで使えます") };
            let v = self.ranked(p, name, span)?;
            if v.is_empty() {
                return err(span, format!("親に {name} というメソッドはありません"));
            }
            v.into_iter().map(|v| v.into_iter().map(|(_, f)| Target::Fixed(f)).collect()).collect()
        } else {
            self.find_methods(t, name, span)?
        };
        let sup = self.as_sup(t);
        let owner_of = |c: &Self, f: usize| match (c.ts.fns[f].owner, &sup) {
            (Some(o), Ty::Adt(i, a) | Ty::Dyn(i, a)) => c.lift(*i, a, o).unwrap_or_default(),
            _ => vec![],
        };
        let one = tiers.iter().map(Vec::len).sum::<usize>() == 1;
        let (mut target, mut first) = (None, None);
        for v in &tiers {
            let c: Vec<Cand> = v.iter().map(|(Target::Virt(_, f) | Target::Fixed(f))| Cand { id: *f, owner: owner_of(self, *f), me: matches!(t, Ty::Param(_)).then(|| t.clone()) }).collect();
            if one {
                target = Some(v[0]);
                break;
            }
            match self.choose_strict(&c, ts, args, name, span) {
                Ok(k) => {
                    target = Some(v[k]);
                    break;
                }
                Err(e) => {
                    first.get_or_insert(e);
                }
            }
        }
        let Some(target) = target else { return Err(first.unwrap()) };
        if let Target::Virt(s, _) = target {
            self.remember(span, s);
        }
        let (Target::Virt(_, f) | Target::Fixed(f)) = target;
        if want_super && self.ts.fns[f].decl.body.is_none() {
            return err(span, format!("親の {name} には本体がありません"));
        }
        if let (Ty::DynT(_), true) = (t, mentions_self(&self.ts.fns[f].decl)) {
            return err(span, format!("{name} は Self を使うので、dyn からは呼べません"));
        }
        if let (Ty::DynT(_), true) = (t, self.ts.fns[f].own > 0) {
            return err(span, format!("{name} は型の引数を取るので、dyn からは呼べません"));
        }
        let targs = self.fn_args(f, owner_of(self, f), ts, span)?;
        // `T has Show` の T なら、trait の中の Self は T のこと
        let (ps, ret) = match (t, self.ts.fns[f].owner) {
            (Ty::Param(_), None) => {
                let own = targs[targs.len() - self.ts.fns[f].own..].to_vec();
                self.sig_own(f, t, &own)?
            }
            _ => self.sig_of(f, &targs),
        };
        let (pre, me) = self.receiver(r, f, name, span)?;
        let hs = self.args_for(f, &targs, &ps, Some(me), args, span)?;
        let h = match target {
            Target::Virt(s, f) if self.ts.fns[f].own == 0 => {
                let e = self.fails_virt(s, f, t);
                self.cause = self.culprit(f, t, s);
                self.raise(e, name, span);
                H::Virt(s, hs, span)
            }
            _ => self.call_h(f, targs, hs, span),
        };
        Ok(val(if let Some(p) = pre { H::Block(vec![p, h]) } else { h }, ret))
    }
    /// `self` に渡すもの。1つ目は、先に済ませておくこと
    pub fn receiver(&mut self, r: R, f: usize, name: &str, span: Span) -> Res<(Option<H>, H)> {
        let mode = match &self.ts.fns[f].decl.params[0].2.k {
            TyK::Ref(_, true) => Via::Mut,
            TyK::Ref(_, false) => Via::Shared,
            _ => Via::Own,
        };
        Ok(match (mode, r) {
            (Via::Shared, R::Pl { p, .. }) => (None, H::Read(p)),
            (Via::Mut, R::Pl { p, mutable, name, .. }) => {
                self.need_mut(mutable, &name, span)?;
                self.no_range(&p, span)?;
                (None, H::RefMut(p))
            }
            (Via::Mut, r) => {
                // その場で作った値にも、&mut self のメソッドを呼べるように、置き場所を作る
                let (h, t) = self.value(r, span)?;
                if let Ty::Ref(_) = self.inf.get(&t) {
                    return err(span, format!("借りているだけなので、{name} は呼べません"));
                }
                let slot = self.temp(t, span);
                (Some(H::Bind(PatH::Bind(slot), b(h))), H::RefMut(Place { root: Root::Slot(slot, span), proj: vec![] }))
            }
            (Via::Own, r) => {
                let (h, t) = self.value(r, span)?;
                if let Ty::Ref(_) | Ty::Mut(_) = self.inf.get(&t) {
                    return err_help(span, format!("{name} は値をもらうメソッドなので、借りたものからは呼べません"), "複製するなら .clone() を付けます");
                }
                (None, h)
            }
            (Via::Shared, r) => (None, self.value(r, span)?.0),
        })
    }
    pub fn args(&mut self, ps: &[Ty], args: &[Expr], name: &str, span: Span) -> Res<Vec<H>> {
        if ps.len() != args.len() {
            return err(span, format!("{name} の引数は {} 個ですが、{} 個渡しています", ps.len(), args.len()));
        }
        args.iter().zip(ps).map(|(a, t)| Ok(sealed(self.to(a, t)?))).collect()
    }
    /// `User::new` の `User`。型の引数の名前なら、その中身
    fn path_ty(&mut self, q: &str, span: Span) -> Res<Option<Ty>> {
        if let Some(k) = self.tps.iter().position(|t| t.name == q && t.num.is_none()) {
            return Ok(Some(self.targs[k].clone()));
        }
        if q == "Self"
            && let Some(t) = self.self_ty.clone().filter(|t| !Self::has_methods(t))
        {
            return Ok(Some(t));
        }
        if q != "Self" && !matches!(self.ts.names.get(q), Some(Named::Adt(_))) {
            return Ok(self.prim_path(q));
        }
        if let (true, Some(t @ Ty::DynT(_))) = (q == "Self", &self.self_ty) {
            return err(span, format!("{} の中では、Self:: はまだ使えません", self.show(t)));
        }
        let (i, a) = self.adt_named(q, vec![], span)?;
        Ok(Some(Ty::Adt(i, Rc::new(a))))
    }
    /// `User::new(..)`、`Length::Meter(..)`。当てはまらなければ `None`
    pub fn path_call(&mut self, q: &str, f: &str, ts: &[TyExpr], args: &[Expr], span: Span) -> Res<Option<R>> {
        let Some(t) = self.path_ty(q, span)? else { return Ok(None) };
        if let Ty::Param(k) = t {
            // T::create() は、条件の trait から探す
            let v: Vec<Cand> = self.bounds[k].has.iter().flat_map(|k| self.ts.traits[*k].statics.iter().filter(|s| s.0 == f).map(|s| Cand { id: s.1, owner: vec![], me: Some(t.clone()) })).collect();
            if v.is_empty() {
                return err(span, format!("{q}::{f} があるとは限りません"));
            }
            let id = v[if v.len() == 1 { 0 } else { self.choose_strict(&v, ts, args, f, span)? }].id;
            self.remember(span, id);
            let targs = self.fn_args(id, vec![], ts, span)?;
            let own = targs[targs.len() - self.ts.fns[id].own..].to_vec();
            let (ps, r) = self.sig_own(id, &t, &own)?;
            self.args_for(id, &targs, &ps, None, args, span)?;
            self.may_fail(id, span);
            return Ok(Some(val(unit_h(), r)));
        }
        let Ty::Adt(i, a) = t else {
            if let Some(r) = self.prim_static(&t, f, ts, args, span)? {
                return Ok(Some(r));
            }
            // `Vec::new()` などは、この後で探す
            return if self.prim_path(q).is_some() { Ok(None) } else { err(span, format!("{}::{f} が見つかりません", self.show(&t))) };
        };
        if self.ts.adts[i].is_enum && self.ts.adts[i].variants.iter().any(|v| v.name == f) {
            // Length::Meter<u8>(1) のように、型の引数を値の名前に付けたもの
            let ts = ts.iter().map(|t| self.ty(t)).collect::<Res<Vec<_>>>()?;
            if !ts.is_empty() && !self.inf.unify_all(&a, &ts) {
                return err(span, format!("{} の型の引数が合いません", self.ts.adts[i].name));
            }
            return Ok(Some(self.variant_value((i, a.to_vec()), f, args, span)?));
        }
        let Some(v) = self.ts.adts[i].statics.get(f).cloned() else {
            if !self.picks(i, f, span)?.is_empty() {
                return err_help(span, format!("{f} はメソッドです"), format!("x.{f}(..) と書きます"));
            }
            return err(span, format!("{}::{f} が見つかりません", self.ts.adts[i].name));
        };
        let v: Vec<Cand> = v.into_iter().map(|id| Cand { id, owner: self.ts.fns[id].owner.and_then(|o| self.lift(i, &a, o)).unwrap_or_default(), me: None }).collect();
        // T::create() だったなら、選んであった trait の関数を使う
        let id = match self.recall(span).filter(|_| v.len() > 1 && self.tps.iter().any(|t| t.name == q)) {
            Some(of) => {
                let want = self.sig_as(of, &Ty::Adt(i, a.clone()))?;
                let same = v.iter().find(|c| self.sig_of(c.id, &c.owner) == want);
                same.unwrap_or(&v[0]).id
            }
            None => v[self.choose(&v, ts, args, f, span)?].id,
        };
        if self.ts.fns[id].decl.attrs.pri && self.owner != self.ts.fns[id].body_of {
            return err(span, format!("{f} は pri なので、外からは呼べません"));
        }
        let owner = self.ts.fns[id].owner.and_then(|o| self.lift(i, &a, o)).unwrap_or_default();
        let targs = self.fn_args(id, owner, ts, span)?;
        let (ps, r) = self.sig_of(id, &targs);
        let hs = self.args_for(id, &targs, &ps, None, args, span)?;
        Ok(Some(val(self.call_h(id, targs, hs, span), r)))
    }
    /// `Skill::Divine`、`Session::MAX`
    pub fn path_value(&mut self, q: &str, n: &str, span: Span) -> Res<Option<R>> {
        let Some(t) = self.path_ty(q, span)? else { return Ok(None) };
        if let Ty::Param(k) = t {
            let b = self.bounds[k].clone();
            let Some(c) = b.has.iter().find_map(|k| self.ts.traits[*k].consts.iter().find(|c| c.name == n)).cloned() else { return err(span, format!("{q}::{n} があるとは限りません")) };
            let t = self.ty(&c.ty)?;
            return Ok(Some(val(unit_h(), t)));
        }
        let Ty::Adt(i, a) = t else { return self.prim_const(&t, n, span) };
        if let Some((c, o)) = self.ts.adts[i].consts.get(n).cloned() {
            let env = (self.ts.adts[o].tps.clone(), self.lift(i, &a, o).unwrap_or_default());
            return Ok(Some(self.use_const(&c, env, span)?));
        }
        if !self.ts.adts[i].is_enum {
            return err(span, format!("{}::{n} が見つかりません", self.ts.adts[i].name));
        }
        Ok(Some(self.variant_value((i, a.to_vec()), n, &[], span)?))
    }
    /// 自作の型の演算子。左が自作の型でなければ `None`
    pub fn operator(&mut self, name: &str, tr: &str, r: R, args: &[Expr], span: Span) -> Res<Result<R, R>> {
        let (R::Val { ty, .. } | R::Pl { ty, .. }) = &r;
        let t = self.unref(ty);
        if !Self::has_methods(&t) {
            return Ok(Err(r));
        }
        if !self.has_base(&t, tr) {
            return err_help(span, format!("{} にこの計算はありません", self.show(&t)), format!("has {tr} を付けて、{name} を書きます"));
        }
        Ok(Ok(self.user_method(r, &t, &format!("{tr}::{name}"), &[], args, span, false)?))
    }

    // ---- 変換とパターン ----
    /// `x as Werewolf`、`id as u64`。違う型なら失敗する変換でなければ `None`
    pub fn narrow(&mut self, h: H, from: &Ty, to: &Ty, span: Span) -> Option<H> {
        match from {
            Ty::Union(ms) if ms.contains(to) => Some(H::Case(b(h), self.case(to), span)),
            _ => {
                let Ty::Adt(c, _) = to else { return None };
                self.sub(to, from).then(|| H::Down(b(h), self.family(*c), span, self.show(to)))
            }
        }
    }
    /// この型と子孫の、値の番号。
    fn family(&self, i: usize) -> Vec<usize> {
        let mut v = vec![self.ts.adts[i].con];
        for k in &self.ts.adts[i].kids {
            v.extend(self.family(*k));
        }
        v
    }
    /// パターンに書いた型。型の引数を省いていれば、調べる値の型から決める。
    fn child_ty(&mut self, te: &TyExpr, t: &Ty) -> Res<Ty> {
        let w = self.ty(te)?;
        let Ty::Adt(c, a) = &w else { return Ok(w) };
        if a.is_empty() {
            return Ok(w);
        }
        if let Ty::Adt(p, z) | Ty::Dyn(p, z) = t
            && let Some(l) = self.lift(*c, a, *p)
        {
            self.inf.unify_all(&l, z);
        }
        let w = self.inf.full(&w);
        if unknown(&w) || (matches!(t, Ty::Dyn(..) | Ty::DynT(_)) && *t != w) {
            return err(te.span, format!("{} の型の引数は、{} からは決まりません", self.show(&w), self.show(t)));
        }
        Ok(w)
    }
    /// エラーの `t` は、`w` の子か。エラーは、親が `@sealed` でなくても、親の名前で受けられる
    fn under(&self, t: &Ty, w: &Ty) -> bool {
        matches!((t, w), (Ty::Adt(c, _), Ty::Adt(p, _)) if c != p && self.ts.adts[*c].is_error && self.is_child(*c, *p)) || (matches!(t, Ty::Adt(..)) && self.sub(t, w))
    }
    /// 型の名前で当てるパターン。
    pub fn ty_pat(&mut self, p: &Pat, te: &TyExpr, inner: &Pat, t: &Ty, refutable: bool, via: Via) -> Res<PatH> {
        let w = self.child_ty(te, t)?;
        if w == *t {
            return self.pat_via(inner, t, refutable, via);
        }
        let only = || if refutable { Ok(()) } else { err_help(p.span, "ここには、必ず当てはまるパターンだけを書けます", "分けるときは match、if、let .. else を使います") };
        if let Ty::Union(ms) = t {
            only()?;
            // 親の名前なら、その子を全部受ける
            let kids: Vec<Ty> = ms.iter().filter(|m| **m == w || self.under(m, &w)).cloned().collect();
            if kids.len() > 1 || (kids.len() == 1 && kids[0] != w) {
                let q = self.pat_via(inner, &w, refutable, via)?;
                return Ok(PatH::Obj(kids.iter().map(|m| self.case(m)).collect(), vec![(0, q)]));
            }
            let Some(m) = ms.iter().find(|m| **m == w).or_else(|| ms.iter().find(|m| self.sub(&w, m))).cloned() else {
                return err(te.span, format!("{} の中に {} はありません", self.show(t), self.show(&w)));
            };
            let q = self.ty_pat(p, te, inner, &m, true, via)?;
            return Ok(PatH::Obj(vec![self.case(&m)], vec![(0, q)]));
        }
        if self.under(t, &w) {
            return self.pat_via(inner, &w, refutable, via);
        }
        if let (Ty::Adt(c, _), true) = (&w, self.sub(&w, t)) {
            only()?;
            let q = self.pat_via(inner, &w, refutable, via)?;
            return Ok(PatH::Is(self.family(*c), Box::new(q)));
        }
        err(te.span, format!("{} の値が {} になることはありません", self.show(t), self.show(&w)))
    }
    /// 中身を取り出すパターン。`q` は enum の名前で、空なら struct、`None` なら省略形
    pub fn con_pat(&mut self, p: &Pat, q: Option<&str>, name: &str, args: &PArgs, t: &Ty, refutable: bool, via: Via) -> Res<PatH> {
        if q == Some("") {
            // struct
            let te = TyExpr { k: TyK::Name(name.into(), vec![]), span: p.span };
            let w = self.child_ty(&te, if let Ty::Union(ms) = t { ms.iter().find(|m| matches!((m, self.ts.names.get(name)), (Ty::Adt(i, _), Some(Named::Adt(j))) if i == j)).unwrap_or(t) } else { t })?;
            let Ty::Adt(i, args_) = w.clone() else { return err(p.span, format!("{name} の中身は、この書き方では取り出せません")) };
            if let Ty::Union(ms) = t {
                let Some(m) = ms.iter().find(|m| **m == w || self.sub(&w, m)).cloned() else {
                    return err(p.span, format!("{} の中に {name} はありません", self.show(t)));
                };
                let q = self.con_pat(p, q, name, args, &m, refutable, via)?;
                return Ok(PatH::Obj(vec![self.case(&m)], vec![(0, q)]));
            }
            if w != *t && !self.sub(&w, t) {
                return err(p.span, format!("{} の値が {name} になることはありません", self.show(t)));
            }
            if w != *t && !refutable {
                return err(p.span, "ここには、必ず当てはまるパターンだけを書けます");
            }
            let fields = self.fields_of(i, None, &args_);
            let ps = self.field_pats(p, name, args, &fields, refutable, via)?;
            for (k, q) in &ps {
                let mut slots = vec![];
                q.slots(&mut slots);
                let lent = via == Via::Mut && slots.iter().any(|i| matches!(self.vars[*i].ty, Ty::Mut(_)));
                if lent && self.ts.adts[i].fields.get(*k).is_some_and(|f| has_range(&f.expr)) {
                    return self.ranged_lent(p.span);
                }
            }
            return Ok(PatH::Obj(self.family(i), ps));
        }
        let Ty::Adt(i, targs) = t else { return err(p.span, format!("{name} で受けていますが、値は {} です", self.show(t))) };
        if let Some(q) = q
            && self.adt_named(q, vec![], p.span)?.0 != *i
        {
            return err(p.span, format!("{q}::{name} で受けていますが、値は {} です", self.show(t)));
        }
        let k = self.variant(*i, name, p.span)?;
        if !refutable && self.ts.adts[*i].variants.len() > 1 {
            return err_help(p.span, "ここには、必ず当てはまるパターンだけを書けます", "分けるときは match、if、let .. else を使います");
        }
        let (id, fields) = (self.ts.adts[*i].variants[k].con, self.fields_of(*i, Some(k), targs));
        let ps = self.field_pats(p, name, args, &fields, refutable, via)?;
        Ok(PatH::Obj(vec![id], ps))
    }
    fn field_pats(&mut self, p: &Pat, name: &str, args: &PArgs, fields: &[FieldT], refutable: bool, via: Via) -> Res<Vec<(usize, PatH)>> {
        let named = fields.first().is_some_and(|f| !f.name.starts_with(|c: char| c.is_ascii_digit()));
        match args {
            PArgs::Unit if fields.is_empty() => Ok(vec![]),
            PArgs::Unit => err_help(p.span, format!("{name} には中身があります"), if named { format!("{name} {{ .. }} と書くと、中身を見ずに受けられます") } else { format!("{name}(_) のように受けます") }),
            PArgs::Tup(v) => {
                let v = &Pat::spread(v, fields.len());
                if named || v.len() != fields.len() {
                    return err(p.span, format!("{name} の中身は {} 個です", fields.len()));
                }
                v.iter().zip(fields).enumerate().map(|(i, (p, f))| Ok((i, self.pat_via(p, &f.ty, refutable, via)?))).collect()
            }
            PArgs::Named(v, rest) => {
                let mut out: Vec<(usize, PatH)> = vec![];
                for (n, s, p) in v {
                    let Some(k) = fields.iter().position(|f| f.name == *n) else { return err(*s, format!("{name} に {n} というフィールドはありません")) };
                    if out.iter().any(|x| x.0 == k) {
                        return err(*s, format!("{n} を2回書いています"));
                    }
                    self.can_see(&fields[k], *s)?;
                    out.push((k, self.pat_via(p, &fields[k].ty, refutable, via)?));
                }
                if let (Some(f), false) = (fields.iter().enumerate().find(|(k, _)| !out.iter().any(|x| x.0 == *k)), rest) {
                    return err_help(p.span, format!("{} を受けていません", f.1.name), "残りを無視するときは .. を書きます");
                }
                Ok(out)
            }
        }
    }

    /// 定数の名前を書いたパターンなら、その式
    pub fn const_pat(&self, p: &Pat) -> Option<Expr> {
        let k = match &p.k {
            P::Ty(te, q) if matches!(q.k, P::Wild) => match &te.k {
                TyK::Name(n, a) if a.is_empty() && self.ts.consts.contains_key(n) && !self.ts.names.contains_key(n) => E::Var(n.clone()),
                _ => return None,
            },
            P::Con(Some(q), n, PArgs::Unit) if !q.is_empty() => {
                if let Some(Named::Adt(i)) = self.ts.names.get(q)
                    && self.ts.adts[*i].variants.iter().any(|v| v.name == *n)
                {
                    return None;
                }
                E::Path(q.clone(), n.clone())
            }
            _ => return None,
        };
        Some(Expr { k, span: p.span })
    }
    /// 何を受けるかだけを残したもの。変数は `_` に、`..` は決まった数の `_` にする
    pub fn shape(&mut self, p: &Pat, t: &Ty) -> Pat {
        let t = self.unref(t);
        let span = p.span;
        if let Some(mut e) = self.const_pat(p) {
            if let Ok(Value::Bool(x)) = self.attempt(|s| s.pat_const(&e, &t)) {
                e.k = E::Bool(x);
            }
            return Pat { k: P::Lit(Box::new(e)), span };
        }
        let k = match &p.k {
            P::At(_, _, q) => return self.shape(q, &t),
            P::Wild | P::Bind(..) => P::Wild,
            P::Or(v) => P::Or(v.iter().map(|p| self.shape(p, &t)).collect()),
            P::Tup(v) => match &t {
                Ty::Tup(ts) => P::Tup(Pat::spread(v, ts.len()).iter().zip(ts).map(|(p, t)| self.shape(p, t)).collect()),
                _ => return p.clone(),
            },
            P::Some(q) => match &t {
                Ty::Opt(t) => P::Some(Box::new(self.shape(q, t))),
                _ => return p.clone(),
            },
            P::Row(v) => match self.elem(&t) {
                Some(t) => P::Row(v.iter().map(|p| self.shape(p, &t)).collect()),
                _ => return p.clone(),
            },
            P::Con(q, n, a) => {
                let fields = match (&t, q.as_deref()) {
                    (_, Some("")) => self.attempt(|s| s.adt_named(n, vec![], span)).ok().map(|(j, a)| self.fields_of(j, None, &a)),
                    (Ty::Adt(i, targs), _) => self.ts.adts[*i].variants.iter().position(|v| v.name == *n).map(|k| self.fields_of(*i, Some(k), targs)),
                    _ => None,
                };
                let Some(f) = fields else { return p.clone() };
                let a = match a {
                    PArgs::Unit => PArgs::Unit,
                    PArgs::Tup(v) => PArgs::Tup(Pat::spread(v, f.len()).iter().zip(&f).map(|(p, f)| self.shape(p, &f.ty)).collect()),
                    PArgs::Named(v, r) => PArgs::Named(v.iter().map(|(n, s, p)| (n.clone(), *s, f.iter().find(|f| f.name == *n).map_or_else(|| p.clone(), |f| self.shape(p, &f.ty)))).collect(), *r),
                };
                P::Con(q.clone(), n.clone(), a)
            }
            k => k.clone(),
        };
        Pat { k, span }
    }
    /// 整数か文字のパターンが受ける範囲
    fn interval(&mut self, p: &Pat, t: &Ty) -> Option<(i128, i128)> {
        let mut num = |e: &Expr| match self.attempt(|s| s.pat_const(e, t)).ok()? {
            Value::Int(n) => Some(n),
            Value::Char(c) => Some(c as i128),
            _ => None,
        };
        match &p.k {
            P::Wild | P::Bind(..) => Some((-END, END)),
            P::Lit(e) => num(e).map(|n| (n, n)),
            P::Range(a, z, incl) => {
                let a = a.as_ref().map_or(Some(-END), |e| num(e))?;
                Some((a, z.as_ref().map_or(Some(END), |e| num(e).map(|z| if *incl { z } else { z - 1 }))?))
            }
            _ => None,
        }
    }
    /// 整数か文字の型の、全部の範囲
    fn whole(&self, t: &Ty) -> Option<(i128, i128)> {
        match self.inf.get(t) {
            Ty::Int(i) => Some(i.range()),
            Ty::IVar(_) => Some((-END, END)),
            Ty::Char => Some((0, char::MAX as i128)),
            _ => None,
        }
    }
    /// 必ず当てはまるパターンか。
    fn always(&mut self, p: &Pat, t: &Ty) -> bool {
        match (&p.k, t) {
            (P::Wild | P::Bind(..), _) => true,
            (P::Tup(v), Ty::Tup(ts)) => v.iter().zip(ts).all(|(p, t)| {
                let t = self.unref(t);
                self.always(p, &t)
            }),
            (P::Or(v), t) => v.iter().any(|p| self.always(p, t)),
            (P::Ty(te, _), t) => self.child_ty(te, t).or_else(|_| self.ty(te)).is_ok_and(|w| w == *t || self.sub(t, &w) || matches!((t, &w), (Ty::Adt(c, _), Ty::Adt(p, _)) if self.is_child(*c, *p))),
            (P::Con(Some(q), n, a), Ty::Adt(i, targs)) if q.is_empty() => {
                let Ok((j, _)) = self.adt_named(n, vec![], p.span) else { return false };
                let Some(l) = self.lift(*i, targs, j) else { return false };
                self.all_args(a, &self.fields_of(j, None, &l))
            }
            (P::Con(_, n, a), Ty::Adt(i, targs)) if self.ts.adts[*i].variants.len() == 1 => {
                self.ts.adts[*i].variants[0].name == *n && self.all_args(a, &self.fields_of(*i, Some(0), targs))
            }
            _ => false,
        }
    }
    fn all_args(&mut self, a: &PArgs, fields: &[FieldT]) -> bool {
        match a {
            PArgs::Unit => true,
            PArgs::Tup(v) => v.iter().zip(fields).all(|(p, f)| {
                let t = self.unref(&f.ty);
                self.always(p, &t)
            }),
            PArgs::Named(v, _) => v.iter().all(|(n, _, p)| {
                let Some(f) = fields.iter().find(|f| f.name == *n) else { return true };
                let t = self.unref(&f.ty);
                self.always(p, &t)
            }),
        }
    }
    /// 型の引数をまだ決めていない型。
    fn fresh(&mut self, i: usize) -> Ty {
        let n = self.ts.adts[i].tps.len();
        Ty::Adt(i, Rc::new((0..n).map(|_| self.inf.var()).collect()))
    }
    /// 組の場合。左の列から、起こりうる値ごとに分けて調べる
    fn missing_row(&mut self, ts: &[Ty], rows: &[Vec<&Pat>]) -> Option<Vec<String>> {
        let Some((t, rest)) = ts.split_first() else { return if rows.is_empty() { Some(vec![]) } else { None } };
        let t = self.unref(t);
        let mut cases = self.cases(&t);
        if let Some((lo, hi)) = self.whole(&t) {
            // 行の範囲の端で切れば、切れ端の中の値は、どの行でも同じ扱いになる
            let mut cut = vec![lo, hi + 1];
            let all: Vec<&Pat> = rows.iter().flat_map(|r| if let P::Or(v) = &r[0].k { v.iter().collect() } else { vec![r[0]] }).collect();
            for p in all {
                if let Some((a, z)) = self.interval(p, &t) {
                    cut.extend([a, z + 1].into_iter().filter(|c| lo < *c && *c <= hi));
                }
            }
            cut.sort();
            cut.dedup();
            cases = cut.windows(2).map(|w| ("_".into(), Case::Int(w[0], w[1] - 1))).collect();
        }
        for (name, case) in cases {
            let mut left = vec![];
            for r in rows {
                if self.covers(r[0], &t, &case) {
                    left.push(r[1..].to_vec());
                }
            }
            if let Some(mut m) = self.missing_row(rest, &left) {
                m.insert(0, name);
                return Some(m);
            }
        }
        None
    }
    /// どの行にも当てはまらない値があるか。1列目の値の種類を1つずつ選び、中身を次の列に開いていく
    fn gap(&mut self, ts: &[Ty], rows: Vec<Vec<Pat>>) -> bool {
        let Some((t, rest)) = ts.split_first() else { return rows.is_empty() };
        if rows.is_empty() {
            return true;
        }
        let t = self.unref(t);
        fn flat(r: Vec<Pat>, out: &mut Vec<Vec<Pat>>) {
            match &r[0].k {
                P::Or(v) => v.iter().for_each(|p| flat([&[p.clone()], &r[1..]].concat(), out)),
                _ => out.push(r),
            }
        }
        let mut all = vec![];
        rows.into_iter().for_each(|r| flat(r, &mut all));
        let any = |p: &Pat| matches!(p.k, P::Wild | P::Bind(..));
        if all.iter().all(|r| any(&r[0])) {
            return self.gap(rest, all.into_iter().map(|r| r[1..].to_vec()).collect());
        }
        // 種類ごとに、中身の型と、行を開いたもの
        let wild = |n: usize| vec![Pat { k: P::Wild, span: Span::default() }; n];
        let open = |inner: &[Ty], f: &dyn Fn(&Pat) -> Option<Vec<Pat>>| {
            let rows: Vec<Vec<Pat>> = all.iter().filter_map(|r| Some([&(if any(&r[0]) { wild(inner.len()) } else { f(&r[0])? })[..], &r[1..]].concat())).collect();
            ([inner, rest].concat(), rows)
        };
        let next: Vec<(Vec<Ty>, Vec<Vec<Pat>>)> = match &t {
            Ty::Bool => [true, false].map(|x| open(&[], &|p| matches!(&p.k, P::Lit(e) if matches!(&e.k, E::Bool(y) if *y == x)).then(Vec::new))).into(),
            Ty::Opt(t) => vec![
                open(&[], &|p| matches!(p.k, P::None).then(Vec::new)),
                open(&[(**t).clone()], &|p| if let P::Some(q) = &p.k { Some(vec![(**q).clone()]) } else { None }),
            ],
            Ty::Tup(v) => vec![open(v, &|p| if let P::Tup(q) = &p.k { (q.len() == v.len()).then(|| q.clone()) } else { None })],
            Ty::Arr(t) | Ty::Vec(t) | Ty::Deque(t) | Ty::Slice(t) => {
                let long = all.iter().map(|r| if let P::Row(v) = &r[0].k { v.len() } else { 0 }).max().unwrap_or(0) + 1;
                (0..=long).map(|n| open(&vec![(**t).clone(); n], &|p| {
                    let P::Row(v) = &p.k else { return None };
                    let v = if Pat::split(v).is_some() && v.len() <= n + 1 { Pat::spread(v, n) } else { v.clone() };
                    (v.len() == n && Pat::split(&v).is_none()).then_some(v)
                })).collect()
            }
            Ty::Adt(i, a) if self.ts.adts[*i].is_enum => (0..self.ts.adts[*i].variants.len()).map(|k| {
                let (name, f) = (self.ts.adts[*i].variants[k].name.clone(), self.fields_of(*i, Some(k), a));
                open(&f.iter().map(|f| f.ty.clone()).collect::<Vec<_>>(), &|p| match &p.k {
                    P::Con(_, n, a) if *n == name => Some(match a {
                        PArgs::Unit => wild(f.len()),
                        PArgs::Tup(v) => v.clone(),
                        PArgs::Named(v, _) => f.iter().map(|f| v.iter().find(|x| x.0 == f.name).map_or_else(|| wild(1).remove(0), |x| x.2.clone())).collect(),
                    }),
                    _ => None,
                })
            }).collect(),
            t => {
                let cases = if let Some((lo, hi)) = self.whole(t) {
                    // 行の範囲の端で切れば、切れ端の中の値は、どの行でも同じ扱いになる
                    let mut cut = vec![lo, hi + 1];
                    for r in &all {
                        if let Some((a, z)) = self.interval(&r[0], t) {
                            cut.extend([a, z + 1].into_iter().filter(|c| lo < *c && *c <= hi));
                        }
                    }
                    cut.sort();
                    cut.dedup();
                    cut.windows(2).map(|w| Case::Int(w[0], w[1] - 1)).collect()
                } else {
                    self.cases(t).into_iter().map(|c| c.1).collect::<Vec<_>>()
                };
                let mut out = vec![];
                for c in cases {
                    let mut left = vec![];
                    for r in &all {
                        if self.covers(&r[0], t, &c) {
                            left.push(r[1..].to_vec());
                        }
                    }
                    out.push((rest.to_vec(), left));
                }
                out
            }
        };
        next.into_iter().any(|(t, r)| self.gap(&t, r))
    }
    /// この型の、起こりうる値の種類と、その名前
    fn cases(&mut self, t: &Ty) -> Vec<(String, Case)> {
        match t {
            Ty::Bool => vec![("true".into(), Case::Bool(true)), ("false".into(), Case::Bool(false))],
            Ty::Opt(_) => vec![("Some(_)".into(), Case::Some), ("None".into(), Case::None)],
            Ty::Adt(i, _) if self.ts.adts[*i].is_enum => self.ts.adts[*i].variants.iter().map(|v| (v.name.clone(), Case::Name(v.name.clone()))).collect(),
            Ty::Adt(i, a) if self.ts.adts[*i].sealed => {
                let mut v = vec![];
                for k in self.ts.adts[*i].kids.clone() {
                    let kid = self.fresh(k);
                    if let (Ty::Adt(_, b), Some(l)) = (&kid, self.lift_of(&kid, *i)) {
                        self.inf.unify_all(&l, a);
                        v.push((self.ts.adts[k].name.clone(), Case::Ty(Ty::Adt(k, b.clone()))));
                    }
                }
                v
            }
            Ty::Union(ms) => ms.iter().map(|m| (self.show(m), Case::Ty(m.clone()))).collect(),
            _ => vec![("_".into(), Case::All)],
        }
    }
    fn lift_of(&self, t: &Ty, to: usize) -> Option<Vec<Ty>> {
        let Ty::Adt(i, a) = t else { return None };
        self.lift(*i, a, to)
    }
    /// このパターンは、その種類の値を必ず受けるか
    fn covers(&mut self, p: &Pat, t: &Ty, c: &Case) -> bool {
        if self.always(p, t) {
            return true;
        }
        match (&p.k, c) {
            (P::Or(v), c) => v.iter().any(|p| self.covers(p, t, c)),
            (P::Lit(e), Case::Bool(x)) => matches!(&e.k, E::Bool(y) if x == y),
            (_, Case::Int(a, z)) => self.interval(p, t).is_some_and(|(x, y)| x <= *a && *z <= y),
            (P::None, Case::None) => true,
            (P::Some(q), Case::Some) => {
                let Ty::Opt(t) = t else { return false };
                let t = self.unref(t);
                self.always(q, &t)
            }
            (P::Con(_, n, a), Case::Name(m)) => {
                let Ty::Adt(i, args) = t else { return false };
                let Some(k) = self.ts.adts[*i].variants.iter().position(|v| v.name == *m) else { return false };
                n == m && self.all_args(a, &self.fields_of(*i, Some(k), args))
            }
            (P::Ty(..) | P::Con(..), Case::Ty(k)) => self.missing(k, &[p]).is_none(),
            _ => false,
        }
    }
    /// 受けきれていない場合があれば、その例を返す。
    pub fn missing(&mut self, t: &Ty, ps: &[&Pat]) -> Option<String> {
        // 名前を付けるほうは、入れ子の細かい組み合わせまでは見ない
        let m = self.missing_name(t, ps)?;
        self.gap(std::slice::from_ref(t), ps.iter().map(|p| vec![(*p).clone()]).collect()).then_some(m)
    }
    fn missing_name(&mut self, t: &Ty, ps: &[&Pat]) -> Option<String> {
        let t = self.unref(t);
        let mut flat = vec![];
        for p in ps {
            match &p.k {
                P::Or(v) => flat.extend(v.iter()),
                _ => flat.push(*p),
            }
        }
        if flat.iter().any(|p| self.always(p, &t)) {
            return None;
        }
        if let Some((mut lo, hi)) = self.whole(&t) {
            let mut v: Vec<_> = flat.iter().filter_map(|p| self.interval(p, &t)).collect();
            v.sort();
            for (a, z) in &v {
                if *a <= lo && lo <= *z {
                    lo = z + 1;
                }
            }
            if lo > hi {
                return None;
            }
            // 受けていない所が1か所の範囲なら、それを書く
            let next = v.iter().map(|x| x.0).filter(|a| *a > lo).min();
            return Some(match (self.inf.get(&t), next) {
                (Ty::Int(_), Some(n)) if n == lo + 1 => lo.to_string(),
                (Ty::Int(_), Some(n)) => format!("{lo}..{n}"),
                _ => "残り".into(),
            });
        }
        match &t {
            Ty::Arr(el) | Ty::Vec(el) | Ty::Deque(el) | Ty::Slice(el) if flat.iter().any(|p| matches!(p.k, P::Row(_))) => {
                let rows: Vec<&[Pat]> = flat.iter().filter_map(|p| if let P::Row(v) = &p.k { Some(&v[..]) } else { None }).collect();
                let wild = Pat { k: P::Wild, span: Span::default() };
                let long = rows.iter().map(|v| v.len()).max().unwrap_or(0) + 1;
                for n in 0..=long {
                    let fit: Vec<Vec<&Pat>> = rows.iter().filter_map(|v| match Pat::split(v) {
                        None => (v.len() == n).then(|| v.iter().collect()),
                        Some((a, _, z)) => (a.len() + z.len() <= n).then(|| a.iter().chain(std::iter::repeat_n(&wild, n - a.len() - z.len())).chain(z).collect()),
                    }).collect();
                    if let Some(mut m) = self.missing_row(&vec![(**el).clone(); n], &fit) {
                        if n == long {
                            m.push("..".into());
                        }
                        return Some(format!("[{}]", m.join(", ")));
                    }
                }
                None
            }
            Ty::Bool => ["true", "false"].into_iter().find(|n| !flat.iter().any(|p| matches!(&p.k, P::Lit(e) if matches!(&e.k, E::Bool(x) if x.to_string() == **n)))).map(String::from),
            Ty::Opt(t) => {
                if !flat.iter().any(|p| matches!(p.k, P::None)) {
                    return Some("None".into());
                }
                let some: Vec<&Pat> = flat.iter().filter_map(|p| if let P::Some(p) = &p.k { Some(&**p) } else { None }).collect();
                if some.is_empty() {
                    return Some("Some(_)".into());
                }
                self.missing(t, &some).map(|m| format!("Some({m})"))
            }
            Ty::Adt(i, targs) if self.ts.adts[*i].is_enum => {
                for k in 0..self.ts.adts[*i].variants.len() {
                    let (n, fields) = (self.ts.adts[*i].variants[k].name.clone(), self.fields_of(*i, Some(k), targs));
                    let mine: Vec<&PArgs> = flat.iter().filter_map(|p| if let P::Con(_, m, a) = &p.k { (*m == n).then_some(a) } else { None }).collect();
                    if mine.iter().any(|a| self.all_args(a, &fields)) {
                        continue;
                    }
                    if let ([f], false) = (&fields[..], mine.is_empty()) {
                        // 中身が1つなら、その中まで調べる
                        let inner: Vec<&Pat> = mine.iter().filter_map(|a| match a {
                            PArgs::Tup(v) => v.first(),
                            PArgs::Named(v, _) => v.first().map(|x| &x.2),
                            PArgs::Unit => None,
                        }).collect();
                        match self.missing(&f.ty, &inner) {
                            Some(m) => return Some(format!("{n}({m})")),
                            None => continue,
                        }
                    }
                    return Some(n);
                }
                None
            }
            Ty::Adt(i, _) if self.ts.adts[*i].sealed => self.ts.adts[*i].kids.clone().into_iter().find_map(|k| {
                let t = self.fresh(k);
                self.missing(&t, &flat).map(|m| if m == "残り" { self.ts.adts[k].name.clone() } else { m })
            }),
            Ty::Tup(ts) => {
                let rows: Vec<Vec<&Pat>> = flat.iter().filter_map(|p| if let P::Tup(v) = &p.k { Some(v.iter().collect()) } else { None }).collect();
                self.missing_row(ts, &rows).map(|v| format!("({})", v.join(", ")))
            }
            Ty::Union(ms) => ms.iter().find_map(|m| self.missing(m, &flat).map(|x| if x == "残り" { self.show(m) } else { x })),
            _ => Some("残り".into()),
        }
    }
}
