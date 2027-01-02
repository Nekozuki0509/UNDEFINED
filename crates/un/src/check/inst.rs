//! 型の引数。関数や型を、実際の型の引数ごとに作る。
//!
//! 型の引数を持つ関数は、2回検査する。
//! 1. 宣言したとき。`T` を「条件に書いたことしかできない型」として読む。間違いはここで見つかる
//! 2. 使われたとき。`T` に実際の型を入れて読み直し、実行できる形にする
//!
//! 呼び出しや値の作成は、読んでいる途中では型の引数が決まっていないことがある。
//! そこで番号だけを置いておき、関数を読み終えてから (`finish`) 決める。

use super::decl::*;
use super::*;

/// 後から決めるもの。
pub enum Later {
    Call(usize, usize, Vec<Ty>, Span),
    /// 型、何番目の値か、型の引数
    Obj(usize, usize, Option<usize>, Vec<Ty>, Span),
}
/// 関数を読み終えたときに確かめる条件と、書いてあった宣言の型の引数。
pub struct Need {
    pub what: What,
    pub env: (Rc<Vec<Tp>>, Rc<Vec<Bound>>),
}
pub enum What {
    Args(usize, Args, Span),
    Trait(Ty, &'static str, Span, String),
}

#[derive(Default)]
pub struct Insts {
    /// 呼び出しの番号から、作った関数の番号
    pub calls: Vec<(usize, Nums)>,
    pub objs: Vec<Option<(Rc<Con>, Nums)>>,
    pub later: Vec<Later>,
    pub needs: Vec<Need>,
    /// 作った関数。`None` はまだ読んでいないもの
    pub funcs: Vec<Option<FuncH>>,
    fn_ids: HashMap<(usize, Vec<Ty>), usize>,
    queue: Vec<(usize, usize, Vec<Ty>)>,
    pub vts: Vec<HashMap<usize, (usize, Nums)>>,
    adt_ids: HashMap<(usize, Vec<Ty>), usize>,
    cons: HashMap<(usize, Option<usize>), Rc<Con>>,
    pub lambdas: Vec<Lambda>,
}

/// 作る関数の数の上限。自分を呼ぶたびに型が大きくなる関数を止める
const LIMIT: usize = 20_000;

impl Checker {
    /// 全部の関数を読む。返すのは main の番号
    pub fn check_all(&mut self) -> Res<usize> {
        for id in 0..self.ts.fns.len() {
            let info = self.ts.fns[id].clone();
            if info.decl.body.is_none() {
                continue;
            }
            if info.tps.len() == info.fixed.len() {
                self.intern_fn(id, info.fixed, info.decl.span)?;
                continue;
            }
            // `T: i64 | f64` なら、それぞれの型で読む。それ以外は `T` のまま読む
            let mut all = vec![vec![]];
            for (k, b) in info.bounds.iter().enumerate() {
                let c = match info.fixed.get(k) {
                    Some(t) => vec![t.clone()],
                    None if b.one_of.is_empty() => vec![Ty::Param(k)],
                    None => b.one_of.clone(),
                };
                all = all.iter().flat_map(|a| c.iter().map(|t| [a.clone(), vec![t.clone()]].concat())).collect();
            }
            for args in all {
                let r = self.func(id, args, true);
                self.keep(id, r);
            }
        }
        while let Some((iid, fid, args)) = self.ins.queue.pop() {
            let r = self.func(fid, args, false);
            self.ins.funcs[iid] = self.keep(fid, r);
        }
        if let Some(e) = self.first_error.take().or_else(|| self.late.drain(..).next()) {
            return Err(e);
        }
        let Some(main) = self.funcs.get("main").map(|v| v[0]) else { return err(Span::default(), "main 関数がありません") };
        let info = &self.ts.fns[main];
        if !info.decl.params.is_empty() || !info.tps.is_empty() {
            return err(info.decl.span, "main は引数を取れません");
        }
        Ok(self.ins.fn_ids[&(main, vec![])])
    }

    /// 関数を1つ読む。`args` は型の引数。`decl` が true なら、宣言の検査だけをして結果は捨てる
    fn func(&mut self, id: usize, args: Vec<Ty>, decl: bool) -> Res<FuncH> {
        let info = self.ts.fns[id].clone();
        let f = &*info.decl;
        // 実行時に決まる数は、普通の引数の後の変数で受ける
        let first = f.params.len();
        let nums = count_rts(&args);
        let args: Vec<Ty> = args.iter().map(|t| move_rts(t, &|i| first + i)).collect();
        self.rts = (first..first + nums).collect();
        self.inf.rts.clear();
        self.owner = info.owner;
        self.reading = (id, decl && args.iter().any(|t| matches!(t, Ty::Param(_))));
        self.self_ty = info.self_ty.as_ref().map(|t| t.subst(&args));
        self.tps = info.tps.clone();
        self.bounds = info.bounds.clone();
        self.inf.params = info.tps.iter().map(|t| t.name.clone()).collect();
        let (ps, r) = &self.sigs[id];
        let (ps, r): (Vec<Ty>, Ty) = (ps.iter().map(|t| t.subst(&args)).collect(), r.subst(&args));
        self.targs = args;
        self.vars.clear();
        self.uninit.clear();
        self.scopes = vec![HashMap::new()];
        let mark = self.tys.len();
        for ((n, m, _), t) in f.params.iter().zip(&ps) {
            let mut t = t.clone();
            if let Ty::Fn(.., e) = &mut t
                && e.0.iter().any(|i| is_slot(*i) || is_open(*i))
            {
                *e = Fx::new(e.0.iter().copied().chain([local(slot(f.at[self.vars.len()]))]));
            }
            let i = self.declare(n, t, *m, f.span);
            self.vars[i].at = Some(f.at[i]);
        }
        for i in first..first + nums {
            let k = self.targs.iter().position(|t| *t == Ty::Rt(i));
            let p = k.map(|k| self.tps[k].clone());
            self.inf.rts.insert(i, p.as_ref().map_or("?".into(), |p| p.name.clone()));
            let name = p.as_ref().map_or(String::new(), |p| p.name.clone());
            self.vars.push(Var { name, ty: p.and_then(|p| p.num).unwrap_or(USIZE), mutable: false, at: None, errs: None, range: None });
        }
        let with = f.attrs.with.as_ref().map(|e| self.val(e, None)).transpose()?.map(|x| x.0);
        let file = self.file_hook.clone();
        self.hook = f.attrs.hook.clone().map(Rc::new).map(|h| (h, self.scopes[0].clone())).or_else(|| file.map(|h| (h, HashMap::new())));
        if let Some((h, _)) = self.hook.clone() {
            self.hooks.entry(h.span).or_insert((false, "通る ? が無い"));
            for a in h.arms.iter().filter(|a| a.pat.is_some()) {
                self.hooks.entry(a.span).or_insert((false, "このエラーはどの ? にも来ない"));
            }
        }
        let mut pre = vec![];
        for (k, (_, m, t)) in f.params.iter().enumerate() {
            if has_range(t) || has_len(t) {
                let p = Place { root: Root::Slot(k, t.span), proj: vec![] };
                pre.push(self.ranged(t, H::Read(p))?);
            }
            if *m && has_range(t) {
                self.keep_range(k, t, &mut pre)?;
            }
        }
        self.ret = r.clone();
        let body = f.body.as_ref().expect("本体のある関数");
        let h = self.body_to(body, &r)?;
        pre.push(if let Some(t) = &f.ret { self.ranged(t, h)? } else { h });
        self.finish(mark, decl)?;
        if let Some(e) = &f.attrs.with {
            self.hooks.entry(e.span).or_insert((false, "この関数は失敗しない")).0 |= !self.now.is_empty();
        }
        Ok(FuncH {
            name: f.name.clone(),
            span: f.span,
            slots: self.vars.len(),
            params: ps.len() + nums,
            tys: self.vars.iter().map(|v| self.inf.full(&v.ty)).collect(),
            names: self.vars.iter().map(|v| v.name.clone()).collect(),
            at: self.vars.iter().map(|v| v.at.map(|s| (s, v.mutable))).collect(),
            ret: self.inf.full(&r),
            pre: pre.len() - 1,
            with,
            body: H::Block(pre),
        })
    }
    /// 関数の本体を、戻り値の型に合わせて読む。
    fn body_to(&mut self, body: &Block, r: &Ty) -> Res<H> {
        let (h, t) = self.block(body, Some(r))?;
        if self.inf.get(&t) != Ty::Never && !self.fits(&t, r) {
            let s = body.last.as_ref().map_or(body.span, |e| e.span);
            return err_help(s, format!("戻り値は {} のはずですが、{} です", self.show(r), self.show(&t)), "最後の式に ; を付けると、値は返りません");
        }
        Ok(h)
    }

    /// 途中で決まっていなかった型を確定させ、必要な関数を作る予約をする。
    fn finish(&mut self, mark: usize, decl: bool) -> Res<()> {
        for k in mark..self.tys.len() {
            let (t, span) = &self.tys[k];
            let (t, span) = (self.inf.full(t), *span);
            if unknown(&t) {
                return err_help(span, "型が決まりません", "let x: 型 = .. のように書いてください");
            }
            if !matches!(t, Ty::Mut(_)) && has_mut(&t) {
                return err(span, "&mut を他の型の中に入れるのは、まだできません");
            }
            self.tys[k].0 = t;
        }
        self.check_needs()?;
        for l in std::mem::take(&mut self.ins.later) {
            let (Later::Call(.., args, span) | Later::Obj(.., args, span)) = &l;
            let args: Vec<Ty> = args.iter().map(|t| self.inf.full(t)).collect();
            if args.iter().any(unknown) {
                return err_help(*span, "型の引数が決まりません", "名前<u64>(..) のように書くか、受ける変数に型を書きます");
            }
            match l {
                Later::Call(k, id, _, span) => {
                    self.check_args(&self.ts.fns[id].tps.clone(), &self.ts.fns[id].bounds.clone(), &args, span)?;
                    if !decl {
                        self.ins.calls[k] = self.intern_fn(id, args, span)?;
                    }
                }
                Later::Obj(k, i, v, _, span) => {
                    self.check_args(&self.ts.adts[i].tps.clone(), &self.ts.adts[i].bounds.clone(), &args, span)?;
                    if !decl {
                        self.ins.objs[k] = Some(self.intern_con(i, v, args, span)?);
                    }
                }
            }
        }
        Ok(())
    }
    /// 人が書いた関数。警告を出すのに使う
    pub fn written(&self) -> Vec<Written> {
        let fns = &self.ts.fns;
        let made = |f: &Func| f.params.first().is_some_and(|p| p.0 == " from");
        // 引数の型で呼び分ける関数は、使わない引数も要る。
        // 同じ名前のメソッドがほかにもあれば、親か trait に合わせたものかもしれない
        let shared = |f: &decl::FnInfo| f.self_ty.is_some() && (f.body_of.is_none() || fns.iter().filter(|g| g.self_ty.is_some() && g.decl.name == f.decl.name).count() > 1);
        let one = |f: &decl::FnInfo| {
            let body = f.decl.body.as_ref().filter(|_| !made(&f.decl))?.span;
            Some(Written { name: f.decl.name.clone(), span: f.decl.span, body, open: f.decl.attrs.open, fixed: shared(f) || f.decl.alt.is_some() })
        };
        fns.iter().filter_map(one).collect()
    }
    pub fn check_needs(&mut self) -> Res<()> {
        let old = (self.tps.clone(), self.bounds.clone());
        for n in std::mem::take(&mut self.ins.needs) {
            (self.tps, self.bounds) = n.env;
            self.inf.params = self.tps.iter().map(|t| t.name.clone()).collect();
            match n.what {
                What::Args(i, args, span) => {
                    let args: Vec<Ty> = args.iter().map(|t| self.inf.full(t)).collect();
                    self.check_args(&self.ts.adts[i].tps.clone(), &self.ts.adts[i].bounds.clone(), &args, span)?;
                }
                What::Trait(t, n, span, msg) => {
                    let Some(Named::Trait(k)) = self.ts.names.get(n) else { continue };
                    if !self.has_trait(&t, *k) {
                        let t = self.show(&t);
                        return err_help(span, format!("{msg} ({t})"), if t.chars().all(char::is_alphanumeric) { format!("{t} に has {n} を付けます") } else { format!("{n} を持つ型にします") });
                    }
                }
            }
        }
        (self.tps, self.bounds) = old;
        self.inf.params = self.tps.iter().map(|t| t.name.clone()).collect();
        Ok(())
    }
    pub fn push_need(&mut self, what: What) {
        self.ins.needs.push(Need { what, env: (self.tps.clone(), self.bounds.clone()) });
    }
    /// 型の引数が、条件に合っているか。
    fn check_args(&mut self, tps: &[Tp], bounds: &[Bound], args: &[Ty], span: Span) -> Res<()> {
        for ((p, b), t) in tps.iter().zip(bounds).zip(args) {
            let is_num = matches!(t, Ty::N(_) | Ty::Rt(_)) || matches!(t, Ty::Param(k) if self.tps.get(*k).is_some_and(|p| p.num.is_some()));
            if is_num != p.num.is_some() {
                return err(span, if is_num { format!("{} には型を書きます。{} は数です", p.name, self.show(t)) } else { format!("{} には数を書きます。{} は型です", p.name, self.show(t)) });
            }
            if let (Some(Ty::Int(i)), Ty::N(n)) = (&p.num, t) {
                let (lo, hi) = i.range();
                if *n < lo || *n > hi {
                    return err(span, format!("{} の {n} は {} に収まりません", p.name, i.name()));
                }
            }
            if let (Some(w @ Ty::Int(a)), Ty::Rt(i)) = (&p.num, t)
                && let g @ Ty::Int(c) = self.inf.get(&self.vars[*i].ty)
                && !a.contains(c)
            {
                return err(span, format!("{} は {} ですが、{} は {} です", p.name, self.show(w), self.show(t), self.show(&g)));
            }
            // 条件の中の型の引数は、同じ並びの実際の型に読み替える
            if let Some(s) = &b.sup {
                let s = s.subst(args);
                let ok = match (&s, t) {
                    (Ty::Adt(i, a), t) => s == *t || self.sub(t, &Ty::Dyn(*i, a.clone())),
                    _ => false,
                };
                if !ok {
                    return err(span, format!("{} には {} かその子が要りますが、{} です", p.name, self.show(&s), self.show(t)));
                }
            }
            if !b.one_of.is_empty() && !b.one_of.contains(t) && !matches!(t, Ty::Param(k) if self.bounds[*k].one_of.iter().all(|x| b.one_of.contains(x)) && !self.bounds[*k].one_of.is_empty()) {
                let all = Ty::Union(Rc::new(b.one_of.clone()));
                return err(span, format!("{} は {} のどれかですが、{} です", p.name, self.show(&all), self.show(t)));
            }
            for k in &b.has {
                if !self.has_trait(t, *k) && !self.has_given(t, *k) {
                    let own = Self::has_methods(t) || *k < self.ts.prelude;
                    let (t, k) = (self.show(t), &self.inf.traits[*k]);
                    return err_help(span, format!("{} には {k} が要りますが、{t} にはありません", p.name), if own { format!("{t} に has {k} を付けます") } else { format!("impl {k} for {t} {{ .. }} を書きます") });
                }
            }
        }
        Ok(())
    }
    /// この型は trait を持つか。
    pub fn has_trait(&self, t: &Ty, k: usize) -> bool {
        self.has_trait_in(t, k, &mut vec![])
    }
    pub fn has_trait_in(&self, t: &Ty, k: usize, seen: &mut Vec<usize>) -> bool {
        let n = self.inf.traits[k].as_str();
        // 自分で同じ名前の trait を書いたときは、数などには付いていない
        let builtin = k < self.ts.prelude;
        let t = self.inf.full(t);
        if !builtin && !Self::has_methods(&t) {
            return self.prim_has(&t, k, seen);
        }
        match &t {
            Ty::Param(p) => {
                let Some(b) = self.bounds.get(*p) else { return false };
                b.has.contains(&k) || b.sup.as_ref().is_some_and(|s| self.has_trait_in(s, k, seen)) || (!b.one_of.is_empty() && b.one_of.iter().all(|t| self.has_trait_in(t, k, seen)))
            }
            Ty::DynT(j) => *j == k,
            Ty::Adt(i, a) => {
                if self.ts.adts[*i].traits.contains(&k) {
                    return true;
                }
                // Hash と Show は、中身が全部対応していれば自動で付く
                if !matches!(n, "Hash" | "Show") || !builtin {
                    return false;
                }
                if seen.contains(i) {
                    return true;
                }
                seen.push(*i);
                let d = &self.ts.adts[*i];
                let alone = n == "Show" || d.kids.is_empty();
                alone && d.fields.iter().chain(d.variants.iter().flat_map(|v| &v.fields)).all(|f| self.has_trait_in(&f.ty.subst(a), k, seen))
            }
            Ty::Dyn(i, _) => self.ts.adts[*i].traits.contains(&k) || (builtin && n == "Show"),
            _ if !builtin || ["Index", "IndexSet", "Iter", "FromList", "FromPairs"].contains(&n) => false,
            Ty::Int(_) if n == "Concat" => false,
            Ty::Int(_) => n != "Neg" || matches!(t, Ty::Int(i) if i.signed),
            Ty::F64 => ["Add", "Sub", "Mul", "Div", "Rem", "Neg", "Ord", "Show"].contains(&n),
            Ty::String | Ty::Vec(_) | Ty::Deque(_) if n == "Concat" => true,
            Ty::Bool if n == "Not" => true,
            _ if !matches!(n, "Ord" | "Hash" | "Show") => false,
            Ty::Bool | Ty::Char | Ty::String | Ty::Str | Ty::Never => true,
            Ty::Tup(v) => v.iter().all(|t| self.has_trait_in(t, k, seen)),
            Ty::Arr(t) | Ty::Vec(t) | Ty::Deque(t) | Ty::Slice(t) | Ty::Opt(t) | Ty::Ref(t) | Ty::Mut(t) => self.has_trait_in(t, k, seen),
            Ty::Map(k2, v) if n == "Show" => self.has_trait_in(k2, k, seen) && self.has_trait_in(v, k, seen),
            Ty::Set(t) if n == "Show" => self.has_trait_in(t, k, seen),
            Ty::Union(v) => n != "Ord" && v.iter().all(|t| self.has_trait_in(t, k, seen)),
            _ => false,
        }
    }
    pub fn need(&mut self, t: &Ty, n: &'static str, span: Span, msg: impl Into<String>) {
        self.push_need(What::Trait(t.clone(), n, span, msg.into()));
    }

    // ---- 作る ----
    /// 返すのは、関数の番号と、渡す数の入った変数
    fn intern_fn(&mut self, id: usize, args: Vec<Ty>, span: Span) -> Res<(usize, Nums)> {
        let (args, nums) = split_rts(&args);
        if let Some(i) = self.ins.fn_ids.get(&(id, args.clone())) {
            return Ok((*i, nums));
        }
        if self.ins.funcs.len() >= LIMIT || args.iter().any(|t| t.depth() > 50) {
            return err(span, "型の引数の組み合わせが増え続けています");
        }
        self.ins.funcs.push(None);
        let i = self.ins.funcs.len() - 1;
        self.ins.fn_ids.insert((id, args.clone()), i);
        self.ins.queue.push((i, id, args));
        Ok((i, nums))
    }
    /// 型の引数ごとの、メソッドの表。
    fn intern_adt(&mut self, i: usize, args: Vec<Ty>, span: Span) -> Res<(usize, Nums)> {
        let (args, nums) = split_rts(&args);
        if let Some(k) = self.ins.adt_ids.get(&(i, args.clone())) {
            return Ok((*k, nums));
        }
        let k = self.ins.vts.len();
        self.ins.vts.push(HashMap::new());
        self.ins.adt_ids.insert((i, args.clone()), k);
        let mut vt: Vec<(usize, usize)> = self.ts.adts[i].vt.iter().map(|(s, f)| (*s, *f)).collect();
        vt.sort();
        for (sel, f) in vt {
            let info = &self.ts.fns[f];
            if info.decl.body.is_none() || info.own > 0 {
                continue;
            }
            let fargs = info.owner.map_or(Some(info.fixed.clone()), |o| self.lift(i, &args, o)).unwrap_or_default();
            let f = self.intern_fn(f, fargs, span)?;
            self.ins.vts[k].insert(sel, f);
        }
        Ok((k, nums))
    }
    fn intern_con(&mut self, i: usize, v: Option<usize>, args: Vec<Ty>, span: Span) -> Res<(Rc<Con>, Nums)> {
        let ty = Ty::Adt(i, Rc::new(split_rts(&args).0));
        let (adt, slots) = self.intern_adt(i, args, span)?;
        let nums = slots.len();
        if let Some(c) = self.ins.cons.get(&(adt, v)) {
            return Ok((c.clone(), slots));
        }
        let a = &self.ts.adts[i];
        let names = |f: &[FieldT]| Shape::Named(f.iter().map(|f| f.name.clone()).collect());
        let c = Rc::new(match v {
            None => Con { id: a.con, ty: Some(ty), adt, name: a.name.clone(), shape: names(&a.fields), nums },
            Some(k) => {
                let v = &a.variants[k];
                let shape = if v.named { names(&v.fields) } else if v.fields.is_empty() { Shape::Unit } else { Shape::Tuple };
                Con { id: v.con, ty: None, adt, name: v.name.clone(), shape, nums }
            }
        });
        self.ins.cons.insert((adt, v), c.clone());
        Ok((c, slots))
    }
    /// 関数の呼び出し。型の引数は、後で決まってもよい
    pub fn call_h(&mut self, id: usize, args: Vec<Ty>, hs: Vec<H>, span: Span) -> H {
        self.may_fail(id, span);
        H::Call(self.call_id(id, args, span), hs, span)
    }
    pub fn call_id(&mut self, id: usize, args: Vec<Ty>, span: Span) -> usize {
        self.ins.calls.push((usize::MAX, vec![]));
        let k = self.ins.calls.len() - 1;
        self.ins.later.push(Later::Call(k, id, args, span));
        k
    }
    pub fn obj_h(&mut self, i: usize, v: Option<usize>, args: Vec<Ty>, fs: Vec<(usize, H)>, span: Span) -> H {
        self.ins.objs.push(None);
        let k = self.ins.objs.len() - 1;
        self.ins.later.push(Later::Obj(k, i, v, args, span));
        H::Obj(k, fs)
    }
    /// 関数を呼ぶときの型の引数。持ち主の分は決まっていて、関数自身の分は、書いてなければ推論する
    pub fn fn_args(&mut self, id: usize, mut owner: Vec<Ty>, ts: &[TyExpr], span: Span) -> Res<Vec<Ty>> {
        let info = self.ts.fns[id].clone();
        let (own, name) = (info.own, &info.decl.name);
        if owner.is_empty() {
            owner = info.fixed.clone();
        }
        if ts.is_empty() {
            owner.extend((0..own).map(|_| self.inf.var()));
            return Ok(owner);
        }
        let ts = ts.iter().map(|t| self.ty(t)).collect::<Res<Vec<_>>>()?;
        if own == ts.len() {
            owner.extend(ts);
        } else if own == 0 && owner.len() == ts.len() {
            // Stack::new<u64>() のように、型の引数を関数の所に書いたもの
            if !self.inf.unify_all(&owner, &ts) {
                return err(span, format!("{name} の型の引数が合いません"));
            }
        } else if own == 0 && owner.is_empty() {
            return err(span, format!("{name} に型の引数はありません"));
        } else {
            return err(span, format!("{name} の型の引数は {} 個ですが、{} 個書いています", own.max(owner.len()), ts.len()));
        }
        self.num_vars(&info.tps, &owner);
        Ok(owner)
    }
    pub fn sig_of(&self, id: usize, args: &[Ty]) -> (Vec<Ty>, Ty) {
        let (p, r) = &self.sigs[id];
        (p.iter().map(|t| t.subst(args)).collect(), r.subst(args))
    }
    /// `i<args>` を、先祖 `to` として見たときの、型の引数。
    pub fn lift(&self, mut i: usize, args: &[Ty], to: usize) -> Option<Vec<Ty>> {
        let mut args = args.to_vec();
        while i != to {
            let (p, pa) = self.ts.adts[i].parent.as_ref()?;
            args = pa.iter().map(|t| t.subst(&args)).collect();
            i = *p;
        }
        Some(args)
    }
}

/// 実行時に決まる数の変数を、付け替える。
fn move_rts(t: &Ty, f: &dyn Fn(usize) -> usize) -> Ty {
    match t {
        Ty::Rt(i) => Ty::Rt(f(*i)),
        t => t.map(&mut |t| move_rts(t, f)),
    }
}
fn rts_in(t: &Ty, out: &mut Nums) {
    if let Ty::Rt(i) = t
        && !out.contains(i)
    {
        out.push(*i);
    }
    t.map(&mut |t| {
        rts_in(t, out);
        Ty::Never
    });
}
/// 変数の番号を出てきた順の 0、1、.. に直す。呼ぶ側の変数が違っても、同じ関数を使い回せる
fn split_rts(args: &[Ty]) -> (Vec<Ty>, Nums) {
    let mut nums = vec![];
    args.iter().for_each(|t| rts_in(t, &mut nums));
    let args = args.iter().map(|t| move_rts(t, &|i| nums.iter().position(|x| *x == i).unwrap())).collect();
    (args, nums)
}
fn count_rts(args: &[Ty]) -> usize {
    split_rts(args).1.len()
}
