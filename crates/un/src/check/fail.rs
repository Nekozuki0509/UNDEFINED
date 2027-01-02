//! エラー。`fail` と `?` を読んで、関数がどのエラーで失敗するかを集める。
//!
//! 呼び出しを読むと、そのエラーは `pending` に入る。受けるのは次のどれかで、誰も受けなければ間違い。
//! - `f()?`: 今の関数のエラーに足す
//! - `f() else { .. }`、`f() else match { .. }`、`f() match { Ok(..) => .., Err(..) => .. }`: ここで受ける
//!
//! どれも、一番外側の呼び出しのエラーだけを受ける。`f(g(x)) else { .. }` では、`g` のエラーは受けない

use super::*;
use crate::parse::parse;

/// 関数の番号ごとの、エラーの型の番号
pub type Known = Vec<BTreeSet<usize>>;

/// まだ誰も受けていないエラーの、場所と、関数の名前
pub type Pending = (Span, String, BTreeSet<usize>);

/// 最初からある型。宣言の並びの先頭に置くので、番号は決まっている
pub const RESULT: usize = 0;
pub const INPUT: usize = 1;
pub const PARSE: usize = 2;

/// 最初からある型を足す。同じ名前で宣言したものがあれば、そちらが見える
pub fn with_prelude(f: &File) -> File {
    let mut f = f.clone();
    let mut types = parse(decl::PRELUDE).expect("PRELUDE").types;
    let taken = |n: &str| f.types.iter().any(|t| t.name == n) || f.traits.iter().any(|t| t.name == n) || f.unions.iter().any(|t| t.0 == n);
    for t in &mut types {
        if taken(&t.name) {
            t.name.insert(0, ' ');
        }
    }
    types.append(&mut f.types);
    f.types = types;
    f
}

impl Checker {
    /// 関数を1つ読み終えた。間違いがあっても、残りの関数は読む
    pub fn keep<X>(&mut self, id: usize, r: Res<X>) -> Option<X> {
        if self.found.len() <= id {
            self.found.resize(id + 1, BTreeSet::new());
        }
        let r = r.and_then(|x| if self.now.is_empty() { Ok(x) } else { self.may_throw(id).map(|_| x) });
        self.found[id].append(&mut self.now);
        match r {
            Ok(x) => Some(x),
            Err(e) => {
                self.first_error.get_or_insert(e);
                // 途中のものを片付ける
                (self.direct, self.outer, self.trying) = (false, 0, 0);
                (self.can_return, self.can_fail, self.ts.depth) = (true, true, 0);
                self.pending.clear();
                self.loops.clear();
                self.caps.clear();
                self.ins.later.clear();
                self.ins.needs.clear();
                None
            }
        }
    }
    /// 書いた約束より多くのエラーで失敗しないか。約束は、自分の `fails` と、合わせる元の trait や親の関数
    fn may_throw(&mut self, id: usize) -> Res<()> {
        let info = self.ts.fns[id].clone();
        let (span, name) = (info.decl.span, &info.decl.name);
        if let Some(w) = &info.fails
            && !within(&self.now, w)
        {
            let more = self.names(&self.now.difference(w).copied().collect());
            return err_help(span, format!("{name} は、fails に書いていないエラーで失敗するかもしれません ({more})"), "fails に足すか、中で else { .. } を使って受けます");
        }
        for g in self.bases(id) {
            let w = self.allowed(g);
            if !within(&self.now, &w) {
                let more = self.names(&self.now.difference(&w).copied().collect());
                let help = format!("元の {name} に fails {more} と書くか、中で else {{ .. }} を使って受けます");
                return err_help(span, format!("{name} は trait か親に合わせた関数ですが、元の関数に無いエラーで失敗するかもしれません ({more})"), help);
            }
        }
        Ok(())
    }
    /// `id` が合わせている、trait や親の関数
    fn bases(&self, id: usize) -> Vec<usize> {
        let f = &self.ts.fns[id];
        let Some(i) = f.owner else { return vec![] };
        let mut ups = vec![];
        let mut at = &self.ts.adts[i];
        while let Some((p, _)) = &at.parent {
            at = &self.ts.adts[*p];
            ups.push(at);
        }
        let me = &self.ts.adts[i];
        let mut out: Vec<usize> = vec![];
        for (s, _) in me.vt.iter().filter(|v| *v.1 == id) {
            out.extend(ups.iter().filter_map(|a| a.vt.get(s)));
            out.extend(self.ts.traits.iter().flat_map(|t| &t.methods).filter(|m| m.1 == *s).map(|m| m.2));
        }
        let fixed = me.traits.iter().flat_map(|k| &self.ts.traits[*k].statics);
        out.extend(fixed.filter(|s| s.0 == f.decl.name && (f.decl.alt.is_none() || self.sigs[s.1].0 == self.sigs[id].0)).map(|s| s.1));
        out.retain(|g| *g != id);
        out.sort();
        out.dedup();
        out
    }
    /// 合わせる関数が失敗してよいエラー。書いてなければ、本体のエラーまで
    fn allowed(&mut self, id: usize) -> BTreeSet<usize> {
        match &self.ts.fns[id].fails {
            Some(s) => s.clone(),
            None => self.fails_of(id),
        }
    }
    /// 実行時の型で決まる呼び出しのエラー。動く関数が1つに決まるなら、その関数の分だけ
    pub fn fails_virt(&mut self, sel: usize, f: usize, t: &Ty) -> BTreeSet<usize> {
        fn same(c: &Checker, i: usize, sel: usize, f: usize) -> bool {
            let a = &c.ts.adts[i];
            a.vt.get(&sel) == Some(&f) && a.kids.iter().all(|k| same(c, *k, sel, f))
        }
        match t {
            Ty::Adt(i, _) | Ty::Dyn(i, _) if same(self, *i, sel, f) => self.fails_of(f),
            _ => self.allowed(f),
        }
    }
    /// `fails` の後に書いた型。親を書けば、その子も入る
    pub fn fails_ty(&mut self, e: &Fails) -> Res<BTreeSet<usize>> {
        let Fails::Of(t) = e else { return Ok(BTreeSet::from([ANY])) };
        let ty = self.ty(t)?;
        let mut out = BTreeSet::new();
        for t2 in if let Ty::Union(v) = &ty { v.to_vec() } else { vec![ty] } {
            match t2 {
                Ty::Adt(i, _) if self.ts.adts[i].is_error => self.kinds_of(i, &mut out),
                t2 => return err_help(t.span, format!("fails の後には、error を書きます。{} は違います", self.show(&t2)), "どのエラーでもよいなら fails _ と書きます"),
            }
        }
        Ok(out)
    }
    /// 関数に渡すもの。`fails _` の引数なら、渡した関数のエラーを覚えておく
    pub fn pass(&mut self, e: &Expr, t: &Ty, k: usize, passed: &mut Vec<(usize, BTreeSet<usize>)>) -> Res<H> {
        match t {
            Ty::Fn(p, r, fx) if fx.contains(&of_arg(k)) => {
                let any = BTreeSet::from([ANY]);
                let t = Ty::Fn(p.clone(), r.clone(), Rc::new(any.clone()));
                self.last_fx = None;
                let h = self.to(e, &t)?;
                passed.push((k, self.last_fx.take().map_or(any, |e| (*e).clone())));
                Ok(h)
            }
            t => self.to(e, t),
        }
    }
    /// `xs.map(|x| ..)` などの、その場で動く `|x| ..` の中を読む。`?` と `fail` は、この `|x|` から抜ける。2つ目は、そのエラー
    pub fn inner<X>(&mut self, f: impl FnOnce(&mut Self) -> Res<X>) -> Res<(X, BTreeSet<usize>)> {
        let (loops, now, before) = (std::mem::take(&mut self.loops), std::mem::take(&mut self.now), self.uninit.clone());
        let can = (self.can_return, self.can_fail);
        (self.can_return, self.can_fail) = (false, true);
        let r = self.scoped(f);
        (self.can_return, self.can_fail) = can;
        (self.loops, self.uninit) = (loops, before);
        let fx = std::mem::replace(&mut self.now, now);
        Ok((r?, fx))
    }
    /// 一度も役に立たなかった `?`。型の引数ごとに読み直すので、全部の回を見て決める
    pub fn useless_tries(&self) -> Vec<Span> {
        let good: BTreeSet<Span> = self.tries.iter().filter(|t| t.1).map(|t| t.0).collect();
        let bad: BTreeSet<Span> = self.tries.iter().filter(|t| !t.1 && !good.contains(&t.0)).map(|t| t.0).collect();
        bad.into_iter().collect()
    }
    /// 今回わかったことを足す。呼んだ関数のエラーが増えていれば true
    pub fn learn(&mut self) -> bool {
        let n = self.fails.len().max(self.found.len());
        self.fails.resize(n, BTreeSet::new());
        let mut more = false;
        for (i, s) in std::mem::take(&mut self.found).into_iter().enumerate() {
            more |= self.asked.contains(&i) && !s.is_subset(&self.fails[i]);
            self.fails[i].extend(s);
        }
        more
    }
    /// この関数のエラー。まだ読んでいなければ、空と答えておく。本体が無ければ、`fails` に書いたもの
    pub fn fails_of(&mut self, id: usize) -> BTreeSet<usize> {
        let f = &self.ts.fns[id];
        if f.decl.body.is_none() {
            return f.fails.clone().unwrap_or_default();
        }
        self.asked.insert(id);
        self.fails.get(id).cloned().unwrap_or_default()
    }
    pub fn may_fail(&mut self, id: usize, span: Span) {
        let s = self.fails_of(id);
        let name = self.ts.fns[id].decl.name.clone();
        self.raise(s, &name, span);
    }
    /// 呼び出しのエラーを、受けてもらうまで置いておく
    pub fn raise(&mut self, s: BTreeSet<usize>, name: &str, span: Span) {
        let passed = std::mem::take(&mut self.passed);
        let mut out = BTreeSet::new();
        for i in s {
            // 関数の外では、渡した関数のエラーに変わる。自分の引数の関数を呼んだのなら、そのまま
            match passed.iter().find(|p| of_arg(p.0) == i) {
                Some(p) => out.extend(&p.1),
                None => drop(out.insert(i)),
            }
        }
        let at = (self.reading.0, span);
        if self.reading.1 {
            self.wide.entry(at).or_default().extend(&out);
        } else if let Some(w) = self.wide.get(&at) {
            out.extend(w);
        }
        if !out.is_empty() {
            self.throwing.insert(span);
            self.pending.push((span, name.into(), out));
        }
    }
    fn names(&self, s: &BTreeSet<usize>) -> String {
        let mut v: Vec<String> = s.iter().filter_map(|i| self.ts.adts.get(*i)).map(|a| a.name.trim().to_string()).collect();
        if s.len() > v.len() {
            v.push("_".into());
        }
        v.join(" | ")
    }
    /// どのエラーかわからないものがあれば、全部の種類にする
    fn every(&self, s: &BTreeSet<usize>) -> BTreeSet<usize> {
        let n = self.ts.adts.len();
        let known = s.iter().copied().filter(|i| *i < n);
        if s.iter().all(|i| *i < n) {
            return known.collect();
        }
        known.chain((0..n).filter(|i| self.ts.adts[*i].is_error && !(self.ts.adts[*i].sealed && !self.ts.adts[*i].kids.is_empty()))).collect()
    }
    /// `mark` より後に出たエラーは、誰も受けていない。
    pub fn settle(&mut self, mark: usize) -> Res<()> {
        let first = self.pending.drain(mark..).next();
        match first {
            Some((span, name, s)) => err_help(span, format!("{name} は失敗するかもしれません ({})", self.names(&s)), "呼び出し元へ伝えるなら ? を付け、ここで受けるなら else { .. } を書きます"),
            None => Ok(()),
        }
    }
    /// 呼び出しを読んで、そのエラーを受け取る。受けるのは一番外側の呼び出しの分だけで、引数の中などは、そこで受けてもらう
    pub fn catching(&mut self, e: &Expr) -> Res<(R, Vec<Pending>)> {
        let mark = self.pending.len();
        self.direct = true;
        let r = self.expr(e, None)?;
        self.direct = false;
        Ok((r, self.pending.drain(mark..).collect()))
    }
    /// `i` かその子の、実際の型になりうるものを足す
    pub fn kinds_of(&self, i: usize, out: &mut BTreeSet<usize>) {
        // 親子が輪になっていても止まる。間違いは、後で知らせる
        let mut todo = vec![i];
        let mut seen = BTreeSet::new();
        while let Some(i) = todo.pop().filter(|i| seen.insert(*i)) {
            let kids = &self.ts.error_kids[i];
            if !self.ts.adts[i].sealed || kids.is_empty() {
                out.insert(i);
            }
            todo.extend(kids);
        }
    }
    /// 関数を抜ける書き方を、ここで使えるか
    pub fn leaves(&self, span: Span, what: &str) -> Res<()> {
        if self.can_fail { Ok(()) } else { err_help(span, format!("ここでは {what} を使えません"), "定数や既定値の中では使えません。else で受けます") }
    }
    /// `a?`
    pub fn try_(&mut self, a: &Expr, span: Span) -> Res<R> {
        let at = Span { lo: span.hi - 1, hi: span.hi };
        let (r, all) = self.catching(a)?;
        let all: BTreeSet<usize> = all.into_iter().flat_map(|p| p.2).collect();
        let (h, t) = self.value(r, a.span)?;
        if !all.is_empty() {
            self.leaves(span, "?")?;
            self.tries.push((at, true));
            self.now.extend(all);
            return Ok(val(H::Pass(b(h), at), t));
        }
        if let Ty::Opt(x) = self.inf.get(&t) {
            if !self.can_return {
                return err_help(span, "ここでは Option に ? を使えません", "else で受けるか、for で書きます");
            }
            let Ty::Opt(_) = self.inf.get(&self.ret) else {
                return err_help(span, "Option に ? を使えるのは、Option を返す関数の中だけです", "else { fail 理由 { .. } } のように、失敗の理由を書きます");
            };
            self.tries.push((at, true));
            return Ok(val(H::Else(b(H::Unwrap(b(h), span)), b(H::Return(b(H::Const(Value::None)))), Span::default()), (*x).clone()));
        }
        self.tries.push((at, false));
        Ok(val(h, t))
    }
    /// 中の失敗を、`message` を持つエラーに変える。
    pub fn or_err(&mut self, h: H, e: usize, span: Span) -> H {
        let H::Obj(k, _) = self.obj_h(e, None, vec![], vec![], span) else { unreachable!() };
        H::OrErr(b(h), k, span)
    }
    /// `match` の対象を読む。腕に `Ok` か `Err` があって、値が `Result` でなければ、失敗したかどうかを値にする
    pub fn subject(&mut self, s: &Expr, arms: &[Arm]) -> Res<R> {
        fn result(p: &Pat) -> bool {
            match &p.k {
                P::Con(None, n, _) => n == "Ok" || n == "Err",
                P::Or(v) => v.iter().any(result),
                _ => false,
            }
        }
        if !arms.iter().any(|a| a.pat.as_ref().is_some_and(result)) {
            return self.expr(s, None);
        }
        let (r, all) = self.catching(s)?;
        if all.is_empty() {
            let (R::Val { ty, .. } | R::Pl { ty, .. }) = &r;
            let t = self.unref(ty);
            return match t {
                Ty::Adt(i, _) if self.ts.adts[i].is_enum => Ok(r),
                // 失敗することがまだわかっていないだけかもしれないので、読み直しで決まる
                _ => err(s.span, "失敗することが無いので、Ok と Err や else |e| では受けられません"),
            };
        }
        let (h, t) = self.value(r, s.span)?;
        Ok(self.caught(h, t, all.into_iter().flat_map(|p| p.2).collect(), s.span))
    }
    /// エラー全体の型と、union なら包み方
    fn errs(&mut self, all: &BTreeSet<usize>, span: Span) -> (Ty, Errs) {
        let all = &self.every(all);
        let mut ms: Vec<(String, usize)> = all.iter().map(|i| (self.ts.adts[*i].name.clone(), *i)).collect();
        ms.sort();
        let adt = |i: usize| Ty::Adt(i, Rc::default());
        let (e, cases) = match &ms[..] {
            [(_, i)] => (adt(*i), vec![]),
            _ => {
                let cases = ms.iter().map(|(_, i)| (self.ts.adts[*i].con, self.case_con(&adt(*i)))).collect();
                (Ty::Union(Rc::new(ms.iter().map(|m| adt(m.1)).collect())), cases)
            }
        };
        let ty = self.id(&e, span);
        (e, Errs { cases, ty })
    }
    /// `a else match { .. }` と `a else |e| { .. }`。受けきれなかった種類は、外側が受ける
    pub fn else_match(&mut self, a: &Expr, arms: &[Arm], span: Span, want: Option<&Ty>) -> Res<R> {
        let (r, pend) = self.catching(a)?;
        let (h, t) = match want {
            Some(w) => (self.coerce(r, w, a.span)?, w.clone()),
            None => self.value(r, a.span)?,
        };
        let all: BTreeSet<usize> = pend.iter().flat_map(|p| p.2.clone()).collect();
        if all.is_empty() {
            return err_help(a.span, "失敗することが無いので、エラーは受けられません", "Option や添字の失敗を受けるなら、|e| や match を付けずに else { .. } と書きます");
        }
        let (e, errs) = self.errs(&all, span);
        let before = self.uninit.clone();
        let mut ends = vec![before.clone()];
        let (rows, _) = self.rows(arms, &e, Via::Own, &mut Some(t.clone()), &mut ends, None)?;
        self.merge_all(ends, before);
        let pats: Vec<&Pat> = arms.iter().filter(|a| a.guard.is_none()).filter_map(|a| a.pat.as_ref()).collect();
        // どのエラーかわからないものは、全部を受ける腕だけが受けきれる
        let whole = arms.iter().any(|a| a.guard.is_none() && a.pat.as_ref().is_none_or(|p| matches!(p.k, P::Bind(..) | P::Wild)));
        let n = self.ts.adts.len();
        let done = |s: &mut Self, i: usize| whole || i < n && s.missing(&Ty::Adt(i, Rc::default()), &pats).is_none();
        let rest: BTreeSet<usize> = all.iter().copied().filter(|i| !done(self, *i)).collect();
        for (at, name, s) in pend {
            let s: BTreeSet<usize> = s.intersection(&rest).copied().collect();
            if !s.is_empty() {
                self.pending.push((at, name, s));
            }
        }
        Ok(val(H::Sift(b(h), rows, errs, span), t))
    }
    /// `h` の結果か、`all` のどれかのエラーかを、`Result` の値にする。
    fn caught(&mut self, h: H, t: Ty, all: BTreeSet<usize>, span: Span) -> R {
        let (e, errs) = self.errs(&all, span);
        let args = vec![t, e];
        let mut con = |k| {
            let H::Obj(k, _) = self.obj_h(RESULT, Some(k), args.clone(), vec![], span) else { unreachable!() };
            k
        };
        let (ok, err) = (con(0), con(1));
        val(H::Catch(b(h), Catch { ok, err, errs }), Ty::Adt(RESULT, Rc::new(args)))
    }
    /// `read { .. }?` と `read { .. } else |e| { .. }`
    pub fn read_or(&mut self, h: H, on: &OnFail, span: Span) -> Res<(H, Ty)> {
        match on {
            OnFail::Pass(s) => {
                self.leaves(*s, "?")?;
                self.now.insert(INPUT);
                Ok((H::Pass(b(h), *s), unit()))
            }
            OnFail::Bind(p, body) => {
                let R::Val { h, .. } = self.caught(h, unit(), BTreeSet::from([INPUT]), span) else { unreachable!() };
                let (q, eh) = self.scoped(|c| {
                    let q = c.pat(p, &Ty::Adt(INPUT, Rc::default()), false)?;
                    let (eh, t) = c.block(body, Some(&unit()))?;
                    if c.inf.get(&t) != Ty::Never {
                        return err_help(body.span, "読めなかったときは、この先へ進めません", "return などで抜けます");
                    }
                    Ok((q, eh))
                })?;
                let con = |k: usize, v| PatH::Obj(vec![self.ts.adts[RESULT].variants[k].con], v);
                let arms = vec![(Some(con(0, vec![])), None, unit_h()), (Some(con(1, vec![(0, q)])), None, eh)];
                Ok((H::Match(b(h), arms, span), unit()))
            }
            _ => unreachable!(),
        }
    }
}
