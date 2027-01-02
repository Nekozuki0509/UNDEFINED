//! エラー。`fail` と `?` を読んで、関数がどのエラーで失敗するかを集める。
//!
//! 呼び出しを読むと、そのエラーは `pending` に入る。受けるのは次のどれかで、誰も受けなければ間違い。
//! - `f()?`: 今の関数のエラーに足す
//! - `f() else { .. }`、`f() else match { .. }`、`f() match { Ok(..) => .., Err(..) => .. }`: ここで受ける
//!
//! どれも、一番外側の呼び出しのエラーだけを受ける。`f(g(x)) else { .. }` では、`g` のエラーは受けない

use super::*;
use crate::parse::parse;

/// 前に読んだときに、わかったこと
#[derive(Default)]
pub struct Known {
    /// 関数の番号ごとの、エラーの型の番号
    pub fails: Vec<BTreeSet<usize>>,
    pub slots: Rc<HashMap<usize, BTreeSet<usize>>>,
    pub made: HashMap<usize, BTreeSet<usize>>,
    /// どこかで、大事なものとして投げたエラー
    pub raised: BTreeSet<usize>,
}

/// まだ誰も受けていないエラーの、場所と、関数の名前と、trait や親の関数なら、失敗する実装の1つ
pub type Pending = (Span, String, BTreeSet<usize>, Option<usize>);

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

/// `a?` のうち、失敗した呼び出しの部分。`load(x)?.save()?` の2つ目なら `save()?` だけ
fn hop(a: &Expr, hi: u32) -> Span {
    match &a.k {
        E::Method(x, ..) => Span { lo: x.span.hi, hi },
        E::Else(x, _) | E::ElseMatch(x, _) => hop(x, x.span.hi),
        _ => Span { lo: a.span.lo, hi },
    }
}
/// 大事なエラーを、受ける所の外まで運ぶ
pub fn warm(h: H, hot: &[usize]) -> H {
    if hot.is_empty() { h } else { H::Hot(b(h), hot.to_vec()) }
}
pub fn cool(h: H, hot: &[usize]) -> H {
    if hot.is_empty() { h } else { H::Cool(b(h)) }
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
            && let more = self.beyond(w)
            && !more.is_empty()
        {
            let more = self.names(&more);
            return err_help(span, format!("{name} は、fails に書いていないエラーで失敗するかもしれません ({more})"), "fails に足すか、中で else { .. } を使って受けます");
        }
        for g in self.bases(id) {
            if self.free(g) {
                continue;
            }
            let w = self.allowed(g);
            let more = self.beyond(&w);
            if !more.is_empty() {
                let more = self.names(&more);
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
    /// 今読んでいる関数のエラーのうち、`w` に無いもの
    fn beyond(&self, w: &BTreeSet<usize>) -> BTreeSet<usize> {
        let w = self.inf.resolve(w);
        self.inf.resolve(&self.now).into_iter().filter(|i| !covers(&w, *i)).collect()
    }
    /// 外から見えず、`fails` も書いていない関数。実装がどれも見えているので、合わせる側に制限は要らない
    fn free(&self, id: usize) -> bool {
        let f = &self.ts.fns[id];
        f.fails.is_none() && !f.decl.attrs.open
    }
    /// この関数に合わせて書いた関数
    fn impls(&mut self, id: usize) -> Vec<usize> {
        if let Some(v) = self.impls.get(&id) {
            return v.clone();
        }
        let name = &self.ts.fns[id].decl.name;
        let v: Vec<usize> = (0..self.ts.fns.len()).filter(|g| *g != id && self.ts.fns[*g].decl.name == *name && self.bases(*g).contains(&id)).collect();
        self.impls.insert(id, v.clone());
        v
    }
    /// 合わせる関数が失敗してよいエラー。書いてなければ、今ある実装の合計。外から見えるなら、本体のエラーまで
    fn allowed(&mut self, id: usize) -> BTreeSet<usize> {
        match &self.ts.fns[id].fails {
            Some(s) => s.clone(),
            None if self.free(id) => {
                let mut all = self.own_fails(id);
                for g in self.impls(id) {
                    all.extend(self.own_fails(g));
                }
                all
            }
            None => self.own_fails(id),
        }
    }
    /// 実行時の型で決まる呼び出しのエラー。動く関数が1つに決まるなら、その関数の分だけ
    pub fn fails_virt(&mut self, sel: usize, f: usize, t: &Ty) -> BTreeSet<usize> {
        fn all(c: &Checker, i: usize, sel: usize, out: &mut BTreeSet<usize>) {
            let a = &c.ts.adts[i];
            out.extend(a.vt.get(&sel));
            a.kids.iter().for_each(|k| all(c, *k, sel, out));
        }
        let (Ty::Adt(i, _) | Ty::Dyn(i, _)) = t else { return self.allowed(f) };
        let mut v = BTreeSet::new();
        all(self, *i, sel, &mut v);
        if v.len() > 1 && !self.free(f) {
            return self.allowed(f);
        }
        v.into_iter().flat_map(|g| self.fails_of(g)).collect()
    }
    /// 失敗する実装の1つ
    pub fn culprit(&mut self, f: usize, t: &Ty, sel: usize) -> Option<usize> {
        if !self.free(f) {
            return None;
        }
        let mut v = self.impls(f);
        v.insert(0, f);
        // 型がわかっているなら、その型とその子の中から
        if let Ty::Adt(i, _) | Ty::Dyn(i, _) = t {
            v.retain(|g| self.ts.adts.iter().enumerate().any(|(j, a)| a.vt.get(&sel) == Some(g) && (j == *i || self.is_child(j, *i))));
        }
        v.into_iter().find(|g| self.fails.get(*g).is_some_and(|s| !self.inf.resolve(s).is_empty()))
    }
    /// `fails` の後に書いた型。親を書けば、その子も入る
    pub fn fails_ty(&mut self, e: &Fails) -> Res<BTreeSet<usize>> {
        let mut out: BTreeSet<usize> = e.any.then_some(ANY).into_iter().collect();
        let mut all = vec![];
        for (mark, t) in &e.of {
            let ty = self.ty(t)?;
            let v = if let Ty::Union(v) = &ty { v.to_vec() } else { vec![ty] };
            all.extend(v.into_iter().map(|t2| (*mark, t, t2)));
        }
        for (mark, t, t2) in all {
            match t2 {
                Ty::Adt(i, _) if self.ts.adts[i].is_error => {
                    let mut kinds = BTreeSet::new();
                    self.kinds_of(i, &mut kinds);
                    out.extend(kinds.into_iter().map(|k| self.level(k, mark)));
                }
                t2 => return err_help(t.span, format!("fails の後には、error を書きます。{} は違います", self.show(&t2)), "どのエラーでもよいなら fails _ と書きます"),
            }
        }
        Ok(out)
    }
    /// 関数に渡すもの。`fails _` の引数なら、渡した関数のエラーを覚えておく
    pub fn pass(&mut self, e: &Expr, t: &Ty, k: usize, passed: &mut Vec<(usize, BTreeSet<usize>)>) -> Res<H> {
        match t {
            Ty::Fn(p, r, fx) => {
                // どの関数でもよい引数と、`fails` を書いていない引数は、渡したもののエラーに変わる
                let key = fx.0.iter().copied().find(|i| *i == of_arg(k) || is_slot(*i));
                let t = if key == Some(of_arg(k)) { Ty::Fn(p.clone(), r.clone(), Fx::new([ANY])) } else { t.clone() };
                self.last_fx = None;
                let h = self.to(e, &t)?;
                if let Some(key) = key {
                    passed.push((key, self.last_fx.take().map_or(BTreeSet::from([ANY]), |e| (*e.0).clone())));
                }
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
        let hook = self.hook.take();
        let r = self.scoped(f);
        self.hook = hook;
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
        if self.ts.fns[id].decl.body.is_none() { self.allowed(id) } else { self.own_fails(id) }
    }
    fn own_fails(&mut self, id: usize) -> BTreeSet<usize> {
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
            // 最初からあるエラーは、ここで大事かどうかが決まる
            let i = if i == PARSE || i == INPUT { self.level(i, None) } else { i };
            // 関数の外では、渡した関数のエラーに変わる。自分の引数の関数を呼んだのなら、そのまま
            match passed.iter().find(|p| p.0 == i) {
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
        let of = self.cause.take();
        let all = self.inf.resolve(&out);
        self.seen.extend(all.iter().map(|i| kind(*i)));
        if !all.is_empty() {
            self.throwing.insert(span);
            self.pending.push((span, name.into(), out, of));
        }
    }
    fn names(&self, s: &BTreeSet<usize>) -> String {
        let s = self.inf.resolve(s);
        // 両方ありうるなら、大事なほうだけを見せる
        let mut v: Vec<String> = s.iter().filter(|i| !s.contains(&i.wrapping_add(CRIT))).filter_map(|i| Some(format!("{}{}", if is_crit(*i) { "@critical " } else { "" }, self.ts.adts.get(kind(*i))?.name.trim()))).collect();
        if s.iter().any(|i| is_open(*i)) {
            v.push("_".into());
        }
        v.join(" | ")
    }
    /// どのエラーかわからないものがあれば、全部の種類にする
    fn every(&self, s: &BTreeSet<usize>) -> BTreeSet<usize> {
        let n = self.ts.adts.len();
        let s: BTreeSet<usize> = self.inf.resolve(s).into_iter().map(kind).collect();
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
            Some((span, name, s, of)) => {
                // 大事なものは、名前を書くまで受けたことにならない
                let hot = self.inf.resolve(&s).into_iter().find(|i| is_crit(*i)).map(|i| self.ts.adts[kind(i)].name.trim().to_string());
                let help = match hot {
                    Some(n) => format!("{n} は @critical なので、else match {{ {n} e => .. }} のように名前を書いて受けるか、? で呼び出し元へ伝えます"),
                    None => "呼び出し元へ伝えるなら ? を付け、ここで受けるなら else { .. } を書きます".into(),
                };
                let r = err_help(span, format!("{name} は失敗するかもしれません ({})", self.names(&s)), help);
                r.map_err(|mut e| {
                    e.why = self.why(&s, of);
                    e
                })
            }
            None => Ok(()),
        }
    }
    /// どれが失敗するのかを、エラーの文に足す
    fn why(&mut self, s: &BTreeSet<usize>, of: Option<usize>) -> Option<(String, Span)> {
        if let Some(g) = of {
            let f = &self.ts.fns[g];
            let who = f.self_ty.as_ref().map_or(String::new(), |t| format!("{} の ", self.show(t)));
            return Some((who, f.decl.span));
        }
        // 集めた所を順にたどって、関数を作った所を探す
        let (mut todo, mut seen): (Vec<usize>, _) = (s.iter().copied().filter(|i| is_slot(*i)).collect(), BTreeSet::new());
        while let Some(i) = todo.pop() {
            if !seen.insert(i) {
                continue;
            }
            if let Some(own) = self.made.get(&i) {
                // 中で呼んだ、引数の関数のせいなら、さらにたどる
                if own.iter().any(|i| !is_slot(*i)) {
                    return Some((String::new(), slot_span(i)));
                }
            }
            todo.extend(self.inf.slots.get(&i).into_iter().flatten().filter(|i| is_slot(**i)));
        }
        None
    }
    /// ここで作った関数のエラー。変数に入れたものに、後で別の関数を入れることもあるので、集める所も付ける
    pub fn made_here(&mut self, mut s: BTreeSet<usize>, span: Span) -> Fx {
        self.inf.fns = true;
        let i = slot(span);
        self.made.insert(i, s.clone());
        let inner: BTreeSet<usize> = s.iter().copied().filter(|i| !is_open(*i)).collect();
        if !inner.is_empty() {
            Rc::make_mut(&mut self.inf.slots).entry(i).or_default().extend(inner);
        }
        s.insert(i);
        Fx::new(s)
    }
    /// 上書きした関数に `fails` を書いたとき、元の関数の代わりに使えるか
    pub fn check_over(&mut self) -> Res<()> {
        for (id, (ps, r)) in std::mem::take(&mut self.over) {
            let (mine, back) = self.sigs[id].clone();
            let mut pairs: Vec<(&Ty, &Ty)> = ps.iter().zip(&mine).collect();
            pairs.push((&back, &r));
            for (got, want) in pairs {
                if !self.fits(got, want) {
                    let d = self.ts.fns[id].decl.clone();
                    return err_help(d.span, format!("{} の fails が、元と合いません", d.name), format!("{} として使われることがありますが、{} です", self.show(want), self.show(got)));
                }
            }
        }
        Ok(())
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
            let hop = hop(a, span.hi);
            let (h, all) = self.hooked(h, all, hop)?;
            self.now.extend(all);
            return Ok(val(H::Pass(b(h), hop), t));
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
    /// `?` で伝える前に、`@try` の処理を通す。返すのは、通した後に伝わるエラー
    fn hooked(&mut self, h: H, all: BTreeSet<usize>, span: Span) -> Res<(H, BTreeSet<usize>)> {
        let Some((hook, names)) = self.hook.take() else { return Ok((h, all)) };
        self.hooks.entry(hook.span).and_modify(|h| h.0 = true);
        // `?` の周りの変数は見えない。見えるのは、関数の引数だけ
        let scopes = std::mem::replace(&mut self.scopes, vec![names.clone()]);
        let (loops, before) = (std::mem::take(&mut self.loops), self.uninit.clone());
        let can_return = std::mem::replace(&mut self.can_return, false);
        let r = self.hook_arms(&hook, &all, span);
        (self.scopes, self.loops, self.can_return, self.uninit) = (scopes, loops, can_return, before);
        self.hook = Some((hook, names));
        let (rows, errs, out) = r?;
        // 全部そのまま伝わるなら、引数の関数のエラーなどの区別を残す
        let out = if out == self.inf.resolve(&all) { all } else { out };
        Ok((H::Sift(b(h), rows, errs, span), out))
    }
    #[allow(clippy::type_complexity)]
    fn hook_arms(&mut self, hook: &Hook, all: &BTreeSet<usize>, span: Span) -> Res<(Vec<(Option<PatH>, Option<H>, H)>, Errs, BTreeSet<usize>)> {
        let mut left = self.inf.resolve(all);
        let (e, mut errs) = self.errs(&left, span);
        errs.hook = true;
        let (mut rows, mut out) = (vec![], BTreeSet::new());
        for a in &hook.arms {
            let names = a.pat.as_ref().map(|p| self.named_errors(p)).transpose()?.flatten();
            let hit: BTreeSet<usize> = left.iter().copied().filter(|i| is_open(*i) || names.as_ref().is_none_or(|n| n.contains(&kind(*i)))).collect();
            if hit.is_empty() {
                continue;
            }
            self.hooks.entry(a.span).and_modify(|h| h.0 = true);
            let exact = self.named_arms(std::slice::from_ref(a), false)?;
            let mut ty = None;
            self.soft = Some(Rc::new(hit.clone()));
            rows.extend(self.rows(std::slice::from_ref(a), &e, Via::Own, &mut ty, &mut vec![], None)?.0);
            if ty.is_none() {
                // ここで別のエラーに変わる。大事なものは、名前を書いたときだけ変えられる
                if let Some(i) = hit.iter().find(|i| is_crit(**i) && !exact.contains(&kind(**i))) {
                    let n = self.ts.adts[kind(*i)].name.trim();
                    return err_help(a.span, format!("{n} は @critical なので、名前を書かずに別のエラーには変えられません"), format!("{n} e => .. の腕を書きます"));
                }
            } else {
                out.extend(&hit);
            }
            // この腕で必ず止まるもの
            let n = self.ts.adts.len();
            for i in hit {
                let whole = a.pat.as_ref().is_none_or(|p| matches!(p.k, P::Bind(..) | P::Wild));
                if a.guard.is_none() && (whole || kind(i) < n && self.missing(&Ty::Adt(kind(i), Rc::default()), &[a.pat.as_ref().unwrap()]).is_none()) {
                    left.remove(&i);
                }
            }
        }
        out.extend(left);
        Ok((rows, errs, out))
    }
    /// 中の失敗を、`message` を持つエラーに変える。
    pub fn or_err(&mut self, h: H, e: usize, span: Span) -> H {
        let H::Obj(k, _) = self.obj_h(e, None, vec![], vec![], span) else { unreachable!() };
        H::OrErr(b(h), k, span)
    }
    /// `match` の対象を読む。腕に `Ok` か `Err` があって、値が `Result` でなければ、失敗したかどうかを値にする
    /// 2つ目は、起きないエラーの腕を除いたもの。3つ目は、起きたエラーを受けるときだけあり、失敗することがあるか
    #[allow(clippy::type_complexity)]
    pub fn subject(&mut self, s: &Expr, arms: &[Arm]) -> Res<(R, Option<Vec<Arm>>, Option<bool>)> {
        fn result(p: &Pat) -> bool {
            match &p.k {
                P::Con(None, n, _) => n == "Ok" || n == "Err",
                P::Or(v) => v.iter().any(result),
                _ => false,
            }
        }
        if !arms.iter().any(|a| a.pat.as_ref().is_some_and(result)) {
            return Ok((self.expr(s, None)?, None, None));
        }
        let (r, all) = self.catching(s)?;
        let named = self.named_arms(arms, true)?;
        let (all, hot) = self.part(all, &named);
        if all.is_empty() && hot.is_empty() {
            let (R::Val { ty, .. } | R::Pl { ty, .. }) = &r;
            let t = self.unref(ty);
            if matches!(t, Ty::Adt(i, _) if self.ts.adts[i].is_enum) {
                return Ok((r, None, None));
            }
            self.later(err(s.span, "失敗することが無いので、Ok と Err や else |e| では受けられません"))?;
        }
        let (h, t) = self.value(r, s.span)?;
        let all = all.into_iter().flat_map(|p| p.2).collect::<BTreeSet<_>>();
        let arms = self.alive(arms, &all)?;
        self.soft = Some(Rc::new(self.inf.resolve(&all)));
        let (some, all) = if all.is_empty() { (false, BTreeSet::from([PARSE])) } else { (true, all) };
        let R::Val { h, ty, .. } = self.caught(warm(h, &hot), t, all, s.span) else { unreachable!() };
        Ok((val(cool(h, &hot), ty), arms, Some(some)))
    }
    /// この種類のエラーは、ふだん大事か。近い親に書いたものが先
    pub fn level(&self, i: usize, mark: Option<bool>) -> usize {
        let crit = mark.unwrap_or_else(|| {
            let (mut at, mut left) = (Some(i), self.ts.error_parent.len());
            while let Some(k) = at.filter(|_| left > 0) {
                if let Some(c) = self.ts.crits.get(&k) {
                    return *c;
                }
                (at, left) = (self.ts.error_parent[k], left - 1);
            }
            false
        });
        if crit { i + CRIT } else { i }
    }
    /// `fail a`。投げ直したものは、印が無ければ、受けたときの扱いを引き継ぐ
    pub fn throw(&mut self, a: &Expr, h: &H, many: &[usize], mark: Option<bool>) -> Option<bool> {
        let made = matches!(h, H::Obj(..));
        let from = if let E::Var(n) = &a.k { self.lookup(n).and_then(|i| self.vars[i].errs.clone()) } else { None };
        for i in many {
            let mut kinds = BTreeSet::new();
            if made {
                kinds.insert(*i);
            } else {
                self.kinds_of(*i, &mut kinds);
            }
            for k in kinds {
                // 受けた中に無い種類は、ここには来ない
                if from.as_ref().is_some_and(|f| !f.contains(&k) && !f.contains(&(k + CRIT)) && !f.iter().any(|i| is_open(*i))) {
                    continue;
                }
                let had: Vec<usize> = from.iter().flat_map(|f| [k, k + CRIT].into_iter().filter(|i| f.contains(i))).collect();
                self.seen.insert(k);
                if mark.is_some() || made || had.is_empty() {
                    self.now.insert(self.level(k, mark));
                    // どこから来たかわからない値は、大事かもしれない
                    if mark.is_none() && !made && self.raised.contains(&k) {
                        self.now.insert(k + CRIT);
                    }
                } else {
                    self.now.extend(had);
                }
            }
        }
        self.raised.extend(self.now.iter().filter(|i| is_crit(**i)).map(|i| kind(*i)));
        mark.or_else(|| made.then(|| is_crit(self.level(many[0], None))))
    }
    pub fn holds_error(&self, t: &Ty) -> bool {
        match self.unref(t) {
            Ty::Adt(i, _) => self.ts.adts[i].is_error,
            Ty::Union(v) => v.iter().all(|t| self.holds_error(t)),
            _ => false,
        }
    }
    /// 受けてよいものと、名前を書いていない大事なものに分ける。大事なものは、受けないで残す。2つ目は、その error の値の番号
    pub fn part(&mut self, pend: Vec<Pending>, named: &BTreeSet<usize>) -> (Vec<Pending>, Vec<usize>) {
        let hot: BTreeSet<usize> = pend.iter().flat_map(|p| self.inf.resolve(&p.2)).filter(|i| is_crit(*i) && !named.contains(&kind(*i))).map(kind).collect();
        if hot.is_empty() {
            return (pend, vec![]);
        }
        let mut out = vec![];
        for (at, name, s, of) in pend {
            let (x, y): (BTreeSet<usize>, BTreeSet<usize>) = self.inf.resolve(&s).into_iter().partition(|i| hot.contains(&kind(*i)));
            if !x.is_empty() {
                self.pending.push((at, name.clone(), x, of));
            }
            if !y.is_empty() {
                out.push((at, name, y, of));
            }
        }
        (out, hot.iter().map(|i| self.ts.adts[*i].con).collect())
    }
    /// 全部を受ける `else { .. }` の対象。大事なものが残れば、間違い
    pub fn catch_all(&mut self, e: &Expr) -> Res<R> {
        let (r, pend) = self.catching(e)?;
        let mark = self.pending.len();
        self.part(pend, &BTreeSet::new());
        self.settle(mark)?;
        Ok(r)
    }
    /// 腕に名前を書いてあるエラー。親の名前は、親も大事なときだけ数える。`result` なら、`Err(..)` の中を見る
    fn named_arms(&mut self, arms: &[Arm], result: bool) -> Res<BTreeSet<usize>> {
        let mut out = BTreeSet::new();
        for p in arms.iter().filter_map(|a| a.pat.as_ref()) {
            match &p.k {
                P::Con(None, n, PArgs::Tup(v)) if result && n == "Err" && v.len() == 1 => out.extend(self.named_exact(&v[0])?),
                _ if !result => out.extend(self.named_exact(p)?),
                _ => {}
            }
        }
        Ok(out)
    }
    fn named_exact(&mut self, p: &Pat) -> Res<BTreeSet<usize>> {
        let mut out = BTreeSet::new();
        match &p.k {
            P::Or(v) => {
                for p in v {
                    out.extend(self.named_exact(p)?);
                }
            }
            P::Ty(t, _) => {
                let t = self.ty(t)?;
                let v = if let Ty::Union(v) = &t { v.to_vec() } else { vec![t] };
                out.extend(v.iter().filter_map(|t| if let Ty::Adt(i, _) = t { Some(*i) } else { None }));
            }
            P::Con(Some(n), ..) | P::Con(None, n, _) => {
                if let Some(Named::Adt(i)) = self.ts.names.get(n) {
                    out.insert(*i);
                }
            }
            _ => {}
        }
        // 親も大事なら、その名前を書いた人は、大事だとわかっている
        for i in out.clone() {
            if is_crit(self.level(i, None)) {
                self.kinds_of(i, &mut out);
            }
        }
        Ok(out)
    }
    /// 一度も起きないエラーを書いた `@file critical(..)` など
    pub fn useless_marks(&self) -> Vec<(Span, &'static str)> {
        let hit = |i: usize| {
            let mut kinds = BTreeSet::new();
            self.kinds_of(i, &mut kinds);
            !kinds.is_disjoint(&self.seen)
        };
        let marks = self.marks.iter().filter(|m| !hit(m.0)).map(|m| (m.1, "このエラーは一度も起きない"));
        marks.chain(self.hooks.iter().filter(|h| !h.1.0).map(|h| (*h.0, h.1.1))).collect()
    }
    /// 今わかっているエラーだけを見ると間違いだが、読み直すと変わるかもしれないもの
    pub fn later(&mut self, r: Res<()>) -> Res<()> {
        if let Err(e) = r {
            self.late.push(e);
        }
        Ok(())
    }
    /// 起きるエラー `all` に合うことがある腕だけを残す。全部残るなら `None`
    fn alive(&mut self, arms: &[Arm], all: &BTreeSet<usize>) -> Res<Option<Vec<Arm>>> {
        let all = self.every(all);
        let mut out = vec![];
        for a in arms {
            // `Err(..)` なら、その中を見る
            let p = a.pat.as_ref().map(|p| match &p.k {
                P::Con(None, n, PArgs::Tup(v)) if n == "Err" && v.len() == 1 => (true, &v[0]),
                P::Con(None, n, _) if n == "Ok" => (false, p),
                _ => (true, p),
            });
            let hit = match p {
                Some((true, p)) => self.named_errors(p)?.is_none_or(|k| !k.is_disjoint(&all)),
                _ => true,
            };
            if hit {
                out.push(a.clone());
            } else if !all.is_empty() {
                let s = p.unwrap().1.span;
                self.later(err(s, format!("ここで起きるエラー ({}) は、この腕に合いません", self.names(&all))))?;
            }
        }
        Ok((out.len() < arms.len()).then_some(out))
    }
    /// パターンに書いたエラーの種類。どれにも合うなら `None`
    fn named_errors(&mut self, p: &Pat) -> Res<Option<BTreeSet<usize>>> {
        let i = match &p.k {
            P::Or(v) => {
                let mut all = BTreeSet::new();
                for p in v {
                    let Some(k) = self.named_errors(p)? else { return Ok(None) };
                    all.extend(k);
                }
                return Ok(Some(all));
            }
            P::Ty(t, _) => match self.ty(t)? {
                Ty::Adt(i, _) => i,
                _ => return Ok(None),
            },
            P::Con(Some(n), ..) | P::Con(None, n, _) => match self.ts.names.get(n) {
                Some(Named::Adt(i)) => *i,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let mut out = BTreeSet::from([i]);
        self.kinds_of(i, &mut out);
        Ok(Some(out))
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
        (e, Errs { cases, ty, any: false, hook: false })
    }
    /// `a else match { .. }` と `a else |e| { .. }`。受けきれなかった種類は、外側が受ける
    pub fn else_match(&mut self, a: &Expr, arms: &[Arm], span: Span, want: Option<&Ty>) -> Res<R> {
        let (r, pend) = self.catching(a)?;
        let (h, t) = match want {
            Some(w) => (self.coerce(r, w, a.span)?, w.clone()),
            None => self.value(r, a.span)?,
        };
        let named = self.named_arms(arms, false)?;
        let (pend, hot) = self.part(pend, &named);
        let from: BTreeSet<usize> = pend.iter().flat_map(|p| self.inf.resolve(&p.2)).collect();
        let all: BTreeSet<usize> = from.iter().map(|i| kind(*i)).collect();
        if all.is_empty() {
            if !hot.is_empty() {
                return Ok(val(h, t));
            }
            self.later(err_help(a.span, "失敗することが無いので、エラーは受けられません", "Option や添字の失敗を受けるなら、|e| や match を付けずに else { .. } と書きます"))?;
            return Ok(val(h, t));
        }
        let kept = self.alive(arms, &all)?;
        let arms = kept.as_deref().unwrap_or(arms);
        let (e, mut errs) = self.errs(&all, span);
        errs.any = arms.first().is_some_and(|a| a.pat.as_ref().is_none_or(|p| matches!(p.k, P::Bind(..) | P::Wild)));
        let before = self.uninit.clone();
        let mut ends = vec![before.clone()];
        self.soft = Some(Rc::new(from));
        let (rows, _) = self.rows(arms, &e, Via::Own, &mut Some(t.clone()), &mut ends, None)?;
        self.merge_all(ends, before);
        let pats: Vec<&Pat> = arms.iter().filter(|a| a.guard.is_none()).filter_map(|a| a.pat.as_ref()).collect();
        // どのエラーかわからないものは、全部を受ける腕だけが受けきれる
        let whole = arms.iter().any(|a| a.guard.is_none() && a.pat.as_ref().is_none_or(|p| matches!(p.k, P::Bind(..) | P::Wild)));
        let n = self.ts.adts.len();
        let done = |s: &mut Self, i: usize| whole || i < n && s.missing(&Ty::Adt(i, Rc::default()), &pats).is_none();
        let rest: BTreeSet<usize> = all.iter().copied().filter(|i| !done(self, *i)).collect();
        for (at, name, s, of) in pend {
            let s: BTreeSet<usize> = self.inf.resolve(&s).into_iter().filter(|i| rest.contains(&kind(*i))).collect();
            if !s.is_empty() {
                self.pending.push((at, name, s, of));
            }
        }
        Ok(val(cool(H::Sift(b(warm(h, &hot)), rows, errs, span), &hot), t))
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
                self.seen.insert(INPUT);
                let (h, all) = self.hooked(h, BTreeSet::from([self.level(INPUT, None)]), span.to(*s))?;
                self.now.extend(all);
                Ok((H::Pass(b(h), span.to(*s)), unit()))
            }
            OnFail::Bind(p, body) => {
                self.raise(BTreeSet::from([INPUT]), "read", span);
                let (pend, mark) = (self.pending.pop().into_iter().collect(), self.pending.len());
                let named = self.named_exact(p)?;
                self.part(pend, &named);
                self.settle(mark)?;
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
