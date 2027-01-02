//! エラー。`fail` と `?` を読んで、関数がどのエラーで失敗するかを集める。
//!
//! 呼び出しを読むと、そのエラーは `pending` に入る。受けるのは次のどれかで、誰も受けなければ間違い。
//! - `f()?`: 今の関数のエラーに足す
//! - `f() else { .. }` と `f() match { Ok(..) => .., Err(..) => .. }`: 中で起きたものを全部受ける

use super::*;
use crate::parse::parse;

/// 関数の番号ごとの、エラーの型の番号
pub type Fails = Vec<BTreeSet<usize>>;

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
                (self.direct, self.catch, self.outer, self.trying) = (false, None, 0, 0);
                (self.can_return, self.closed, self.ts.depth) = (true, false, 0);
                self.pending.clear();
                self.loops.clear();
                self.caps.clear();
                self.ins.later.clear();
                self.ins.needs.clear();
                None
            }
        }
    }
    /// エラーで抜けてよい関数か
    fn may_throw(&self, id: usize) -> Res<()> {
        // 呼ぶ側からは、どの実装が動くかわからないもの
        let sel = self.ts.adts.iter().flat_map(|a| &a.vt).find(|v| *v.1 == id).map(|v| *v.0);
        let bound = |s| self.ts.traits.iter().any(|t| t.methods.iter().any(|m| m.1 == s)) || self.ts.adts.iter().filter_map(|a| a.vt.get(&s)).any(|f| *f != id);
        if sel.is_some_and(bound) {
            let d = &self.ts.fns[id].decl;
            return err_help(d.span, format!("{} は trait か親に合わせた関数なので、まだ失敗できません ({})", d.name, self.names(&self.now)), "中で else { .. } を使って受けます");
        }
        Ok(())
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
    /// この関数のエラー。まだ読んでいなければ、空と答えておく
    pub fn fails_of(&mut self, id: usize) -> BTreeSet<usize> {
        self.asked.insert(id);
        self.fails.get(id).cloned().unwrap_or_default()
    }
    pub fn may_fail(&mut self, id: usize, span: Span) {
        let s = self.fails_of(id);
        if !s.is_empty() {
            self.pending.push((span, self.ts.fns[id].decl.name.clone(), s));
        }
    }
    fn names(&self, s: &BTreeSet<usize>) -> String {
        s.iter().map(|i| self.ts.adts[*i].name.trim().to_string()).collect::<Vec<_>>().join(" | ")
    }
    /// `mark` より後に出たエラーを、`else` に渡す。無ければ間違い
    pub fn settle(&mut self, mark: usize) -> Res<()> {
        for (span, name, s) in self.pending.drain(mark..).collect::<Vec<_>>() {
            match &mut self.catch {
                Some(c) => c.extend(s),
                None => return err_help(span, format!("{name} は失敗するかもしれません ({})", self.names(&s)), "呼び出し元へ伝えるなら ? を付け、ここで受けるなら else { .. } を書きます"),
            }
        }
        Ok(())
    }
    /// 中で起きたエラーを全部集めながら読む。
    pub fn catching(&mut self, e: &Expr) -> Res<(R, BTreeSet<usize>)> {
        let old = self.catch.replace(BTreeSet::new());
        let r = self.expr(e, None);
        let s = std::mem::replace(&mut self.catch, old).unwrap_or_default();
        Ok((r?, s))
    }
    /// 関数を抜ける書き方を、ここで使えるか
    pub fn leaves(&self, span: Span, what: &str) -> Res<()> {
        if self.can_return && !self.closed { Ok(()) } else { err_help(span, format!("ここでは {what} を使えません"), "|x| .. の中と、定数や既定値の中では、まだ使えません。for で書くか、else で受けます") }
    }
    /// `a?`
    pub fn try_(&mut self, a: &Expr, span: Span) -> Res<R> {
        let (mark, at) = (self.pending.len(), Span { lo: span.hi - 1, hi: span.hi });
        self.direct = true;
        let r = self.expr(a, None)?;
        self.direct = false;
        let all: BTreeSet<usize> = self.pending.drain(mark..).flat_map(|p| p.2).collect();
        let (h, t) = self.value(r, a.span)?;
        if !all.is_empty() {
            self.leaves(span, "?")?;
            self.tries.push((at, true));
            self.now.extend(all);
            return Ok(val(H::Pass(b(h)), t));
        }
        if let Ty::Opt(x) = self.inf.get(&t) {
            if !self.can_return {
                self.leaves(span, "?")?;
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
        Ok(self.caught(h, t, all, s.span))
    }
    /// `h` の結果か、`all` のどれかのエラーかを、`Result` の値にする。
    fn caught(&mut self, h: H, t: Ty, all: BTreeSet<usize>, span: Span) -> R {
        let mut ms: Vec<(String, usize)> = all.into_iter().map(|i| (self.ts.adts[i].name.clone(), i)).collect();
        ms.sort();
        let adt = |i: usize| Ty::Adt(i, Rc::default());
        let (e, cases) = match &ms[..] {
            [(_, i)] => (adt(*i), vec![]),
            _ => {
                let cases = ms.iter().map(|(_, i)| (self.ts.adts[*i].con, self.case_con(&adt(*i)))).collect();
                (Ty::Union(Rc::new(ms.iter().map(|m| adt(m.1)).collect())), cases)
            }
        };
        let args = vec![t, e.clone()];
        let mut con = |k| {
            let H::Obj(k, _) = self.obj_h(RESULT, Some(k), args.clone(), vec![], span) else { unreachable!() };
            k
        };
        let (ok, err) = (con(0), con(1));
        let ty = self.id(&e, span);
        val(H::Catch(b(h), Catch { ok, err, cases, ty }), Ty::Adt(RESULT, Rc::new(args)))
    }
    /// `read { .. }?` と `read { .. } else |e| { .. }`
    pub fn read_or(&mut self, h: H, on: &OnFail, span: Span) -> Res<(H, Ty)> {
        match on {
            OnFail::Pass(s) => {
                self.leaves(*s, "?")?;
                self.now.insert(INPUT);
                Ok((H::Pass(b(h)), unit()))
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
