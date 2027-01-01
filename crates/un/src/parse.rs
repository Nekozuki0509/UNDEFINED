//! 構文解析。字句の並びから構文木を作る。
//!
//! 式は優先順位の低いものから順に、関数1つずつで読む:
//! `expr` (match / else) → `range` → `or` → `and` → `cmp` → `bitor` → … → `unary` → `postfix` → `atom`

use crate::ast::*;
use crate::diag::{Res, Span, err, err_help};
use crate::lex::{Piece, T, Tok, lex, lex_range};

pub fn parse(src: &str) -> Res<File> {
    Parser { src, t: lex(src)?, i: 0, no_pipe: false }.file()
}

struct Parser<'a> {
    src: &'a str,
    t: Vec<Tok>,
    i: usize,
    /// `if c |x|` の `c` を読んでいる間は true。`|` をビット演算として読まない
    no_pipe: bool,
}

const KEYWORDS: &[&str] = &[
    "fn", "let", "mut", "if", "else", "match", "while", "for", "loop", "break", "continue", "return", "read", "assert", "true", "false",
    "as", "is", "const", "static", "struct", "enum", "trait", "use", "pub",
];

impl Parser<'_> {
    // ---- 字句を扱う道具 ----
    fn peek(&self) -> &T {
        &self.t[self.i].t
    }
    fn peek2(&self) -> &T {
        &self.t[(self.i + 1).min(self.t.len() - 1)].t
    }
    fn span(&self) -> Span {
        self.t[self.i].span
    }
    fn prev(&self) -> Span {
        self.t[self.i.saturating_sub(1)].span
    }
    fn bump(&mut self) -> T {
        let t = self.t[self.i].t.clone();
        self.i = (self.i + 1).min(self.t.len() - 1);
        t
    }
    fn is(&self, s: &str) -> bool {
        match self.peek() {
            T::P(p) => *p == s,
            T::Id(x) => x == s,
            _ => false,
        }
    }
    fn eat(&mut self, s: &str) -> bool {
        let r = self.is(s);
        if r {
            self.bump();
        }
        r
    }
    fn want(&mut self, s: &str) -> Res<()> {
        if self.eat(s) {
            return Ok(());
        }
        if s == ";" {
            // 忘れた `;` は、次の行ではなく、その文の終わりを指す
            let p = self.prev();
            return err(Span { lo: p.hi.saturating_sub(1), hi: p.hi }, "この後に ; が要ります");
        }
        err(self.span(), format!("{s} が来るはずですが、{} があります", self.show()))
    }
    /// `>>` を `>` 2つとして扱う。`Vec<Vec<T>>` の終わり用
    fn want_gt(&mut self) -> Res<()> {
        if let T::P(">>") = self.peek() {
            let s = self.span();
            self.t[self.i] = Tok { t: T::P(">"), span: Span { lo: s.lo + 1, hi: s.hi } };
            return Ok(());
        }
        self.want(">")
    }
    fn show(&self) -> String {
        match self.peek() {
            T::Eof => "ファイルの終わり".into(),
            _ => {
                let s = self.span();
                self.src[s.lo as usize..s.hi as usize].into()
            }
        }
    }
    fn name(&mut self) -> Res<String> {
        match self.peek() {
            T::Id(x) if !KEYWORDS.contains(&x.as_str()) => {
                let x = x.clone();
                self.bump();
                Ok(x)
            }
            T::Id(x) => {
                let m = format!("{x} は言語の語なので、名前には使えません");
                err(self.span(), m)
            }
            _ => err(self.span(), format!("名前が来るはずですが、{} があります", self.show())),
        }
    }
    /// `(a, b, c)` のような並び。最後の `,` は有っても無くてもよい
    fn list<X>(&mut self, close: &str, mut f: impl FnMut(&mut Self) -> Res<X>) -> Res<Vec<X>> {
        let np = std::mem::replace(&mut self.no_pipe, false);
        let mut v = vec![];
        while !self.eat(close) {
            v.push(f(self)?);
            if !self.is(close) {
                self.want(",")?;
            }
        }
        self.no_pipe = np;
        Ok(v)
    }

    // ---- ファイルと関数 ----
    fn file(&mut self) -> Res<File> {
        let mut f = File::default();
        while *self.peek() != T::Eof {
            if self.eat("@") {
                let s = self.span();
                if self.name()? != "file" {
                    return err(s, "段階1で使える印は @file だけです");
                }
                if self.name()? != "allow" {
                    return err(self.prev(), "@file の後は allow(..) です");
                }
                self.want("(")?;
                f.allow.extend(self.list(")", |p| Ok((p.name()?, p.prev())))?);
                self.want(";")?;
            } else if self.is("fn") {
                f.funcs.push(self.func()?);
            } else {
                return err(self.span(), format!("fn が来るはずですが、{} があります", self.show()));
            }
        }
        Ok(f)
    }

    fn func(&mut self) -> Res<Func> {
        self.want("fn")?;
        let name = self.name()?;
        let span = self.prev();
        self.want("(")?;
        let params = self.list(")", |p| {
            let m = p.eat("mut");
            let n = p.name()?;
            p.want(":")?;
            Ok((n, m, p.ty()?))
        })?;
        let ret = if self.eat("->") { Some(self.ty()?) } else { None };
        // `fn f(n: u64) -> u64 match { .. }` は、引数で分岐する本体
        let body = if self.is("match") {
            let lo = self.span();
            let mut vars: Vec<Expr> = params.iter().map(|p| Expr { k: E::Var(p.0.clone()), span }).collect();
            if vars.is_empty() {
                return err(lo, "引数が無いので、match で分ける対象がありません");
            }
            let subj = if vars.len() == 1 { vars.pop().unwrap() } else { Expr { k: E::Tup(vars), span } };
            let e = self.match_(subj)?;
            let span = e.span;
            Block { stmts: vec![], last: Some(Box::new(e)), span }
        } else {
            self.block()?
        };
        Ok(Func { name, span, params, ret, body })
    }

    // ---- 型 ----
    fn ty(&mut self) -> Res<TyExpr> {
        let lo = self.span();
        let k = if self.eat("&") {
            let m = self.eat("mut");
            TyK::Ref(Box::new(self.ty()?), m)
        } else if self.eat("(") {
            TyK::Tup(self.list(")", Self::ty)?)
        } else if self.eat("[") {
            let t = self.ty()?;
            let n = if self.eat(";") { Some(Box::new(self.expr()?)) } else { None };
            self.want("]")?;
            TyK::Arr(Box::new(t), n)
        } else {
            let n = self.name()?;
            if !self.eat("<") {
                TyK::Name(n, vec![])
            } else if is_int_name(&n) {
                let a = self.add()?;
                let incl = self.eat("..=");
                if !incl {
                    self.want("..")?;
                }
                let b = self.add()?;
                self.want_gt()?;
                TyK::Ranged(n, Box::new(a), Box::new(b), incl)
            } else {
                let mut v = vec![self.ty()?];
                while self.eat(",") {
                    v.push(self.ty()?);
                }
                self.want_gt()?;
                TyK::Name(n, v)
            }
        };
        Ok(TyExpr { k, span: lo.to(self.prev()) })
    }

    // ---- 文 ----
    fn block(&mut self) -> Res<Block> {
        let np = std::mem::replace(&mut self.no_pipe, false);
        let lo = self.span();
        self.want("{")?;
        let (mut stmts, mut last) = (vec![], None);
        while !self.eat("}") {
            if *self.peek() == T::Eof {
                return err(lo, "{ が閉じていません");
            }
            let s = self.span();
            let k = self.stmt()?;
            let span = s.to(self.prev());
            match k {
                S::Expr(e) => {
                    if self.eat(";") {
                        stmts.push(Stmt { k: S::Expr(e), span });
                    } else if self.is("}") {
                        last = Some(Box::new(e));
                    } else if ends_with_block(&e) {
                        stmts.push(Stmt { k: S::Expr(e), span });
                    } else {
                        self.want(";")?;
                    }
                }
                k => stmts.push(Stmt { k, span }),
            }
        }
        self.no_pipe = np;
        Ok(Block { stmts, last, span: lo.to(self.prev()) })
    }

    fn stmt(&mut self) -> Res<S> {
        if self.eat("let") {
            let p = self.pat()?;
            let t = if self.eat(":") { Some(self.ty()?) } else { None };
            let e = if self.eat("=") { Some(self.expr()?) } else { None };
            self.want(";")?;
            return Ok(S::Let(p, t, e));
        }
        if self.is("read") && *self.peek2() == T::P("{") {
            self.bump();
            self.bump();
            let v = self.list("}", |p| {
                let m = p.eat("mut");
                let n = p.name()?;
                let s = p.prev();
                p.want(":")?;
                Ok((n, m, s, p.read_ty()?))
            })?;
            let b = if self.eat("else") { Some(self.block()?) } else { None };
            self.want(";")?;
            return Ok(S::Read(v, b));
        }
        if self.eat("assert") {
            let e = self.expr()?;
            self.want(";")?;
            return Ok(S::Assert(e));
        }
        let e = self.expr()?;
        let Some(op) = self.assign_op() else { return Ok(S::Expr(e)) };
        let r = self.expr()?;
        self.want(";")?;
        Ok(S::Assign(e, op, r))
    }
    /// `=` なら `Some(None)`、`+=` なら `Some(Some(Add))`
    fn assign_op(&mut self) -> Option<Option<Op>> {
        let op = match self.peek() {
            T::P("=") => None,
            T::P(p) if !["==", "!=", "<=", ">="].contains(p) => Some(p.strip_suffix('=').and_then(op_of)?),
            _ => return None,
        };
        self.bump();
        Some(op)
    }

    /// `read` の中の型。`usize - 1` と、その入れ子を許す。
    fn read_ty(&mut self) -> Res<TyExpr> {
        let lo = self.span();
        let t = if self.eat("(") {
            TyExpr { k: TyK::Tup(self.list(")", Self::read_ty)?), span: lo.to(self.prev()) }
        } else if self.eat("[") {
            let t = self.read_ty()?;
            let n = if self.eat(";") { Some(Box::new(self.expr()?)) } else { None };
            self.want("]")?;
            TyExpr { k: TyK::Arr(Box::new(t), n), span: lo.to(self.prev()) }
        } else {
            self.ty()?
        };
        if self.eat("-") {
            let n = self.mul()?;
            let span = lo.to(n.span);
            return Ok(TyExpr { k: TyK::Minus(Box::new(t), Box::new(n)), span });
        }
        Ok(t)
    }

    // ---- パターン ----
    fn pat(&mut self) -> Res<Pat> {
        let lo = self.span();
        let k = match self.peek().clone() {
            T::P("(") => {
                self.bump();
                P::Tup(self.list(")", Self::pat)?)
            }
            T::Id(x) if x == "_" => {
                self.bump();
                P::Wild
            }
            T::Id(x) if x == "None" => {
                self.bump();
                P::None
            }
            T::Id(x) if x == "Some" => {
                self.bump();
                self.want("(")?;
                let p = self.pat()?;
                self.want(")")?;
                P::Some(Box::new(p))
            }
            T::Id(x) if x == "mut" => {
                self.bump();
                P::Bind(self.name()?, true)
            }
            T::Id(x) if x != "true" && x != "false" => P::Bind(self.name()?, false),
            _ => {
                let a = self.unary()?;
                let incl = self.is("..=");
                if incl || self.is("..") {
                    self.bump();
                    P::Range(Box::new(a), Box::new(self.unary()?), incl)
                } else {
                    P::Lit(Box::new(a))
                }
            }
        };
        Ok(Pat { k, span: lo.to(self.prev()) })
    }
    fn or_pat(&mut self) -> Res<Pat> {
        let p = self.pat()?;
        if !self.is("|") {
            return Ok(p);
        }
        let mut v = vec![p];
        while self.eat("|") {
            v.push(self.pat()?);
        }
        let span = v[0].span.to(self.prev());
        Ok(Pat { k: P::Or(v), span })
    }
    /// `|x|`、`|a, b|`
    fn capture(&mut self) -> Res<Pat> {
        let lo = self.span();
        self.want("|")?;
        let mut v = vec![self.pat()?];
        while self.eat(",") {
            v.push(self.pat()?);
        }
        self.want("|")?;
        Ok(if v.len() == 1 { v.pop().unwrap() } else { Pat { k: P::Tup(v), span: lo.to(self.prev()) } })
    }
    /// 条件と、付いていれば `|x|`
    fn cond(&mut self) -> Res<(Expr, Option<Pat>)> {
        let np = std::mem::replace(&mut self.no_pipe, true);
        let c = self.range()?;
        self.no_pipe = np;
        let p = if self.is("|") { Some(self.capture()?) } else { None };
        Ok((c, p))
    }

    // ---- 式 ----
    fn expr(&mut self) -> Res<Expr> {
        let mut e = self.range()?;
        loop {
            if self.is("match") {
                e = self.match_(e)?;
            } else if self.is("else") && !matches!(e.k, E::If(..) | E::Cond(..)) {
                self.bump();
                let b = self.block()?;
                let span = e.span.to(b.span);
                e = Expr { k: E::Else(Box::new(e), b), span };
            } else {
                return Ok(e);
            }
        }
    }

    fn match_(&mut self, subj: Expr) -> Res<Expr> {
        self.want("match")?;
        self.want("{")?;
        let arms = self.arms(|p| {
            let lo = p.span();
            if p.eat("else") {
                let bind = if p.is("|") { Some(p.capture()?) } else { None };
                return Ok((None, None, bind, lo));
            }
            let pat = if p.is("if") { Pat { k: P::Wild, span: lo } } else { p.or_pat()? };
            if let P::Bind(x, _) = &pat.k {
                return err_help(pat.span, format!("{x} は何にでも当てはまります"), "全部を受ける腕は else |x| => と書きます");
            }
            let guard = if p.eat("if") { Some(p.expr()?) } else { None };
            Ok((Some(pat), guard, None, lo))
        })?;
        let arms = arms.into_iter().map(|((pat, guard, bind, lo), body)| Arm { pat, guard, bind, span: lo.to(body.span), body }).collect();
        let span = subj.span.to(self.prev());
        Ok(Expr { k: E::Match(Box::new(subj), arms), span })
    }
    /// `頭 => 式,` の並び。`{ .. }` で終わる腕は `,` を省ける
    fn arms<H>(&mut self, mut head: impl FnMut(&mut Self) -> Res<H>) -> Res<Vec<(H, Expr)>> {
        let np = std::mem::replace(&mut self.no_pipe, false);
        let mut v = vec![];
        while !self.eat("}") {
            let h = head(self)?;
            self.want("=>")?;
            let mut e = self.expr()?;
            // 腕には `login = true` のような代入も書ける。値は `()`
            if let Some(op) = self.assign_op() {
                let r = self.expr()?;
                let span = e.span.to(r.span);
                let s = Stmt { k: S::Assign(e, op, r), span };
                e = Expr { k: E::Block(Block { stmts: vec![s], last: None, span }), span };
                v.push((h, e));
                if !self.is("}") {
                    self.want(",")?;
                }
                continue;
            }
            let block = ends_with_block(&e);
            v.push((h, e));
            if !self.is("}") && !self.eat(",") && !block {
                self.want(",")?;
            }
        }
        self.no_pipe = np;
        Ok(v)
    }

    fn range(&mut self) -> Res<Expr> {
        let a = self.or()?;
        let incl = self.is("..=");
        if !incl && !self.is("..") {
            return Ok(a);
        }
        self.bump();
        let open = !incl && [")", "|", ",", "]", "{"].iter().any(|p| self.is(p));
        let b = if open { None } else { Some(Box::new(self.or()?)) };
        let span = a.span.to(self.prev());
        Ok(Expr { k: E::Range(Box::new(a), b, incl), span })
    }

    fn bin(&mut self, ops: &[&str], sub: fn(&mut Self) -> Res<Expr>) -> Res<Expr> {
        let mut a = sub(self)?;
        while let T::P(p) = *self.peek() {
            if !ops.contains(&p) || (p == "|" && self.no_pipe) {
                break;
            }
            self.bump();
            let b = sub(self)?;
            let span = a.span.to(b.span);
            a = Expr { k: E::Bin(op_of(p).unwrap(), Box::new(a), Box::new(b)), span };
        }
        Ok(a)
    }
    fn or(&mut self) -> Res<Expr> {
        self.bin(&["||"], Self::and)
    }
    fn and(&mut self) -> Res<Expr> {
        self.bin(&["&&"], Self::cmp)
    }
    fn cmp(&mut self) -> Res<Expr> {
        let a = self.bitor()?;
        if self.eat("is") {
            // `if x is 1 |y| ..` と紛れるので、`|` で並べるのは括弧の中だけ
            let p = if self.no_pipe { self.pat()? } else { self.or_pat()? };
            let span = a.span.to(p.span);
            return Ok(Expr { k: E::Is(Box::new(a), p), span });
        }
        let ops = ["==", "!=", "<=", ">=", "<", ">"];
        let T::P(p) = *self.peek() else { return Ok(a) };
        if !ops.contains(&p) {
            return Ok(a);
        }
        self.bump();
        let b = self.bitor()?;
        if matches!(self.peek(), T::P(q) if ops.contains(q)) {
            return err_help(self.span(), "比較は続けて書けません", "a < b && b < c のように分けます");
        }
        let span = a.span.to(b.span);
        Ok(Expr { k: E::Bin(op_of(p).unwrap(), Box::new(a), Box::new(b)), span })
    }
    fn bitor(&mut self) -> Res<Expr> {
        self.bin(&["|"], Self::bitxor)
    }
    fn bitxor(&mut self) -> Res<Expr> {
        self.bin(&["^"], Self::bitand)
    }
    fn bitand(&mut self) -> Res<Expr> {
        self.bin(&["&"], Self::shift)
    }
    fn shift(&mut self) -> Res<Expr> {
        self.bin(&["<<", ">>"], Self::add)
    }
    fn add(&mut self) -> Res<Expr> {
        self.bin(&["+", "-", "+%", "-%", "+|", "++"], Self::mul)
    }
    fn mul(&mut self) -> Res<Expr> {
        self.bin(&["*", "/", "%", "*%"], Self::cast)
    }
    fn cast(&mut self) -> Res<Expr> {
        let mut e = self.unary()?;
        while self.eat("as") {
            let wrap = self.eat("%");
            let t = self.ty()?;
            let span = e.span.to(t.span);
            e = Expr { k: E::As(Box::new(e), t, wrap), span };
        }
        Ok(e)
    }
    fn unary(&mut self) -> Res<Expr> {
        let lo = self.span();
        let k = if self.eat("-") {
            E::Neg(Box::new(self.unary()?))
        } else if self.eat("!") {
            E::Not(Box::new(self.unary()?))
        } else if self.eat("&") {
            let m = self.eat("mut");
            E::Ref(Box::new(self.unary()?), m)
        } else {
            return self.postfix();
        };
        Ok(Expr { k, span: lo.to(self.prev()) })
    }

    fn postfix(&mut self) -> Res<Expr> {
        let mut e = self.atom()?;
        loop {
            let lo = e.span;
            let k = if self.eat("[") {
                let np = std::mem::replace(&mut self.no_pipe, false);
                let i = self.expr()?;
                self.no_pipe = np;
                self.want("]")?;
                E::Index(Box::new(e), Box::new(i))
            } else if self.eat(".") {
                if let T::Int(n, None) = *self.peek() {
                    self.bump();
                    E::Field(Box::new(e), n as usize)
                } else {
                    let m = self.name()?;
                    let ts = self.ty_args();
                    if self.eat("(") {
                        E::Method(Box::new(e), m, ts, self.list(")", Self::expr)?)
                    } else {
                        E::Member(Box::new(e), m)
                    }
                }
            } else {
                return Ok(e);
            };
            e = Expr { k, span: lo.to(self.prev()) };
        }
    }
    /// 呼び出しの型引数 `<T>(`。比較の `<` かもしれないので、`>(` まで読めたときだけ採用する
    fn ty_args(&mut self) -> Vec<TyExpr> {
        if !self.is("<") {
            return vec![];
        }
        let save = (self.i, self.t.clone());
        self.bump();
        let mut v = vec![];
        loop {
            match self.ty() {
                Ok(t) => v.push(t),
                Err(_) => break,
            }
            if self.eat(",") {
                continue;
            }
            if self.want_gt().is_ok() && self.is("(") {
                return v;
            }
            break;
        }
        (self.i, self.t) = save;
        vec![]
    }

    fn label(&mut self) -> Option<String> {
        match (self.peek().clone(), self.peek2()) {
            (T::Id(x), T::P(":")) if !KEYWORDS.contains(&x.as_str()) => {
                self.bump();
                self.bump();
                Some(x)
            }
            _ => None,
        }
    }

    fn atom(&mut self) -> Res<Expr> {
        let lo = self.span();
        let label = self.label();
        if label.is_some() && !["for", "while", "loop"].iter().any(|k| self.is(k)) {
            return err(self.span(), "名前: の後は for、while、loop です");
        }
        let k = match self.bump() {
            T::Int(n, s) => {
                if let Some(s) = &s
                    && !is_int_name(s) {
                        return err(lo, format!("{s} という整数の型はありません"));
                    }
                E::Int(n, s)
            }
            T::Float(x) => E::Float(x),
            T::Char(c) => E::Char(c),
            T::Str(ps) => {
                let mut v = vec![];
                for p in ps {
                    v.push(match p {
                        Piece::Lit(s) => StrPart::Lit(s),
                        Piece::Code(r) => {
                            let mut p = Parser { src: self.src, t: lex_range(self.src, r)?, i: 0, no_pipe: false };
                            let e = p.expr()?;
                            if *p.peek() != T::Eof {
                                return err(p.span(), "{ } の中に書けるのは、式1つだけです");
                            }
                            StrPart::Expr(e)
                        }
                    });
                }
                E::Str(v)
            }
            T::P("(") => {
                let np = std::mem::replace(&mut self.no_pipe, false);
                if self.eat(")") {
                    self.no_pipe = np;
                    return Ok(Expr { k: E::Tup(vec![]), span: lo.to(self.prev()) });
                }
                let e = self.expr()?;
                let k = if self.eat(")") {
                    self.no_pipe = np;
                    return Ok(Expr { span: lo.to(self.prev()), ..e });
                } else {
                    self.want(",")?;
                    let mut v = vec![e];
                    v.extend(self.list(")", Self::expr)?);
                    E::Tup(v)
                };
                self.no_pipe = np;
                k
            }
            T::P("[") => self.array(String::new())?,
            T::P("{") => {
                self.i -= 1;
                E::Block(self.block()?)
            }
            T::Id(x) => match x.as_str() {
                "true" => E::Bool(true),
                "false" => E::Bool(false),
                "if" => return self.if_(lo),
                "while" => {
                    let (c, p) = self.cond()?;
                    let b = self.block()?;
                    let e = if self.eat("else") {
                        let b = self.block()?;
                        let span = b.span;
                        Some(Box::new(Expr { k: E::Block(b), span }))
                    } else {
                        None
                    };
                    E::While(Box::new(c), p, b, e, label)
                }
                "for" => {
                    let np = std::mem::replace(&mut self.no_pipe, true);
                    let c = self.range()?;
                    self.no_pipe = np;
                    let p = self.capture()?;
                    E::For(Box::new(c), p, self.block()?, label)
                }
                "loop" => E::Loop(self.block()?, label),
                "return" => E::Return(self.value()?),
                "break" => {
                    let l = match (self.peek().clone(), self.peek2()) {
                        (T::Id(x), T::P(";" | "}")) if x != "true" && x != "false" && self.src[..lo.lo as usize].contains(&format!("{x}:")) => {
                            self.bump();
                            Some(x)
                        }
                        _ => None,
                    };
                    E::Break(l, self.value()?)
                }
                "continue" => E::Continue(if self.is(";") || self.is("}") || self.is(",") { None } else { Some(self.name()?) }),
                "match" => return err_help(lo, "match の対象がありません", "対象を前に書きます: x match { .. }。条件だけなら if { 条件 => 値, .. }"),
                k if KEYWORDS.contains(&k) => return err(lo, format!("ここに {k} は書けません")),
                _ => {
                    if self.eat("::") {
                        let m = self.name()?;
                        let ts = self.ty_args();
                        if self.eat("(") { E::Call(x, m, ts, self.list(")", Self::expr)?) } else { E::Path(x, m) }
                    } else if self.is("[") && (x == "Vec" || x == "Deque") {
                        self.bump();
                        self.array(x)?
                    } else {
                        let ts = self.ty_args();
                        if self.eat("(") { E::Call(String::new(), x, ts, self.list(")", Self::expr)?) } else { E::Var(x) }
                    }
                }
            },
            _ => {
                let s = &self.src[lo.lo as usize..lo.hi as usize];
                return err(lo, format!("式が来るはずですが、{} があります", if s.is_empty() { "ファイルの終わり" } else { s }));
            }
        };
        Ok(Expr { k, span: lo.to(self.prev()) })
    }
    /// `return` と `break` の後の値
    fn value(&mut self) -> Res<Option<Box<Expr>>> {
        if self.is(";") || self.is("}") || self.is(",") { Ok(None) } else { Ok(Some(Box::new(self.expr()?))) }
    }

    fn array(&mut self, name: String) -> Res<E> {
        let np = std::mem::replace(&mut self.no_pipe, false);
        let r = if self.is("|") {
            self.bump();
            let x = self.name()?;
            self.want("|")?;
            let e = self.expr()?;
            self.want(";")?;
            let n = self.expr()?;
            self.want("]")?;
            E::FillFn(x, Box::new(e), Box::new(n))
        } else if self.eat("]") {
            E::List(name, vec![])
        } else {
            let e = self.expr()?;
            if self.eat(";") {
                let n = self.expr()?;
                self.want("]")?;
                E::Fill(Box::new(e), Box::new(n))
            } else {
                let mut v = vec![e];
                if !self.is("]") {
                    self.want(",")?;
                }
                v.extend(self.list("]", Self::expr)?);
                E::List(name, v)
            }
        };
        self.no_pipe = np;
        Ok(r)
    }

    fn if_(&mut self, lo: Span) -> Res<Expr> {
        if self.eat("{") {
            let v = self.arms(|p| if p.eat("else") { Ok(None) } else { Ok(Some(p.expr()?)) })?;
            let (mut cs, mut els) = (vec![], None);
            for (c, e) in v {
                match c {
                    _ if els.is_some() => return err(e.span, "else の後に腕は書けません"),
                    Some(c) => cs.push((c, e)),
                    None => els = Some(Box::new(e)),
                }
            }
            return Ok(Expr { k: E::Cond(cs, els), span: lo.to(self.prev()) });
        }
        let (c, p) = self.cond()?;
        let t = self.block()?;
        let e = if !self.eat("else") {
            None
        } else if self.is("|") {
            return err(self.span(), "else |e| は、エラーを扱う段階4で使えるようになります");
        } else if self.is("if") {
            let lo = self.span();
            self.bump();
            Some(Box::new(self.if_(lo)?))
        } else {
            let b = self.block()?;
            let span = b.span;
            Some(Box::new(Expr { k: E::Block(b), span }))
        };
        Ok(Expr { k: E::If(Box::new(c), p, t, e), span: lo.to(self.prev()) })
    }
}

/// `}` で終わるので、文の後の `;` を省けるもの
fn ends_with_block(e: &Expr) -> bool {
    matches!(
        e.k,
        E::If(..) | E::Cond(..) | E::Match(..) | E::While(..) | E::For(..) | E::Loop(..) | E::Block(_) | E::Else(..)
    )
}

pub fn is_int_name(s: &str) -> bool {
    if s == "usize" || s == "isize" {
        return true;
    }
    let Some(d) = s.strip_prefix(['u', 'i']) else { return false };
    !d.starts_with('0') && d.parse::<u16>().is_ok_and(|n| (1..=128).contains(&n))
}

fn op_of(p: &str) -> Option<Op> {
    Some(match p {
        "+" => Op::Add,
        "-" => Op::Sub,
        "*" => Op::Mul,
        "/" => Op::Div,
        "%" => Op::Rem,
        "+%" => Op::WAdd,
        "-%" => Op::WSub,
        "*%" => Op::WMul,
        "+|" => Op::SAdd,
        "++" => Op::Cat,
        "&" => Op::BitAnd,
        "|" => Op::BitOr,
        "^" => Op::BitXor,
        "<<" => Op::Shl,
        ">>" => Op::Shr,
        "==" => Op::Eq,
        "!=" => Op::Ne,
        "<" => Op::Lt,
        "<=" => Op::Le,
        ">" => Op::Gt,
        ">=" => Op::Ge,
        "&&" => Op::And,
        "||" => Op::Or,
        _ => return None,
    })
}
