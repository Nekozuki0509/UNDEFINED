//! 構文解析。字句の並びから構文木を作る。
//!
//! 式は優先順位の低いものから順に、関数1つずつで読む:
//! `expr` (match / else) → `range` → `or` → `and` → `cmp` → `bitor` → … → `unary` → `postfix` → `atom`

use crate::ast::*;
use std::rc::Rc;
use crate::diag::{Res, Span, err, err_help};
use crate::expand::{self, unmark};
use crate::lex::{Piece, T, Tok, lex, lex_range};

/// 字句の並びのどこまでが、式や型なのかを調べる
pub struct Fragments<'a> {
    p: Parser<'a>,
    all: Vec<Tok>,
}
impl<'a> Fragments<'a> {
    pub fn new(src: &'a str) -> Res<Fragments<'a>> {
        let all = lex(src)?;
        Ok(Fragments { p: Parser { src, t: all.clone(), i: 0, no_pipe: false, sups: vec![], any: vec![], start: u32::MAX }, all })
    }
    /// `i` から始まる部品の、次の位置。合わなければ、わかるときは理由
    pub fn end(&mut self, i: usize, k: expand::Kind) -> Result<usize, Option<String>> {
        use expand::Kind;
        let p = &mut self.p;
        p.i = i;
        p.no_pipe = false;
        if k != Kind::Mut && p.t[i].t == T::Eof {
            return Err(None);
        }
        let r = match k {
            Kind::Name => p.var_name().map(drop),
            Kind::Type => p.ty().map(drop),
            Kind::Input => p.read_ty().map(drop),
            Kind::Expr => p.expr().map(drop),
            Kind::Pat => p.pat().map(drop),
            Kind::Block => p.block().map(drop),
            Kind::Mut => {
                p.eat("mut");
                Ok(())
            }
            Kind::Token => {
                let mut d = 0;
                loop {
                    match p.bump() {
                        T::P("(" | "[" | "{") => d += 1,
                        T::P(")" | "]" | "}") => d -= 1,
                        T::Eof => return Err(None),
                        _ => {}
                    }
                    if d == 0 {
                        break Ok(());
                    }
                }
            }
        };
        let end = p.i;
        // `>>` を分けたときだけ、元に戻す
        if p.t[i..=end].iter().zip(&self.all[i..=end]).any(|(a, b)| a.span != b.span) {
            p.t.clone_from(&self.all);
        }
        r.map(|()| end).map_err(|e| Some(e.msg))
    }
}
pub fn parse(src: &str) -> Res<File> {
    Parser { src, t: lex(src)?, i: 0, no_pipe: false, sups: vec![], any: vec![], start: u32::MAX }.file()
}

struct Parser<'a> {
    src: &'a str,
    t: Vec<Tok>,
    i: usize,
    /// `if c |x|` の `c` を読んでいる間は true。`|` をビット演算として読まない
    no_pipe: bool,
    sups: Vec<Suppress>,
    /// 今いる `any => { .. }` と、その中の `match { .. }` の腕。`None` は、`match { .. }` を置けない所
    any: Vec<Option<Option<Vec<Arm>>>>,
    /// 今読んでいる文の始まり。`if c { .. } &v match { .. }` の & を、計算と読まないように
    start: u32,
}

pub const KEYWORDS: &[&str] = &[
    "fn", "let", "mut", "if", "else", "match", "while", "for", "loop", "break", "continue", "return", "assert", "unreachable", "true", "false",
    "as", "is", "const", "static", "struct", "enum", "trait", "use", "pub", "impl",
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
        self.var_name().map(|x| unmark(&x).to_string())
    }
    /// 変数の名前。展開の中の名前なら、印も残す
    fn var_name(&mut self) -> Res<String> {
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
            let (mark, lo) = (self.sups.len(), self.span());
            if self.is("@") && matches!(self.peek2(), T::Id(x) if x == "file") {
                self.bump();
                self.bump();
                match self.name()?.as_str() {
                    "allow" => {
                        self.want("(")?;
                        f.allow.extend(self.list(")", |p| Ok((p.name()?, p.prev())))?);
                    }
                    "prove_steps" => {
                        self.want("(")?;
                        let span = self.span();
                        f.steps = match self.bump() {
                            T::Int(n, None) if (1..=1_000_000_000).contains(&n) => Some(n as usize),
                            _ => return err_help(span, "prove_steps には、1 から 1000000000 までの数を書きます", "書かなければ 3000 です"),
                        };
                        self.want(")")?;
                    }
                    "try" => f.hook = Some(self.hook()?),
                    m @ ("critical" | "minor") => {
                        let crit = m == "critical";
                        self.want("(")?;
                        f.marks.extend(self.list(")", |p| Ok((crit, p.name()?, p.prev())))?);
                    }
                    "suppress" => {
                        self.suppress()?;
                        let all = Span { lo: 0, hi: self.src.len() as u32 };
                        self.sups[mark..].iter_mut().for_each(|s| s.range = all);
                    }
                    _ => return err(self.prev(), "@file の後は allow(..)、critical(..)、minor(..)、try(..)、suppress(..)、prove_steps(..) のどれかです"),
                }
                self.want(";")?;
                continue;
            }
            let (attrs, _) = self.attrs()?;
            let (st, im) = (self.is("struct"), self.is("impl"));
            if attrs.critical && !self.is("error") {
                return err_help(self.span(), "@critical を付けられるのは error だけです", "投げる所で変えるなら、fail @critical .. と書きます");
            }
            self.convert_attrs(&attrs, st, im || (st && !(attrs.from.is_empty() && attrs.into.is_empty())))?;
            if self.is("fn") {
                for g in self.funcs(attrs)? {
                    if g.body.is_none() {
                        return err(g.span, format!("{} の本体がありません", g.name));
                    }
                    f.funcs.push(g);
                }
            } else if self.is("struct") || self.is("enum") || (self.is("error") && matches!(self.peek2(), T::Id(_))) {
                let t = self.type_decl(attrs)?;
                f.items.push((t.name.clone(), t.span, lo.to(self.prev())));
                f.types.push(t);
            } else if self.eat("trait") {
                let name = self.name()?;
                let span = self.prev();
                let tps = self.tparams()?;
                let m = self.members(Kind::Trait)?;
                f.items.push((name.clone(), span, lo.to(self.prev())));
                let mut funcs = m.funcs;
                funcs.iter_mut().for_each(|g| g.attrs.open |= attrs.open);
                f.traits.push(TraitDecl { name, span, tps, consts: m.consts, funcs });
            } else if self.eat("impl") {
                let tps = self.tparams()?;
                // 標準ライブラリだけは、trait なしで `impl Vec<T> { .. }` と書く
                if lo.lo >= expand::std_at(self.src) {
                    let t = self.ty1()?;
                    let TyK::Name(n, a) = t.k else { unreachable!() };
                    let m = self.members(Kind::Impl)?;
                    f.impls.push(Impl { tps, tr: (String::new(), t.span, vec![]), implicit: false, target: (n, t.span, a), consts: vec![], funcs: m.funcs });
                    continue;
                }
                let tr = self.trait_ref()?;
                self.convert_attrs(&attrs, false, tr.0 == "From")?;
                if !self.eat("for") {
                    return err_help(self.span(), "impl には for が要ります", "型のメソッドは、struct の { } の中に書きます");
                }
                let t = self.ty1()?;
                let TyK::Name(n, a) = t.k else { return err(t.span, "型の名前が来るはずです") };
                let target = (n, t.span, a);
                let m = self.members(Kind::Impl)?;
                f.impls.push(Impl { tps, tr, implicit: attrs.implicit, target, consts: m.consts, funcs: m.funcs });
            } else if self.is("const") {
                let c = self.const_(attrs)?;
                f.items.push((c.name.clone(), c.span, lo.to(self.prev())));
                f.consts.push(c);
            } else if self.is("union") {
                self.bump();
                let name = self.name()?;
                let span = self.prev();
                self.want("=")?;
                let t = self.ty()?;
                self.want(";")?;
                f.items.push((name.clone(), span, lo.to(self.prev())));
                f.unions.push((name, span, t));
            } else {
                return err(self.span(), format!("fn や struct などの宣言が来るはずですが、{} があります", self.show()));
            }
            self.close(mark);
        }
        f.sups = std::mem::take(&mut self.sups);
        Ok(f)
    }
    /// `@suppress` の後ろの `(unused, always)`。範囲の終わりは、付けた相手を読み終えてから `close` で決める
    fn suppress(&mut self) -> Res<()> {
        let lo = self.prev();
        self.want("(")?;
        let v = self.list(")", |p| Ok((p.name()?, p.prev())))?;
        if v.is_empty() {
            return err_help(lo, "消す警告の名前がありません", format!("書けるのは {} です", crate::lint::NAMES.join("、")));
        }
        for (name, span) in v {
            if !crate::lint::NAMES.contains(&name.as_str()) {
                return err_help(span, format!("{name} という警告はありません"), format!("書けるのは {} です", crate::lint::NAMES.join("、")));
            }
            self.sups.push(Suppress { name, span, range: Span { lo: lo.lo, hi: 0 } });
        }
        Ok(())
    }
    fn close(&mut self, mark: usize) {
        let hi = self.prev().hi;
        self.sups[mark..].iter_mut().filter(|s| s.range.hi == 0).for_each(|s| s.range.hi = hi);
    }

    /// `@sealed pub` のような、宣言の前に並ぶもの。2つ目は `mut` が付いていたか
    fn attrs(&mut self) -> Res<(Attrs, bool)> {
        let mut a = Attrs::default();
        while self.eat("@") {
            let n = self.name()?;
            match n.as_str() {
                "sealed" => a.sealed = true,
                "final" => a.final_ = true,
                "override" => a.override_ = true,
                "implicit" => a.implicit = true,
                "critical" => a.critical = true,
                "with" => {
                    self.want("(")?;
                    a.with = Some(self.expr()?);
                    self.want(")")?;
                }
                "try" => a.hook = Some(self.hook()?),
                "suppress" => self.suppress()?,
                "from" | "into" => {
                    self.want("(")?;
                    let v = self.list(")", |p| Ok((p.name()?, p.prev())))?;
                    if n == "from" { a.from.extend(v) } else { a.into.extend(v) }
                }
                _ => return err_help(self.prev(), format!("@{n} はまだ使えません"), "今使えるのは @sealed、@final、@override、@from、@into、@implicit、@critical、@with、@try、@suppress です"),
            }
        }
        // 1つのファイルだけを動かす間は、pub と sub は「見える」ことに変わりがない。警告の強さと、fails を推論するかに使う
        let sees = |p: &Self| matches!(p.peek2(), T::Id(_));
        if self.eat("pub") || (self.is("sub") && sees(self) && self.eat("sub")) {
            a.open = true;
        } else if self.is("pri") && sees(self) {
            self.bump();
            a.pri = true;
        }
        Ok((a, self.eat("mut")))
    }
    /// `@try` の後ろの `(|e| ..)`
    fn hook(&mut self) -> Res<Hook> {
        let span = self.prev();
        self.want("(")?;
        let e = self.expr()?;
        self.want(")")?;
        let E::Closure(mut ps, body, false) = e.k else { return err_help(e.span, "@try には、エラーを1つ受け取る関数を書きます", "@try(|e| print(e))") };
        let (Some((p, None)), true) = (ps.pop(), ps.is_empty()) else { return err_help(e.span, "@try の関数の引数は、エラー1つだけです", "@try(|e| print(e))") };
        let arms = match (body.k, &p.k) {
            (E::Match(s, arms), P::Bind(x, _)) if matches!(&s.k, E::Var(y) if x == y) => arms,
            (k, _) => vec![Arm { pat: None, guard: None, bind: Some(p), span: body.span, body: Expr { k, span: body.span }, any: vec![] }],
        };
        Ok(Hook { span, arms })
    }
    /// 変換の印が、付けられない所に付いていないか
    fn convert_attrs(&self, a: &Attrs, names: bool, implicit: bool) -> Res<()> {
        if !names && !(a.from.is_empty() && a.into.is_empty()) {
            return err(self.span(), "@from と @into を付けられるのは、struct とそのフィールドだけです");
        }
        if (a.with.is_some() || a.hook.is_some()) && !self.is("fn") {
            return err(self.span(), "@with と @try を付けられるのは関数だけです");
        }
        if a.implicit && !implicit {
            return err(self.span(), "@implicit は、@from か @into の付いた struct か、impl From に付けます");
        }
        Ok(())
    }
    fn const_(&mut self, attrs: Attrs) -> Res<Const> {
        self.want("const")?;
        let name = self.name()?;
        let span = self.prev();
        self.want(":")?;
        let ty = self.ty()?;
        let val = if self.eat("=") { Some(self.expr()?) } else { None };
        self.want(";")?;
        Ok(Const { name, span, ty, val, attrs })
    }
    fn type_decl(&mut self, attrs: Attrs) -> Res<TypeDecl> {
        let (is_enum, is_error) = (self.is("enum"), self.is("error"));
        self.bump();
        let name = self.name()?;
        let span = self.prev();
        let tps = self.tparams()?;
        if is_error && !tps.is_empty() {
            return err(span, "error に型の引数は付けられません");
        }
        let parent = if !is_enum && self.eat(":") { Some(self.ty1()?) } else { None };
        let mut has = vec![];
        if self.eat("has") {
            has.push(self.trait_ref()?);
            while self.eat(",") {
                has.push(self.trait_ref()?);
            }
        }
        let empty = !is_enum && self.eat(";");
        let m = if empty { Members::default() } else { self.members(if is_enum { Kind::Enum } else { Kind::Struct })? };
        if !empty && !is_enum && m.fields.is_empty() && m.consts.is_empty() && m.funcs.is_empty() {
            return err_help(self.prev(), "中身の無い { } は要りません", format!("{} {name}; のように書きます", if is_error { "error" } else { "struct" }));
        }
        Ok(TypeDecl { name, span, is_enum, is_error, attrs, tps, parent, has, fields: m.fields, variants: m.variants, consts: m.consts, funcs: m.funcs })
    }
    /// `<T has Ord, const n: usize>`。無ければ空
    fn tparams(&mut self) -> Res<Vec<TParam>> {
        let mut v: Vec<TParam> = vec![];
        if !self.eat("<") {
            return Ok(v);
        }
        loop {
            let konst = self.eat("const");
            let name = self.name()?;
            let span = self.prev();
            if v.iter().any(|t| t.name == name) {
                return err(span, format!("{name} を2回書いています"));
            }
            let (mut num, mut sup) = (None, None);
            if konst {
                self.want(":")?;
                num = Some(self.ty1()?);
            } else if self.eat(":") {
                sup = Some(self.ty()?);
            }
            let has = self.has_list()?;
            v.push(TParam { name, span, num, sup, has });
            if !self.eat(",") {
                break;
            }
        }
        self.want_gt()?;
        Ok(v)
    }
    /// `Show`、`From<Celsius>`
    fn trait_ref(&mut self) -> Res<TraitRef> {
        let t = self.ty1()?;
        match t.k {
            TyK::Name(n, a) => Ok((n, t.span, a)),
            _ => err(t.span, "trait の名前が来るはずです"),
        }
    }
    /// `has Show + Ord`
    fn has_list(&mut self) -> Res<Vec<TraitRef>> {
        let mut v = vec![];
        if self.eat("has") {
            v.push(self.trait_ref()?);
            while self.eat("+") {
                v.push(self.trait_ref()?);
            }
        }
        Ok(v)
    }
    /// `where K has Hash, V: i64 | f64`。型の引数に書いたのと同じ意味
    fn where_(&mut self, tps: &mut [TParam]) -> Res<()> {
        if !self.eat("where") {
            return Ok(());
        }
        loop {
            let s = self.span();
            let Some(t) = tps.iter_mut().find(|t| matches!(self.peek(), T::Id(x) if *x == t.name)) else {
                return err_help(s, "where に書けるのは、まだ型の引数の条件だけです", "xs.len >= 1 のような条件は、関数の最初の assert(..) で書きます");
            };
            self.bump();
            if self.eat(":") {
                t.sup = Some(self.ty()?);
            }
            t.has.extend(self.has_list()?);
            if !self.eat(",") || self.is("{") {
                return Ok(());
            }
        }
    }
    fn field(&mut self, attrs: Attrs) -> Res<Field> {
        let name = self.name()?;
        let span = self.prev();
        self.want(":")?;
        let ty = self.ty()?;
        let default = if self.eat("=") { Some(self.expr()?) } else { None };
        Ok(Field { name, span, ty, default, attrs })
    }
    /// 型や trait の `{ .. }` の中
    fn members(&mut self, kind: Kind) -> Res<Members> {
        self.want("{")?;
        let mut m = Members::default();
        let mark = self.sups.len();
        while !self.eat("}") {
            self.close(mark);
            let (attrs, _) = self.attrs()?;
            self.convert_attrs(&attrs, matches!(kind, Kind::Struct) && !self.is("fn") && !self.is("const"), false)?;
            if self.is("fn") {
                m.funcs.extend(self.funcs(attrs)?);
                continue;
            }
            if self.is("const") {
                m.consts.push(self.const_(attrs)?);
                continue;
            }
            if self.is("static") {
                return err(self.span(), "static はまだ使えません");
            }
            match kind {
                Kind::Struct => m.fields.push(self.field(attrs)?),
                Kind::Enum => {
                    let name = self.name()?;
                    let span = self.prev();
                    let (mut fields, mut named) = (vec![], false);
                    if self.eat("(") {
                        let ts = self.list(")", Self::ty)?;
                        fields = ts.into_iter().enumerate().map(|(i, ty)| Field { name: i.to_string(), span: ty.span, ty, default: None, attrs: Attrs::default() }).collect();
                    } else if self.eat("{") {
                        named = true;
                        fields = self.list("}", |p| p.field(Attrs::default()))?;
                    }
                    m.variants.push(Variant { name, span, fields, named });
                }
                _ => return err(self.span(), format!("fn か const が来るはずですが、{} があります", self.show())),
            }
            if !self.is("}") {
                self.want(",")?;
            }
        }
        Ok(m)
    }

    /// 関数1つか、`fn send { (s: &str) { .. } (e: Embed) { .. } }` の並び
    fn funcs(&mut self, attrs: Attrs) -> Res<Vec<Func>> {
        self.want("fn")?;
        let name = self.name()?;
        let span = self.prev();
        if !self.eat("{") {
            return Ok(vec![self.func(name, span, attrs, None)?]);
        }
        let mut v: Vec<Func> = vec![];
        while !self.eat("}") {
            let span = self.span();
            let f = self.func(name.clone(), span, attrs.clone(), Some(v.len()))?;
            if f.many {
                return err(span, "可変長引数は、引数の型で呼び分ける関数とは一緒に使えません");
            }
            v.push(f);
        }
        if v.is_empty() {
            return err(span, format!("{name} の中身がありません"));
        }
        Ok(v)
    }
    /// 名前の後ろ
    fn func(&mut self, name: String, span: Span, attrs: Attrs, alt: Option<usize>) -> Res<Func> {
        let mut tps = self.tparams()?;
        self.want("(")?;
        let (mut first, mut many) = (true, false);
        let (mut defs, mut at) = (vec![], vec![]);
        let params = self.list(")", |p| {
            let s = p.span();
            at.push(s);
            let me = |p: &Self, k| TyExpr { k, span: s.to(p.prev()) };
            let first = std::mem::replace(&mut first, false);
            if many {
                return err(s, "可変長引数は、最後に1つだけ書けます");
            }
            defs.push(None);
            if first && p.eat("&") {
                let m = p.eat("mut");
                p.want("self")?;
                let t = me(p, TyK::Name("Self".into(), vec![]));
                return Ok(("self".into(), false, me(p, TyK::Ref(Box::new(t), m))));
            }
            let m = p.eat("mut");
            if first && p.eat("self") {
                return Ok(("self".into(), m, me(p, TyK::Name("Self".into(), vec![]))));
            }
            let n = p.var_name()?;
            *at.last_mut().unwrap() = s.to(p.prev());
            p.want(":")?;
            if p.eat("...") {
                many = true;
                let t = p.ty()?;
                return Ok((n, m, TyExpr { span: t.span, k: TyK::Name("Vec".into(), vec![t]) }));
            }
            let t = p.ty()?;
            if p.eat("=") {
                *defs.last_mut().unwrap() = Some(p.expr()?);
            } else if defs.iter().any(Option::is_some) {
                return err_help(s, format!("{n} に既定値がありません"), "既定値のある引数は、後ろにまとめます");
            }
            Ok((n, m, t))
        })?;
        let ret = if self.eat("->") { Some(self.ty()?) } else { None };
        let fails = self.fails(false)?;
        self.where_(&mut tps)?;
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
            Some(Block { stmts: vec![], last: Some(Box::new(e)), span })
        } else if self.eat(";") {
            None
        } else {
            Some(self.block()?)
        };
        if let (true, None) = (attrs.with.is_some() || attrs.hook.is_some(), &body) {
            return err(span, "本体の無い関数に、@with と @try は付けられません");
        }
        if let Some(Expr { k: E::Str(v), .. }) = &attrs.with {
            // 失敗したときに文字にするので、そこで失敗したり、何かを書き換えたりするものは書けない
            fn plain(e: &Expr) -> bool {
                match &e.k {
                    E::Var(_) => true,
                    E::Member(a, _) | E::Field(a, _) => plain(a),
                    _ => false,
                }
            }
            if let Some(e) = v.iter().find_map(|p| if let StrPart::Expr(e, _) = p { Some(e).filter(|e| !plain(e)) } else { None }) {
                return err(e.span, "@with の { } に書けるのは、引数とそのフィールドだけです");
            }
        } else if let Some(e) = &attrs.with {
            return err(e.span, "@with には、\"..\" の文字列を書きます");
        }
        Ok(Func { name, span, tps, params, at, defs, many, alt, ret, fails, body, attrs })
    }
    /// 呼び出しの引数。`tls: true` と `...list` も書ける
    fn args(&mut self) -> Res<Vec<Expr>> {
        self.list(")", |p| {
            let lo = p.span();
            if p.eat("...") {
                let e = p.expr()?;
                return Ok(Expr { span: lo.to(e.span), k: E::Spread(Box::new(e)) });
            }
            if matches!(p.peek(), T::Id(x) if !KEYWORDS.contains(&x.as_str())) && *p.peek2() == T::P(":") {
                let n = p.name()?;
                p.bump();
                let e = p.expr()?;
                return Ok(Expr { span: lo.to(e.span), k: E::Named(n, Box::new(e)) });
            }
            p.expr()
        })
    }

    // ---- 型 ----
    fn ty(&mut self) -> Res<TyExpr> {
        let t = self.ty1()?;
        if !self.is("|") {
            return Ok(t);
        }
        let lo = t.span;
        let mut v = vec![t];
        while self.eat("|") {
            v.push(self.ty1()?);
        }
        Ok(TyExpr { k: TyK::Union(v), span: lo.to(self.prev()) })
    }
    /// `fails E`、`fails _`。関数の型では、`|` が別の意味になることがあるので、2つ以上なら `fails (A | B)` と書く
    fn fails(&mut self, one: bool) -> Res<Option<Fails>> {
        if !self.eat("fails") {
            return Ok(None);
        }
        let mut f = Fails { any: false, of: vec![] };
        if self.eat("!") {
            return Ok(Some(f));
        }
        let many = self.eat("(");
        loop {
            if self.eat("_") {
                f.any = true;
            } else {
                let mark = self.mark()?;
                f.of.push((mark, self.ty1()?));
            }
            if (one && !many) || !self.eat("|") {
                break;
            }
        }
        if many {
            self.want(")")?;
        }
        Ok(Some(f))
    }
    /// `@critical` か `@minor`
    fn mark(&mut self) -> Res<Option<bool>> {
        if !self.eat("@") {
            return Ok(None);
        }
        match self.name()?.as_str() {
            "critical" => Ok(Some(true)),
            "minor" => Ok(Some(false)),
            n => err(self.prev(), format!("ここに書けるのは @critical か @minor です。@{n} は書けません")),
        }
    }
    /// `|` を含まない型。パターンと `as` では、`|` が別の意味になるため
    fn ty1(&mut self) -> Res<TyExpr> {
        let lo = self.span();
        let k = if self.eat("&") {
            let m = self.eat("mut");
            TyK::Ref(Box::new(self.ty1()?), m)
        } else if self.eat("(") {
            TyK::Tup(self.list(")", Self::ty)?)
        } else if self.eat("[") {
            let t = self.ty()?;
            let n = if self.eat(";") { Some(Box::new(self.expr()?)) } else { None };
            self.want("]")?;
            TyK::Arr(Box::new(t), n)
        } else if self.is("dyn") && matches!(self.peek2(), T::Id(_)) {
            self.bump();
            TyK::Dyn(Box::new(self.ty1()?))
        } else if self.eat("fn") {
            self.want("(")?;
            let ps = self.list(")", Self::ty)?;
            let s = self.prev();
            let r = if self.eat("->") { self.ty1()? } else { TyExpr { k: TyK::Tup(vec![]), span: s } };
            TyK::Fn(ps, Box::new(r), self.fails(true)?)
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
                let mut v = vec![self.ty_arg()?];
                while self.eat(",") {
                    v.push(self.ty_arg()?);
                }
                self.want_gt()?;
                TyK::Name(n, v)
            }
        };
        Ok(TyExpr { k, span: lo.to(self.prev()) })
    }

    /// 型の引数。数のこともある
    fn ty_arg(&mut self) -> Res<TyExpr> {
        if let T::Int(..) = self.peek() {
            let e = self.add()?;
            return Ok(TyExpr { span: e.span, k: TyK::Num(Box::new(e)) });
        }
        self.ty()
    }

    // ---- 文 ----
    fn block(&mut self) -> Res<Block> {
        let np = std::mem::replace(&mut self.no_pipe, false);
        let lo = self.span();
        self.want("{")?;
        let (mut stmts, mut last) = (vec![], None);
        let start = self.start;
        while !self.eat("}") {
            if *self.peek() == T::Eof {
                return err(lo, "{ が閉じていません");
            }
            let mark = self.sups.len();
            while self.is("@") {
                self.bump();
                if !self.eat("suppress") {
                    return err_help(self.span(), "文に付けられるのは @suppress だけです", "@suppress(unused) のように、警告の名前を書きます");
                }
                self.suppress()?;
            }
            let s = self.span();
            self.start = s.lo;
            let k = self.stmt()?;
            let span = s.to(self.prev());
            self.close(mark);
            match k {
                S::Expr(e) => {
                    if self.eat(";") {
                        stmts.push(Stmt { k: S::Expr(e), span });
                    } else if self.is("}") {
                        last = Some(Box::new(e));
                    } else if self.ends_with_block(&e) {
                        stmts.push(Stmt { k: S::Expr(e), span });
                    } else {
                        self.want(";")?;
                    }
                }
                k => stmts.push(Stmt { k, span }),
            }
        }
        (self.no_pipe, self.start) = (np, start);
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
                let mut v = self.list(")", Self::or_pat)?;
                // `(x)` は、ただの括弧
                match v.len() {
                    1 if !matches!(v[0].k, P::Rest) && self.t[self.i - 2].t != T::P(",") => return Ok(v.pop().unwrap()),
                    _ => P::Tup(v),
                }
            }
            T::P("[") => {
                self.bump();
                P::Row(self.list("]", Self::or_pat)?)
            }
            T::P(op @ (".." | "..=")) => {
                self.bump();
                if op == ".." && [",", ")", "]"].iter().any(|p| self.is(p)) {
                    P::Rest
                } else {
                    P::Range(None, Some(Box::new(self.unary()?)), op == "..=")
                }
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
                let p = self.or_pat()?;
                self.want(")")?;
                P::Some(Box::new(p))
            }
            T::Id(x) if x == "mut" => {
                self.bump();
                let x = self.var_name()?;
                self.at_pat(x, true)?
            }
            T::Id(x) if is_type_name(&x) => match self.con_pat()? {
                // `MIN..=MAX`
                P::Ty(TyExpr { k: TyK::Name(n, a), .. }, q) if a.is_empty() && matches!(q.k, P::Wild) && (self.is("..") || self.is("..=")) => {
                    let e = Expr { k: E::Var(n), span: lo.to(self.prev()) };
                    self.range_pat(e)?
                }
                P::Con(Some(q), n, PArgs::Unit) if !q.is_empty() && (self.is("..") || self.is("..=")) => {
                    let e = Expr { k: E::Path(q, n), span: lo.to(self.prev()) };
                    self.range_pat(e)?
                }
                k => k,
            },
            T::P(".") => {
                self.bump();
                P::Con(None, self.name()?, self.pat_args()?)
            }
            T::Id(x) if x != "true" && x != "false" => {
                let x = self.var_name()?;
                self.at_pat(x, false)?
            }
            _ => {
                let a = self.unary()?;
                if self.is("..=") || self.is("..") {
                    self.range_pat(a)?
                } else {
                    P::Lit(Box::new(a))
                }
            }
        };
        Ok(Pat { k, span: lo.to(self.prev()) })
    }
    /// `x @ 1..5`
    fn at_pat(&mut self, x: String, m: bool) -> Res<P> {
        Ok(if self.eat("@") { P::At(x, m, Box::new(self.pat()?)) } else { P::Bind(x, m) })
    }
    /// `a..z`、`a..`
    fn range_pat(&mut self, a: Expr) -> Res<P> {
        let incl = self.is("..=");
        self.bump();
        let end = ["=>", ",", ")", "]", "|", "}", "{"].iter().any(|p| self.is(p)) || self.is("if") || self.is("&&");
        let z = if end && !incl { None } else { Some(Box::new(self.unary()?)) };
        Ok(P::Range(Some(Box::new(a)), z, incl))
    }
    /// 型の名前で始まるパターン
    fn con_pat(&mut self) -> Res<P> {
        if *self.peek2() == T::P("::") {
            let q = self.name()?;
            self.bump();
            return Ok(P::Con(Some(q), self.name()?, self.pat_args()?));
        }
        let t = self.ty1()?;
        if let TyK::Name(n, _) = &t.k {
            if self.is("(") && (n == "Ok" || n == "Err") {
                return Ok(P::Con(None, n.clone(), self.pat_args()?));
            }
            if self.is("(") {
                return err_help(t.span, format!("{n} が enum のどの値かわかりません"), format!(".{n}(..) か、型の名前::{n}(..) と書きます"));
            }
            if self.is("{") && !self.no_pipe {
                return Ok(P::Con(Some(String::new()), n.clone(), self.pat_args()?));
            }
        }
        // `Werewolf w` の w
        let bind = match self.peek() {
            T::Id(x) if x == "mut" || !KEYWORDS.contains(&x.as_str()) => self.pat()?,
            _ => Pat { k: P::Wild, span: t.span },
        };
        if !matches!(bind.k, P::Wild | P::Bind(..)) {
            return err(bind.span, "型の名前の後には、変数の名前を書きます");
        }
        Ok(P::Ty(t, Box::new(bind)))
    }
    fn pat_args(&mut self) -> Res<PArgs> {
        if self.eat("(") {
            return Ok(PArgs::Tup(self.list(")", Self::or_pat)?));
        }
        if self.no_pipe || !self.eat("{") {
            return Ok(PArgs::Unit);
        }
        let mut rest = false;
        let mut v = vec![];
        while !self.eat("}") {
            if self.eat("..") {
                rest = true;
                self.want("}")?;
                break;
            }
            let m = self.eat("mut");
            let n = self.var_name()?;
            let s = self.prev();
            let p = if !m && self.eat(":") { self.or_pat()? } else { Pat { k: P::Bind(n.clone(), m), span: s } };
            v.push((unmark(&n).to_string(), s, p));
            if !self.is("}") {
                self.want(",")?;
            }
        }
        Ok(PArgs::Named(v, rest))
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
            if matches!(e.k, E::Else(..) | E::ElseMatch(..) | E::Match(..)) && self.eat("?") {
                // 受けなかった残りを伝える ?
                let span = e.span.to(self.prev());
                e = Expr { k: E::Try(Box::new(e)), span };
            } else if self.is("match") {
                // `any => { if c { .. } match { 腕 } }` の match は、前の if の値を分けるものではない
                let stmt = matches!(e.k, E::If(..) | E::Cond(..) | E::While(..) | E::For(..) | E::Loop(..) | E::Block(_) | E::Match(..) | E::Else(..) | E::ElseMatch(..));
                let open = matches!(self.any.last(), Some(Some(None))) || matches!(e.k, E::Rest);
                if (stmt || open) && self.ends_with_block(&e) && open && !self.src[e.span.lo as usize..].starts_with('(') {
                    return Ok(e);
                }
                e = self.match_(e)?;
            } else if self.is("else") && !matches!(e.k, E::If(..) | E::Cond(..)) && !matches!(self.peek2(), T::P("=>")) {
                // `else =>` と `else |x| =>` は、次の腕の始まり
                let save = self.i;
                self.bump();
                if self.is("|") {
                    let p = self.capture()?;
                    if self.is("=>") {
                        self.i = save;
                        return Ok(e);
                    }
                    let body = self.braced()?;
                    let (at, span) = (body.span, e.span.to(body.span));
                    e = Expr { k: E::ElseMatch(Box::new(e), vec![Arm { pat: None, guard: None, bind: Some(p), body, span: at, any: vec![] }]), span };
                    continue;
                }
                if self.eat("match") {
                    self.want("{")?;
                    let arms = self.match_arms()?;
                    let span = e.span.to(self.prev());
                    e = Expr { k: E::ElseMatch(Box::new(e), arms), span };
                    continue;
                }
                let b = self.body()?;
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
        let arms = self.match_arms()?;
        let span = subj.span.to(self.prev());
        Ok(Expr { k: E::Match(Box::new(subj), arms), span })
    }
    /// `if` と `else` の後ろ。`fail` `return` `break` `continue` 1つだけなら、`{ }` を省ける
    fn body(&mut self) -> Res<Block> {
        let T::Id(x) = self.peek().clone() else { return self.block() };
        if !["fail", "return", "break", "continue"].contains(&x.as_str()) {
            return self.block();
        }
        let (lo, np) = (self.span(), std::mem::replace(&mut self.no_pipe, false));
        let twice = |s: Span| err_help(s, format!("{x} と else のどちらが先かわかりません"), "{ } で囲んで、else がどこに付くかを書きます");
        if self.t.get(self.i + 1).is_some_and(|t| matches!(&t.t, T::Id(x) if x == "else")) {
            return twice(self.t[self.i + 1].span);
        }
        let e = self.atom()?;
        if let E::Return(Some(v)) | E::Break(_, Some(v)) | E::Fail(v, _) = &e.k
            && matches!(v.k, E::Else(..) | E::ElseMatch(..))
            && !self.src[v.span.lo as usize..].starts_with('(')
        {
            return twice(v.span);
        }
        self.no_pipe = np;
        let span = lo.to(self.prev());
        Ok(Block { stmts: vec![], last: Some(Box::new(e)), span })
    }
    /// 中身を持つ `{ .. }` を、式として読む
    fn braced(&mut self) -> Res<Expr> {
        let b = self.body()?;
        let span = b.span;
        Ok(Expr { k: E::Block(b), span })
    }
    fn match_arms(&mut self) -> Res<Vec<Arm>> {
        let mut out: Vec<Arm> = vec![];
        self.arms(|p| {
            let lo = p.span();
            if matches!(p.peek(), T::Id(x) if x == "any") && *p.peek2() == T::P("=>") {
                p.bump();
                p.any.push(Some(None));
                return Ok((None, None, None, lo));
            }
            if p.eat("else") {
                let bind = if p.is("|") { Some(p.capture()?) } else { None };
                return Ok((Some(None), None, bind, lo));
            }
            let pat = if p.is("if") { Pat { k: P::Wild, span: lo } } else { p.or_pat()? };
            if let P::Bind(x, _) = &pat.k {
                return err_help(pat.span, format!("{x} は何にでも当てはまります"), "全部を受ける腕は else |x| => と書きます");
            }
            let guard = if p.eat("if") { Some(p.expr()?) } else { None };
            Ok((Some(Some(pat)), guard, None, lo))
        }, |p, (pat, guard, bind, lo), body| {
            let Some(pat) = pat else {
                let Some(Some(inner)) = p.any.pop().unwrap() else { return err_help(lo, "any の中に match { .. } がありません", "共通の処理の後に match { 腕 } を書きます") };
                let body = Rc::new(body);
                for mut a in inner {
                    if a.pat.is_none() || (matches!(a.pat, Some(Pat { k: P::Wild, .. })) && a.guard.is_none()) {
                        return err_help(a.span, "any の中の match では、残り全部を受けられません", "後ろの腕に来なくなるので、外の match に書きます");
                    }
                    a.any.insert(0, body.clone());
                    out.push(a);
                }
                return Ok(());
            };
            out.push(Arm { pat, guard, bind, span: lo.to(body.span), body, any: vec![] });
            Ok(())
        })?;
        Ok(out)
    }
    /// `頭 => 式,` の並び。`{ .. }` で終わる腕は `,` を省ける
    fn arms<H>(&mut self, mut head: impl FnMut(&mut Self) -> Res<H>, mut done: impl FnMut(&mut Self, H, Expr) -> Res<()>) -> Res<()> {
        let np = std::mem::replace(&mut self.no_pipe, false);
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
                done(self, h, e)?;
                if !self.is("}") {
                    self.want(",")?;
                }
                continue;
            }
            let block = self.ends_with_block(&e);
            done(self, h, e)?;
            if !self.is("}") && !self.eat(",") && !block {
                self.want(",")?;
            }
        }
        self.no_pipe = np;
        Ok(())
    }
    /// `}` で終わるので、文の後の `;` を省けるもの
    fn ends_with_block(&self, e: &Expr) -> bool {
        // `if c return` のように、`{ }` を省いたものは `;` が要る
        let braced = |s: Span| self.src[s.lo as usize..].starts_with('{');
        match &e.k {
            E::If(_, _, t, None) => braced(t.span),
            E::If(_, _, _, Some(e)) | E::While(_, _, _, Some(e), _) => self.ends_with_block(e),
            E::Else(_, b) => braced(b.span),
            E::ElseMatch(_, v) if v.len() == 1 && v[0].bind.is_some() => self.ends_with_block(&v[0].body),
            E::Match(_, v) if self.t[self.i - 1].t != T::P("}") => v.last().is_some_and(|a| self.ends_with_block(&a.body)),
            E::Block(b) => braced(b.span),
            E::Cond(..) | E::Match(..) | E::Rest | E::While(..) | E::For(..) | E::Loop(..) | E::ElseMatch(..) => true,
            _ => false,
        }
    }
    /// 繰り返しの本体。何度も動くので、外の `any => { .. }` の `match { .. }` は置けない
    fn looped(&mut self) -> Res<Block> {
        self.any.push(None);
        let b = self.block();
        self.any.pop();
        b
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
            let ended = a.span.lo == self.start && ["&", "-", "*", "|", "||"].contains(&p) && self.ends_with_block(&a) && !self.src[self.start as usize..].starts_with('(');
            if ended || !ops.contains(&p) || (p == "|" && self.no_pipe) {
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
        self.bin(&["+", "-", "+%", "-%", "+|", "-|", "++"], Self::mul)
    }
    fn mul(&mut self) -> Res<Expr> {
        self.bin(&["*", "/", "%", "*%", "*|"], Self::cast)
    }
    fn cast(&mut self) -> Res<Expr> {
        let mut e = self.unary()?;
        while self.eat("as") {
            let wrap = self.eat("%");
            let t = self.ty1()?;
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
            // `if c { .. } [1, 2].map(f);` や、`=> { .. } [a, b] =>` の [ は、次のものの始まり
            let ended = self.ends_with_block(&e) && !self.src[e.span.lo as usize..].starts_with('(');
            let k = if !ended && self.eat("[") {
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
                    let mut m = self.name()?;
                    if self.eat("::") {
                        m = format!("{m}::{}", self.name()?);
                    }
                    let ts = self.ty_args();
                    if self.eat("(") {
                        E::Method(Box::new(e), m, ts, self.args()?)
                    } else {
                        E::Member(Box::new(e), m)
                    }
                }
            } else if self.is("(") && matches!(e.k, E::Member(..) | E::Index(..) | E::Field(..) | E::Call(..) | E::CallV(..) | E::Closure(..)) && matches!(self.t[self.i - 1].t, T::P(")" | "]")) {
                // `(self.f)(x)`、`make(3)(4)`
                self.bump();
                E::CallV(Box::new(e), self.list(")", Self::expr)?)
            } else if self.eat("?") {
                E::Try(Box::new(e))
            } else {
                return Ok(e);
            };
            e = Expr { k, span: lo.to(self.prev()) };
        }
    }
    /// 呼び出しの型引数 `<T>(`。比較の `<` かもしれないので、`>(` まで読めたときだけ採用する
    fn ty_args(&mut self) -> Vec<TyExpr> {
        self.ty_args_before("(")
    }
    fn ty_args_before(&mut self, next: &str) -> Vec<TyExpr> {
        if !self.is("<") {
            return vec![];
        }
        let save = (self.i, self.t.clone());
        self.bump();
        let mut v = vec![];
        loop {
            match self.ty_arg() {
                Ok(t) => v.push(t),
                Err(_) => break,
            }
            if self.eat(",") {
                continue;
            }
            if self.want_gt().is_ok() && self.is(next) {
                return v;
            }
            break;
        }
        (self.i, self.t) = save;
        vec![]
    }

    fn label(&mut self) -> Option<String> {
        let looped = matches!(self.t.get(self.i + 2).map(|t| &t.t), Some(T::Id(x)) if ["for", "while", "loop"].contains(&x.as_str()));
        match (self.peek().clone(), self.peek2()) {
            (T::Id(x), T::P(":")) if looped && !KEYWORDS.contains(&x.as_str()) => {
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
                            let mut p = Parser { src: self.src, t: lex_range(self.src, r)?, i: 0, no_pipe: false, sups: vec![], any: vec![], start: u32::MAX };
                            let e = p.expr()?;
                            let mut spec = None;
                            if p.eat(":") {
                                // `{x:>8.2}`
                                let at = Span { lo: p.prev().hi, hi: r.hi };
                                spec = crate::builtin::Spec::parse(&self.src[at.lo as usize..at.hi as usize]);
                                if spec.is_none() {
                                    return err_help(at, "この表示の指定は読めません", "{x:.2} (小数の桁)、{x:>8} (右に寄せる)、{x:05} (0で埋める)、{x:x} (16進) のように書きます");
                                }
                                p.i = p.t.len() - 1;
                            }
                            if *p.peek() != T::Eof {
                                return err(p.span(), "{ } の中に書けるのは、式1つだけです");
                            }
                            self.sups.extend(p.sups);
                            StrPart::Expr(e, spec)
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
            T::P(".") => {
                let n = self.name()?;
                if self.eat("(") {
                    E::Dot(n, self.list(")", Self::expr)?)
                } else if self.is("{") && !self.no_pipe {
                    self.new_(Some(String::new()), n, vec![])?
                } else {
                    E::Dot(n, vec![])
                }
            }
            T::P("|" | "||") => {
                self.i -= 1;
                return self.closure(lo, false);
            }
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
                    let b = self.looped()?;
                    let e = if self.eat("else") {
                        if self.is("|") {
                            let Some(p) = p else { return err_help(self.span(), "else |e| を使うときは、while f() |x| のように、うまくいったときの値も受けます", "失敗だけを受けるなら、loop の中で f() else |e| { .. } と書きます") };
                            let (q, z) = (self.capture()?, self.body()?);
                            let (b, z) = (Expr { span: b.span, k: E::Block(b) }, Expr { span: z.span, k: E::Block(z) });
                            return Ok(while_err(&c, p, b, Some(q), z, label, lo.to(self.prev())));
                        }
                        let b = self.body()?;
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
                    E::For(Box::new(c), p, self.looped()?, label)
                }
                "loop" => E::Loop(self.looped()?, label),
                "return" => E::Return(self.value()?),
                "fail" if matches!(self.peek(), T::Id(_)) || self.is("@") => {
                    let mark = self.mark()?;
                    E::Fail(Box::new(self.expr()?), mark)
                }
                "unreachable" => {
                    self.want("(")?;
                    self.want(")")?;
                    E::Unreachable
                }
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
                "continue" => E::Continue(if [";", "}", ",", ")", "]"].iter().any(|p| self.is(p)) { None } else { Some(self.var_name()?) }),
                "match" if self.is("{") && self.any.iter().any(|a| a.is_some()) => {
                    match self.any.last() {
                        Some(Some(None)) => {}
                        Some(None) => return err_help(lo, "ループや |x| .. の中には、any の match { .. } を置けません", "any => { .. } の中に、そのまま1つだけ置きます"),
                        _ => return err_help(lo, "any の中の match { .. } は1つだけです", "ほかの値で分けるなら、対象を前に書きます: x match { .. }"),
                    }
                    self.bump();
                    // 腕を読む間に、もう1つ書かれないように
                    *self.any.last_mut().unwrap() = Some(Some(vec![]));
                    let arms = self.match_arms()?;
                    if arms.is_empty() {
                        return err(lo, "any の中の match { .. } に腕がありません");
                    }
                    *self.any.last_mut().unwrap() = Some(Some(arms));
                    E::Rest
                }
                "match" => return err_help(lo, "match の対象がありません", "対象を前に書きます: x match { .. }。条件だけなら if { 条件 => 値, .. }"),
                k if KEYWORDS.contains(&k) => return err(lo, format!("ここに {k} は書けません")),
                _ => {
                    if self.eat("::") {
                        let m = self.name()?;
                        if self.is("{") && !self.no_pipe {
                            let k = self.new_(Some(x), m, vec![])?;
                            return Ok(Expr { k, span: lo.to(self.prev()) });
                        }
                        let ts = self.ty_args();
                        if self.eat("(") { E::Call(x, m, ts, self.args()?) } else { E::Path(x, m) }
                    } else if self.is("[") && x != "Map" && x.starts_with(char::is_uppercase) {
                        self.bump();
                        let lo = self.prev();
                        match self.array(x.clone())? {
                            // `DIRS[0]` は定数の要素かもしれない。型かどうかは、後でわかる
                            E::List(_, mut v) if v.len() == 1 && !x.contains(char::is_lowercase) => E::Index(Box::new(Expr { k: E::Var(x), span: lo }), Box::new(v.remove(0))),
                            k => k,
                        }
                    } else if self.is("{") && !self.no_pipe && is_type_name(&x) {
                        self.new_(None, x, vec![])?
                    } else if x == "Map" && self.eat("[") {
                        E::MapLit(x, self.list("]", |p| {
                            let k = p.expr()?;
                            p.want(":")?;
                            Ok((k, p.expr()?))
                        })?)
                    } else if x == "move" && (self.is("|") || self.is("||")) {
                        return self.closure(lo, true);
                    } else {
                        if is_type_name(&x) && !self.no_pipe {
                            let ts = self.ty_args_before("{");
                            if !ts.is_empty() {
                                let k = self.new_(None, x, ts)?;
                                return Ok(Expr { k, span: lo.to(self.prev()) });
                            }
                        }
                        // `read<usize - 1>()` のように、読む型だけの書き方がある
                        let ts = if unmark(&x) == "read" && self.is("<") {
                            self.bump();
                            let t = self.read_ty()?;
                            self.want_gt()?;
                            vec![t]
                        } else {
                            self.ty_args()
                        };
                        if (x == "Ok" || x == "Err") && self.eat("(") {
                            E::Dot(x, self.list(")", Self::expr)?)
                        } else if self.eat("(") { E::Call(String::new(), x, ts, self.args()?) } else { E::Var(x) }
                    }
                }
            },
            _ => {
                if self.prev() == lo && self.src[lo.lo as usize..].starts_with('@') {
                    return err_help(lo, "ここでは @ の付いた書き方は使えません", "文字列の { } の中なら、先に let で受けてから使います");
                }
                let s = &self.src[lo.lo as usize..lo.hi as usize];
                return err(lo, format!("式が来るはずですが、{} があります", if s.is_empty() { "ファイルの終わり" } else { s }));
            }
        };
        Ok(Expr { k, span: lo.to(self.prev()) })
    }
    /// `|x| x + 1`、`|a: u64, b| ..`、`|| ..`
    fn closure(&mut self, lo: Span, moved: bool) -> Res<Expr> {
        let mut ps = vec![];
        if !self.eat("||") {
            self.want("|")?;
            while !self.eat("|") {
                let p = self.pat()?;
                // 型の中の `|` は、引数の終わりと紛れるので書けない
                let t = if self.eat(":") { Some(self.ty1()?) } else { None };
                ps.push((p, t));
                if !self.is("|") {
                    self.want(",")?;
                }
            }
        }
        let body = if self.is("match") {
            let [(Pat { k: P::Bind(x, _), span }, _)] = &ps[..] else { return err(lo, "この形で match を始めるときは、引数を1つの変数で受けます") };
            self.match_(Expr { k: E::Var(x.clone()), span: *span })?
        } else {
            self.any.push(None);
            let e = self.expr();
            self.any.pop();
            e?
        };
        let span = lo.to(body.span);
        Ok(Expr { k: E::Closure(ps, Box::new(body), moved), span })
    }
    /// `{ name, age: 20, ..v }`
    fn new_(&mut self, q: Option<String>, name: String, ts: Vec<TyExpr>) -> Res<E> {
        self.want("{")?;
        let (mut v, mut base) = (vec![], None);
        while !self.eat("}") {
            if self.eat("..") {
                if base.is_some() {
                    return err(self.prev(), ".. は1つだけ書けます");
                }
                base = Some(Box::new(self.expr()?));
            } else {
                let n = self.var_name()?;
                let s = self.prev();
                let e = if self.eat(":") { self.expr()? } else { Expr { k: E::Var(n.clone()), span: s } };
                v.push((unmark(&n).to_string(), s, e));
            }
            if !self.is("}") {
                self.want(",")?;
            }
        }
        if v.is_empty() && base.is_none() && ts.is_empty() && q.is_none() {
            return err_help(self.prev(), "中身の無い { } は要りません", format!("{name} とだけ書きます"));
        }
        Ok(E::New(q, name, ts, v, base))
    }
    /// `return` と `break` の後の値
    fn value(&mut self) -> Res<Option<Box<Expr>>> {
        if [";", "}", ",", ")", "]"].iter().any(|p| self.is(p)) { Ok(None) } else { Ok(Some(Box::new(self.expr()?))) }
    }

    fn array(&mut self, name: String) -> Res<E> {
        let np = std::mem::replace(&mut self.no_pipe, false);
        let r = if self.eat("]") {
            E::List(name, vec![])
        } else {
            let e = self.expr()?;
            if self.eat(";") {
                let n = self.expr()?;
                self.want("]")?;
                // `[|i| i * 2; 5]` は、添字から要素を作る。`,` で並べたものは、関数の並び
                if name == "Set" {
                    return err(self.prev(), format!("{name} は、[値; 個数] の形では作れません"));
                }
                match e.k {
                    E::Closure(ps, body, false) if ps.len() == 1 && ps[0].1.is_none() && matches!(ps[0].0.k, P::Bind(_, false) | P::Wild) => {
                        let x = if let P::Bind(x, _) = &ps[0].0.k { x.clone() } else { "_".into() };
                        E::FillFn(name, x, body, Box::new(n))
                    }
                    _ => E::Fill(name, Box::new(e), Box::new(n)),
                }
            } else if !matches!(name.as_str(), "" | "Vec" | "Deque" | "Set") && self.eat(":") {
                let mut v = vec![(e, self.expr()?)];
                if !self.is("]") {
                    self.want(",")?;
                }
                v.extend(self.list("]", |p| {
                    let k = p.expr()?;
                    p.want(":")?;
                    Ok((k, p.expr()?))
                })?);
                E::MapLit(name, v)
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
            let (mut cs, mut els) = (vec![], None);
            self.arms(|p| if p.eat("else") { Ok(None) } else { Ok(Some(p.expr()?)) }, |_, c, e| {
                match c {
                    _ if els.is_some() => return err(e.span, "else の後に腕は書けません"),
                    Some(c) => cs.push((c, e)),
                    None => els = Some(Box::new(e)),
                }
                Ok(())
            })?;
            return Ok(Expr { k: E::Cond(cs, els), span: lo.to(self.prev()) });
        }
        let (c, p) = self.cond()?;
        let t = self.body()?;
        let e = if !self.eat("else") {
            None
        } else if self.is("|") {
            let Some(p) = p else { return err_help(self.span(), "else |e| を使うときは、if f() |x| のように、うまくいったときの値も受けます", "失敗だけを受けるなら、f() else |e| { .. } と書きます") };
            let (q, b) = (self.capture()?, self.body()?);
            let (at, span) = (t.span, lo.to(self.prev()));
            return Ok(Expr { k: on_err(&c, p, Expr { k: E::Block(t), span: at }, Some(q), Expr { span: b.span, k: E::Block(b) }), span });
        } else if self.is("if") {
            let lo = self.span();
            self.bump();
            Some(Box::new(self.if_(lo)?))
        } else {
            let b = self.body()?;
            let span = b.span;
            Some(Box::new(Expr { k: E::Block(b), span }))
        };
        Ok(Expr { k: E::If(Box::new(c), p, t, e), span: lo.to(self.prev()) })
    }
}

/// 失敗したかどうかで分ける。`match { Ok(p) => a, Err(q) => b }` と同じ。`q` が無ければ、残りは全部 `b`
pub fn on_err(e: &Expr, p: Pat, a: Expr, q: Option<Pat>, b: Expr) -> E {
    let arm = |n: &str, p: Pat, body: Expr| {
        let span = p.span;
        Arm { pat: Some(Pat { k: P::Con(None, n.into(), PArgs::Tup(vec![p])), span }), guard: None, bind: None, body, span, any: vec![] }
    };
    let z = match q {
        Some(q) => arm("Err", q, b),
        None => Arm { pat: None, guard: None, bind: None, span: b.span, body: b, any: vec![] },
    };
    E::Match(Box::new(e.clone()), vec![arm("Ok", p, a), z])
}
/// 失敗したら終わる繰り返し。`loop { f() match { Ok(x) => .., Err(e) => { ..; break } } }` と同じ
pub fn while_err(c: &Expr, p: Pat, a: Expr, q: Option<Pat>, b: Expr, label: Option<String>, span: Span) -> Expr {
    let none = Span::default();
    let end = Stmt { k: S::Expr(Expr { k: E::Break(None, None), span: none }), span: none };
    let z = Expr { span: b.span, k: E::Block(Block { span: b.span, stmts: vec![Stmt { span: b.span, k: S::Expr(b) }, end], last: None }) };
    let m = Expr { k: on_err(c, p, a, q, z), span };
    Expr { k: E::Loop(Block { span, stmts: vec![Stmt { span, k: S::Expr(m) }], last: None }, label), span }
}

#[derive(Clone, Copy)]
enum Kind {
    Struct,
    Enum,
    Trait,
    Impl,
}
#[derive(Default)]
struct Members {
    fields: Vec<Field>,
    variants: Vec<Variant>,
    consts: Vec<Const>,
    funcs: Vec<Func>,
}

/// 型の名前に見えるか。自作の型は大文字で始める
pub fn is_type_name(s: &str) -> bool {
    s.starts_with(char::is_uppercase) || is_int_name(s) || ["f64", "bool", "char"].contains(&s)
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
        "-|" => Op::SSub,
        "*|" => Op::SMul,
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
