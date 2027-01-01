//! struct、enum、union、継承、trait。
//!
//! 1. `declare_types`: 名前に番号を付け、親から順に `Adt` を作る
//! 2. 式やパターンから呼ばれる、フィールド・メソッド・値の作成
//!
//! メソッドの呼び分けは、名前ではなく「メソッドの番号」で行う。
//! 番号は、最初に宣言した型か trait ごとに別なので、`Animal::cry` と `Cry::cry` は混ざらない。

use super::*;
use std::collections::BTreeSet;

/// 足し算などの、最初からある trait。同じ名前で書けば、そちらが使われる。
const PRELUDE: &str = "
trait Add { fn add(&self, o: &Self) -> Self; }
trait Sub { fn sub(&self, o: &Self) -> Self; }
trait Mul { fn mul(&self, o: &Self) -> Self; }
trait Div { fn div(&self, o: &Self) -> Self; }
trait Rem { fn rem(&self, o: &Self) -> Self; }
trait Neg { fn neg(&self) -> Self; }
";

#[derive(Default)]
pub struct Types {
    pub adts: Vec<Adt>,
    pub traits: Vec<Trait>,
    pub names: HashMap<String, Named>,
    /// メソッドの番号から、名前
    pub sels: Vec<String>,
    /// 関数の番号から、宣言と持ち主
    pub fns: Vec<FnInfo>,
    pub consts: HashMap<String, Const>,
    /// union に入る型の包み。型ごとに1つ
    cases: Vec<(Ty, Rc<Con>)>,
    cons: usize,
    /// 定数や既定値を展開している深さ
    depth: usize,
}

#[derive(Clone)]
pub enum Named {
    Adt(usize),
    Trait(usize),
    Union(TyExpr),
}

#[derive(Clone)]
pub struct FnInfo {
    pub decl: Rc<Func>,
    /// 本体の中の `Self`
    pub self_ty: Option<Ty>,
    /// struct や enum の `{ }` の中に書いたものなら、その型
    pub body_of: Option<usize>,
}

#[derive(Default)]
pub struct Trait {
    /// 名前、番号、宣言(既定の本体があればそれを使う)
    methods: Vec<(String, usize, usize)>,
    statics: Vec<(String, usize)>,
    consts: Vec<Const>,
}

pub struct Adt {
    pub name: String,
    sealed: bool,
    is_enum: bool,
    parent: Option<usize>,
    kids: Vec<usize>,
    /// 親のものが先
    fields: Vec<FieldT>,
    variants: Vec<VariantT>,
    con: Rc<Con>,
    pub vt: HashMap<usize, usize>,
    statics: HashMap<String, usize>,
    consts: HashMap<String, Const>,
    traits: BTreeSet<usize>,
}

#[derive(Clone)]
struct FieldT {
    name: String,
    ty: Ty,
    expr: TyExpr,
    default: Option<Expr>,
    pri: bool,
    owner: usize,
}

struct VariantT {
    con: Rc<Con>,
    fields: Vec<FieldT>,
}

/// 呼ぶ相手。
#[derive(Clone, Copy)]
enum Target {
    /// 実行時の型で決まる。メソッドの番号と、型を調べるための関数
    Virt(usize, usize),
    Fixed(usize),
}

impl Checker {
    // ---- 宣言 ----
    pub fn declare_types(&mut self, f: &File) -> Res<()> {
        let prelude = crate::parse::parse(PRELUDE).expect("PRELUDE");
        let mine: Vec<&str> = f.traits.iter().map(|t| t.name.as_str()).collect();
        let traits: Vec<TraitDecl> = prelude.traits.into_iter().filter(|t| !mine.contains(&t.name.as_str())).chain(f.traits.iter().cloned()).collect();

        for (i, t) in traits.iter().enumerate() {
            self.name_type(&t.name, t.span, Named::Trait(i))?;
            self.inf.traits.push(t.name.clone());
        }
        for (i, t) in f.types.iter().enumerate() {
            self.name_type(&t.name, t.span, Named::Adt(i))?;
            self.inf.names.push(t.name.clone());
            self.inf.copy_adt.push(t.is_enum && t.variants.iter().all(|v| v.fields.is_empty()));
        }
        for (n, s, t) in &f.unions {
            self.name_type(n, *s, Named::Union(t.clone()))?;
        }
        for c in &f.consts {
            if c.val.is_none() {
                return err(c.span, format!("{} の値がありません", c.name));
            }
            if self.ts.consts.insert(c.name.clone(), c.clone()).is_some() {
                return err(c.span, format!("{} は2回定義されています", c.name));
            }
        }
        // 親が先に並ぶ順番を決める。型の中身を読む前に、親子だけをつないでおく
        let mut parent = vec![None; f.types.len()];
        for (i, t) in f.types.iter().enumerate() {
            let (id, name) = (self.con_id(), t.name.clone());
            let con = Rc::new(Con { id, adt: i, name: name.clone(), shape: Shape::Unit });
            self.ts.adts.push(Adt {
                name,
                sealed: t.attrs.sealed,
                is_enum: t.is_enum,
                parent: None,
                kids: vec![],
                fields: vec![],
                variants: vec![],
                con,
                vt: HashMap::new(),
                statics: HashMap::new(),
                consts: HashMap::new(),
                traits: BTreeSet::new(),
            });
        }
        for (i, t) in f.types.iter().enumerate() {
            let Some((p, s)) = &t.parent else { continue };
            let q = match self.ts.names.get(p) {
                Some(Named::Adt(q)) if !f.types[*q].is_enum => *q,
                Some(Named::Trait(_)) => return err_help(*s, format!("{p} は trait なので、継承できません"), format!("has {p} と書きます")),
                _ => return err(*s, format!("{p} という struct はありません")),
            };
            if f.types[q].attrs.final_ {
                return err(*s, format!("{p} は @final なので、継承できません"));
            }
            parent[i] = Some(q);
            self.ts.adts[i].parent = Some(q);
            self.ts.adts[q].kids.push(i);
        }
        let mut order = vec![];
        for i in 0..f.types.len() {
            let (mut chain, mut j) = (vec![], Some(i));
            while let Some(k) = j.filter(|k| !order.contains(k)) {
                if chain.contains(&k) {
                    return err(f.types[i].span, format!("{} の継承が輪になっています", f.types[i].name));
                }
                chain.push(k);
                j = parent[k];
            }
            order.extend(chain.into_iter().rev());
        }
        for (i, t) in traits.iter().enumerate() {
            self.build_trait(i, t)?;
        }
        for im in &f.impls {
            if !matches!(self.ts.names.get(&im.tr.0), Some(Named::Trait(_))) {
                return err(im.tr.1, format!("{} という trait はありません", im.tr.0));
            }
            if !matches!(self.ts.names.get(&im.target.0), Some(Named::Adt(_))) {
                return err_help(im.target.1, format!("{} に trait は足せません", im.target.0), "段階2で足せるのは、自分で宣言した struct と enum だけです");
            }
        }
        for i in order {
            let impls: Vec<&Impl> = f.impls.iter().filter(|m| m.target.0 == f.types[i].name).collect();
            self.build_adt(i, &f.types[i], &impls)?;
        }
        Ok(())
    }
    fn name_type(&mut self, n: &str, span: Span, k: Named) -> Res<()> {
        if !n.starts_with(char::is_uppercase) {
            return err(span, format!("型の名前は大文字で始めます: {n}"));
        }
        if ["Vec", "Deque", "Option", "String", "Self", "Some", "None"].contains(&n) {
            return err(span, format!("{n} は最初からある名前なので、使えません"));
        }
        if self.ts.names.insert(n.into(), k).is_some() {
            return err(span, format!("{n} は2回定義されています"));
        }
        Ok(())
    }
    fn con_id(&mut self) -> usize {
        self.ts.cons += 1;
        self.ts.cons
    }
    /// 関数を登録し、番号を返す。
    pub fn add_fn(&mut self, decl: &Func, self_ty: Option<Ty>, body_of: Option<usize>) -> Res<usize> {
        let sig = self.sig(decl, &self_ty)?;
        for (k, t) in sig.0.iter().enumerate() {
            if let Ty::Str | Ty::Slice(_) = t {
                return err_help(decl.params[k].2.span, "大きさの決まらない型です", "& を付けます");
            }
        }
        self.sigs.push(sig);
        self.ts.fns.push(FnInfo { decl: Rc::new(decl.clone()), self_ty, body_of });
        Ok(self.sigs.len() - 1)
    }
    fn sig(&mut self, g: &Func, self_ty: &Option<Ty>) -> Res<(Vec<Ty>, Ty)> {
        let old = std::mem::replace(&mut self.self_ty, self_ty.clone());
        let ps = g.params.iter().map(|p| self.ty(&p.2)).collect::<Res<_>>()?;
        let r = g.ret.as_ref().map_or(Ok(unit()), |t| self.ty(t))?;
        self.self_ty = old;
        if let (true, Some(t)) = (has_mut(&r), &g.ret) {
            return err(t.span, "&mut を返すのは、借用の検査ができる段階5からです");
        }
        Ok((ps, r))
    }

    fn build_trait(&mut self, i: usize, t: &TraitDecl) -> Res<()> {
        let mut out = Trait { consts: t.consts.clone(), ..Trait::default() };
        for g in &t.funcs {
            if out.methods.iter().any(|m| m.0 == g.name) || out.statics.iter().any(|m| m.0 == g.name) {
                return err(g.span, format!("{} は2回定義されています", g.name));
            }
            if g.body.is_some() && mentions_self(g) {
                return err_help(g.span, "Self を受け取ったり返したりする関数には、まだ既定の本体を書けません", "本体を消して、実装する側で書きます");
            }
            let id = self.add_fn(g, Some(Ty::DynT(i)), None)?;
            if is_method(g) {
                self.ts.sels.push(g.name.clone());
                out.methods.push((g.name.clone(), self.ts.sels.len() - 1, id));
            } else {
                if g.body.is_some() {
                    return err(g.span, "self を取らない関数には、まだ既定の本体を書けません");
                }
                out.statics.push((g.name.clone(), id));
            }
        }
        self.ts.traits.push(out);
        Ok(())
    }

    fn build_adt(&mut self, i: usize, t: &TypeDecl, impls: &[&Impl]) -> Res<()> {
        let me = Ty::Adt(i);
        self.self_ty = Some(me.clone());
        let p = self.ts.adts[i].parent;
        if let Some(p) = p {
            let a = &self.ts.adts[p];
            let (fields, vt, statics, consts, traits) = (a.fields.clone(), a.vt.clone(), a.statics.clone(), a.consts.clone(), a.traits.clone());
            let a = &mut self.ts.adts[i];
            (a.fields, a.vt, a.statics, a.consts, a.traits) = (fields, vt, statics, consts, traits);
        }
        // フィールドと値
        let fields = self.fields(&t.fields, i)?;
        for (f, d) in fields.into_iter().zip(&t.fields) {
            if self.ts.adts[i].fields.iter().any(|g| g.name == f.name) {
                return err(d.span, format!("{} は2回定義されています", f.name));
            }
            self.ts.adts[i].fields.push(f);
        }
        let a = &self.ts.adts[i];
        let shape = Shape::Named(a.fields.iter().map(|f| f.name.clone()).collect());
        let con = Rc::new(Con { id: a.con.id, adt: i, name: t.name.clone(), shape });
        self.ts.adts[i].con = con;
        if t.is_enum && t.variants.is_empty() {
            return err(t.span, format!("{} に値がありません", t.name));
        }
        for v in &t.variants {
            if self.ts.adts[i].variants.iter().any(|w| w.con.name == v.name) {
                return err(v.span, format!("{} は2回定義されています", v.name));
            }
            let fields = self.fields(&v.fields, i)?;
            let shape = match (v.named, v.fields.is_empty()) {
                (true, _) => Shape::Named(fields.iter().map(|f| f.name.clone()).collect()),
                (_, true) => Shape::Unit,
                _ => Shape::Tuple,
            };
            let con = Rc::new(Con { id: self.con_id(), adt: i, name: v.name.clone(), shape });
            self.ts.adts[i].variants.push(VariantT { con, fields });
        }
        // trait
        let inherited = self.ts.adts[i].traits.clone();
        let mut new = BTreeSet::new();
        for (n, s) in t.has.iter().chain(impls.iter().map(|m| &m.tr)) {
            let Some(Named::Trait(k)) = self.ts.names.get(n) else { return err(*s, format!("{n} という trait はありません")) };
            if !new.insert(*k) {
                return err(*s, format!("{n} は2回付いています"));
            }
            self.ts.adts[i].traits.insert(*k);
        }
        // 本体の中の関数
        for (k, g) in t.funcs.iter().enumerate() {
            if let Some(h) = t.funcs[..k].iter().find(|h| h.name == g.name) {
                return err_help(g.span, format!("{} は2回定義されています", h.name), "引数の型で呼び分ける書き方は、まだ使えません");
            }
            let id = self.add_fn(g, Some(me.clone()), Some(i))?;
            self.add_method(i, p, g, id)?;
        }
        for c in &t.consts {
            let over = self.ts.adts[i].consts.contains_key(&c.name) || self.ts.adts[i].traits.iter().any(|k| self.ts.traits[*k].consts.iter().any(|d| d.name == c.name));
            if over != c.attrs.override_ {
                return if over { err_help(c.span, format!("{} は、元にある定数と同じ名前です", c.name), "上書きするときは @override を付けます") } else { err(c.span, format!("上書きする元の {} がありません", c.name)) };
            }
            if c.val.is_none() {
                return err(c.span, format!("{} の値がありません", c.name));
            }
            self.ts.adts[i].consts.insert(c.name.clone(), c.clone());
        }
        // 後から足した trait
        for m in impls {
            let Some(&Named::Trait(k)) = self.ts.names.get(&m.tr.0) else { unreachable!() };
            for g in &m.funcs {
                let found = self.ts.traits[k].methods.iter().find(|x| x.0 == g.name).cloned();
                let st = self.ts.traits[k].statics.iter().find(|x| x.0 == g.name).cloned();
                let id = self.add_fn(g, Some(me.clone()), None)?;
                match (found, st) {
                    (Some((_, sel, of)), _) => {
                        self.same_sig(id, of, &me)?;
                        self.ts.adts[i].vt.insert(sel, id);
                    }
                    (_, Some((_, of))) => {
                        self.same_sig(id, of, &me)?;
                        self.ts.adts[i].statics.insert(g.name.clone(), id);
                    }
                    _ => return err(g.span, format!("{} に {} という関数はありません", m.tr.0, g.name)),
                }
            }
            for c in &m.consts {
                if !self.ts.traits[k].consts.iter().any(|d| d.name == c.name) {
                    return err(c.span, format!("{} に {} という定数はありません", m.tr.0, c.name));
                }
                self.ts.adts[i].consts.insert(c.name.clone(), c.clone());
            }
        }
        // 足りないものを、trait の既定の本体で埋める
        for &k in new.difference(&inherited) {
            let tn = &self.inf.traits[k];
            let tr = &self.ts.traits[k];
            let a = &mut self.ts.adts[i];
            for (n, sel, id) in &tr.methods {
                if a.vt.contains_key(sel) {
                    continue;
                }
                if self.ts.fns[*id].decl.body.is_none() {
                    return err_help(t.span, format!("{} に、{tn} の {n} がありません", t.name), format!("@override fn {n}(..) を書きます"));
                }
                a.vt.insert(*sel, *id);
            }
            for (n, _) in &tr.statics {
                if !a.statics.contains_key(n) {
                    return err(t.span, format!("{} に、{tn} の {n} がありません", t.name));
                }
            }
            for c in &tr.consts {
                if !a.consts.contains_key(&c.name) {
                    if c.val.is_none() {
                        return err(t.span, format!("{} に、{tn} の定数 {} がありません", t.name, c.name));
                    }
                    a.consts.insert(c.name.clone(), c.clone());
                }
            }
        }
        // 親から受け継いだ、本体の無い関数
        let own_abstract = t.funcs.iter().any(|g| g.body.is_none());
        if let (Some(n), false) = (self.unwritten(i), t.attrs.sealed || own_abstract) {
            return err_help(t.span, format!("{} に {n} がありません", t.name), format!("親に本体が無いので、@override fn {n}(..) を書きます"));
        }
        self.self_ty = None;
        Ok(())
    }
    fn fields(&mut self, v: &[Field], owner: usize) -> Res<Vec<FieldT>> {
        v.iter()
            .map(|f| {
                let ty = self.ty(&f.ty)?;
                if has_mut(&ty) {
                    return err(f.ty.span, "&mut をフィールドに入れるのは、借用の検査ができる段階5からです");
                }
                if let Ty::Str | Ty::Slice(_) = ty {
                    return err_help(f.ty.span, "大きさの決まらない型です", "& を付けます");
                }
                if has_range(&f.ty) {
                    return err(f.ty.span, "フィールドの範囲は、証明ができる段階3からです");
                }
                Ok(FieldT { name: f.name.clone(), ty, expr: f.ty.clone(), default: f.default.clone(), pri: f.pri, owner })
            })
            .collect()
    }
    /// 本体に書いた関数を、表に入れる。上書きなら、元と同じ番号に入れる。
    fn add_method(&mut self, i: usize, p: Option<usize>, g: &Func, id: usize) -> Res<()> {
        let me = Ty::Adt(i);
        if !is_method(g) {
            // self を取らないものは、親と同じ名前でも別の関数になる
            if g.body.is_none() {
                return err(g.span, format!("{} の本体がありません", g.name));
            }
            let of = self.ts.adts[i].traits.iter().find_map(|k| self.ts.traits[*k].statics.iter().find(|s| s.0 == g.name).map(|s| s.1));
            if of.is_some() != g.attrs.override_ {
                return if of.is_some() { err_help(g.span, format!("{} は trait の関数です", g.name), "@override を付けます") } else { err(g.span, format!("上書きする元の {} がありません", g.name)) };
            }
            if let Some(of) = of {
                self.same_sig(id, of, &me)?;
            }
            self.ts.adts[i].statics.insert(g.name.clone(), id);
            return Ok(());
        }
        // 上書きする相手: 親のメソッドと、付いている trait のメソッド
        let mut to: Vec<(usize, usize)> = vec![];
        if let Some(p) = p {
            to.extend(self.ts.adts[p].vt.iter().filter(|(s, f)| self.ts.sels[**s] == g.name && !self.ts.fns[**f].decl.attrs.pri).map(|(s, f)| (*s, *f)));
        }
        for k in &self.ts.adts[i].traits {
            for (n, s, f) in &self.ts.traits[*k].methods {
                if *n == g.name && !to.iter().any(|x| x.0 == *s) {
                    to.push((*s, *f));
                }
            }
        }
        if to.is_empty() {
            if g.attrs.override_ {
                return err(g.span, format!("上書きする元の {} がありません", g.name));
            }
            self.ts.sels.push(g.name.clone());
            self.ts.adts[i].vt.insert(self.ts.sels.len() - 1, id);
            return Ok(());
        }
        if !g.attrs.override_ {
            return err_help(g.span, format!("{} は、親か trait に同じ名前があります", g.name), "上書きするときは @override を付けます");
        }
        for (sel, of) in to {
            if self.ts.fns[of].decl.attrs.final_ {
                return err(g.span, format!("{} は @final なので、上書きできません", g.name));
            }
            self.same_sig(id, of, &me)?;
            self.ts.adts[i].vt.insert(sel, id);
        }
        Ok(())
    }
    /// 元の関数と、引数と戻り値の型が同じか。
    fn same_sig(&mut self, id: usize, of: usize, me: &Ty) -> Res<()> {
        let of = self.ts.fns[of].decl.clone();
        let mine = self.ts.fns[id].decl.clone();
        // 元が trait でも親でも、`Self` は自分の型に読み替えて比べる
        let want = self.sig(&of, &Some(me.clone()))?;
        if want != self.sigs[id] {
            let show = |c: &Self, (p, r): &(Vec<Ty>, Ty)| format!("({}) -> {}", p.iter().map(|t| c.show(t)).collect::<Vec<_>>().join(", "), c.show(r));
            let msg = format!("{} の型が、元と違います", mine.name);
            return err_help(mine.span, msg, format!("元は {}、こちらは {}", show(self, &want), show(self, &self.sigs[id])));
        }
        Ok(())
    }
    /// 本体の無いまま残っているメソッドの名前。
    fn unwritten(&self, i: usize) -> Option<String> {
        let mut v: Vec<_> = self.ts.adts[i].vt.iter().filter(|(_, f)| self.ts.fns[**f].decl.body.is_none()).map(|(s, _)| *s).collect();
        v.sort();
        v.first().map(|s| self.ts.sels[*s].clone())
    }

    // ---- 型の関係 ----
    pub fn named(&mut self, n: &str, span: Span) -> Res<Option<Ty>> {
        Ok(match self.ts.names.get(n).cloned() {
            Some(Named::Adt(i)) => Some(Ty::Adt(i)),
            Some(Named::Trait(_)) => return err_help(span, format!("{n} は trait なので、そのままでは型になりません"), format!("&dyn {n} のように書きます")),
            Some(Named::Union(t)) => {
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
    pub fn dyn_ty(&mut self, t: &TyExpr) -> Res<Ty> {
        let TyK::Name(n, a) = &t.k else { return err(t.span, "dyn の後には、struct か trait の名前を書きます") };
        match self.ts.names.get(n) {
            Some(Named::Trait(i)) if a.is_empty() => Ok(Ty::DynT(*i)),
            Some(Named::Adt(i)) if a.is_empty() && !self.ts.adts[*i].is_enum => Ok(Ty::Dyn(*i)),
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
                if let (Ty::Adt(a), Ty::Adt(z)) = (c, p)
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
    fn is_child(&self, c: usize, p: usize) -> bool {
        let mut c = Some(c);
        while let Some(i) = c {
            if i == p {
                return true;
            }
            c = self.ts.adts[i].parent;
        }
        false
    }
    /// `got` の値を、そのまま `want` として扱えるか(同じ型のときは false)。
    pub fn sub(&self, got: &Ty, want: &Ty) -> bool {
        match (got, want) {
            (Ty::Adt(c), Ty::Adt(p)) => c != p && self.ts.adts[*p].sealed && self.is_child(*c, *p),
            (Ty::Adt(c) | Ty::Dyn(c), Ty::Dyn(p)) => got != want && self.is_child(*c, *p),
            (Ty::Adt(c) | Ty::Dyn(c), Ty::DynT(t)) => self.ts.adts[*c].traits.contains(t),
            _ => false,
        }
    }
    /// 実際の値が、子かもしれない型か。
    pub fn may_be_child(&self, t: &Ty) -> bool {
        matches!(self.inf.get(t), Ty::Adt(i) if !self.ts.adts[i].kids.is_empty())
    }
    /// union に入れるときの包み。
    fn case(&mut self, t: &Ty) -> Rc<Con> {
        if let Some((_, c)) = self.ts.cases.iter().find(|c| c.0 == *t) {
            return c.clone();
        }
        let c = Rc::new(Con { id: self.con_id(), adt: usize::MAX, name: self.show(t), shape: Shape::Case });
        self.ts.cases.push((t.clone(), c.clone()));
        c
    }
    /// union の型に合わせる。合う型が無ければ `None`
    pub fn into_union(&mut self, r: R, ms: &[Ty], span: Span) -> Res<Result<H, R>> {
        let (R::Val { ty, .. } | R::Pl { ty, .. }) = &r;
        let ty = self.inf.get(ty);
        let lit = matches!(r, R::Val { lit: true, .. });
        if let Ty::Union(v) = &ty {
            // 一部から全体へ。包みは型ごとに同じなので、そのまま使える
            return if v.iter().all(|t| ms.contains(t)) { Ok(Ok(self.raw(r, span)?.0)) } else { Ok(Err(r)) };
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
        Ok(Ok(H::Obj(self.case(&m), vec![(0, h)])))
    }

    // ---- 値を作る ----
    /// 定数や既定値のように、周りの変数が見えない所の式を読む。
    fn outside(&mut self, span: Span, f: impl FnOnce(&mut Self) -> Res<H>) -> Res<H> {
        self.ts.depth += 1;
        if self.ts.depth > 50 {
            return err(span, "定数か既定値が、自分自身を使っています");
        }
        let scopes = std::mem::replace(&mut self.scopes, vec![HashMap::new()]);
        let loops = std::mem::take(&mut self.loops);
        let can_return = std::mem::replace(&mut self.can_return, false);
        let r = f(self);
        (self.scopes, self.loops, self.can_return) = (scopes, loops, can_return);
        self.ts.depth -= 1;
        r
    }
    pub fn use_const(&mut self, c: &Const, span: Span) -> Res<R> {
        let t = self.ty(&c.ty)?;
        let Some(e) = &c.val else { return err(span, format!("{} の値がありません", c.name)) };
        let h = self.outside(span, |s| {
            let h = s.to(e, &t)?;
            s.ranged(&c.ty, h)
        })?;
        Ok(val(h, t))
    }
    fn adt_named(&mut self, n: &str, span: Span) -> Res<usize> {
        let t = if n == "Self" { self.self_ty.clone() } else { self.named(n, span)? };
        match t {
            Some(Ty::Adt(i)) => Ok(i),
            Some(t) => err(span, format!("{} の値は、この書き方では作れません", self.show(&t))),
            None => err(span, format!("{n} という型はありません")),
        }
    }
    /// 求められた型から、enum を取り出す。`.Wolf` 用
    fn wanted_enum(&self, want: Option<&Ty>, name: &str, span: Span) -> Res<usize> {
        let mut t = want.map(|t| self.inf.get(t));
        loop {
            match t {
                Some(Ty::Ref(x) | Ty::Opt(x)) => t = Some(self.inf.get(&x)),
                Some(Ty::Adt(i)) if self.ts.adts[i].is_enum => return Ok(i),
                _ => return err_help(span, format!(".{name} が、どの enum の値かわかりません"), format!("型の名前::{name} と書きます")),
            }
        }
    }
    fn variant(&self, i: usize, name: &str, span: Span) -> Res<usize> {
        match self.ts.adts[i].variants.iter().position(|v| v.con.name == name) {
            Some(k) => Ok(k),
            None => err(span, format!("{} に {name} という値はありません", self.ts.adts[i].name)),
        }
    }
    /// `Length::Meter(1.5)` と `.Meter(1.5)`
    fn variant_value(&mut self, i: usize, name: &str, args: &[Expr], span: Span) -> Res<R> {
        let k = self.variant(i, name, span)?;
        let v = &self.ts.adts[i].variants[k];
        let (con, fields) = (v.con.clone(), v.fields.clone());
        if let Shape::Named(ns) = &con.shape {
            return err_help(span, format!("{name} は {{ }} で作ります"), format!("{name} {{ {} }}", ns.iter().map(|n| format!("{n}: ..")).collect::<Vec<_>>().join(", ")));
        }
        if fields.len() != args.len() {
            return err(span, format!("{name} の中身は {} 個ですが、{} 個渡しています", fields.len(), args.len()));
        }
        let mut hs = vec![];
        for (n, (a, f)) in args.iter().zip(&fields).enumerate() {
            hs.push((n, self.field_value(f, a)?));
        }
        Ok(val(H::Obj(con, hs), Ty::Adt(i)))
    }
    fn field_value(&mut self, f: &FieldT, e: &Expr) -> Res<H> {
        let h = self.to(e, &f.ty)?;
        self.field_len(f, h)
    }
    /// `[u8; 3]` のフィールドなら、長さも調べる
    fn field_len(&mut self, f: &FieldT, h: H) -> Res<H> {
        if has_len(&f.expr) { self.outside(f.expr.span, |s| s.ranged(&f.expr, h)) } else { Ok(h) }
    }
    pub fn dot(&mut self, name: &str, args: &[Expr], span: Span, want: Option<&Ty>) -> Res<R> {
        let i = self.wanted_enum(want, name, span)?;
        self.variant_value(i, name, args, span)
    }
    /// `User { name, age: 20, ..v }`
    pub fn new_value(&mut self, q: Option<&str>, name: &str, inits: &[(String, Span, Expr)], base: Option<&Expr>, span: Span, want: Option<&Ty>) -> Res<R> {
        let (i, con, fields) = match q {
            None => {
                let i = self.adt_named(name, span)?;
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
                (i, a.con.clone(), a.fields.clone())
            }
            Some(q) => {
                let i = if q.is_empty() { self.wanted_enum(want, name, span)? } else { self.adt_named(q, span)? };
                let k = self.variant(i, name, span)?;
                let v = &self.ts.adts[i].variants[k];
                if !matches!(v.con.shape, Shape::Named(_)) {
                    return err(span, format!("{name} に {{ }} は付きません"));
                }
                (i, v.con.clone(), v.fields.clone())
            }
        };
        let (mut out, mut pre, mut done) = (vec![], vec![], vec![false; fields.len()]);
        for (n, s, e) in inits {
            let Some(k) = fields.iter().position(|f| f.name == *n) else { return err(*s, format!("{name} に {n} というフィールドはありません")) };
            if std::mem::replace(&mut done[k], true) {
                return err(*s, format!("{n} を2回書いています"));
            }
            self.can_see(&fields[k], *s)?;
            let h = self.field_value(&fields[k], e)?;
            out.push((k, h));
        }
        if let Some(e) = base {
            let (h, t) = self.val(e, None)?;
            let t = self.inf.get(&t);
            let n = match &t {
                Ty::Adt(p) if q.is_none() && self.is_child(i, *p) => self.ts.adts[*p].fields.len(),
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
            let h = self.outside(span, |s| s.field_value(f, e))?;
            out.push((k, h));
        }
        let h = H::Obj(con, out);
        pre.push(h);
        Ok(val(if pre.len() == 1 { pre.pop().unwrap() } else { H::Block(pre) }, Ty::Adt(i)))
    }
    fn temp(&mut self, ty: Ty, span: Span) -> usize {
        self.id(&ty, span);
        self.vars.push(Var { ty, mutable: true });
        self.vars.len() - 1
    }
    fn sees(&self, f: &FieldT) -> bool {
        !f.pri || self.owner == Some(f.owner)
    }
    fn can_see(&self, f: &FieldT, span: Span) -> Res<()> {
        if self.sees(f) { Ok(()) } else { err(span, format!("{} は pri なので、{} の外からは見えません", f.name, self.ts.adts[f.owner].name)) }
    }

    // ---- フィールドとメソッド ----
    /// `u.name` の番号と型。struct でなければ `None`
    pub fn field(&self, t: &Ty, name: &str, span: Span) -> Res<Option<(usize, Ty)>> {
        let (Ty::Adt(i) | Ty::Dyn(i)) = t else {
            if let Ty::DynT(_) = t {
                return err(span, format!("{} からは、フィールドは見えません", self.show(t)));
            }
            return Ok(None);
        };
        let a = &self.ts.adts[*i];
        if let Some(k) = a.fields.iter().position(|f| f.name == name) {
            self.can_see(&a.fields[k], span)?;
            return Ok(Some((k, a.fields[k].ty.clone())));
        }
        if a.vt.keys().any(|s| self.ts.sels[*s] == name) {
            return err_help(span, format!("{name} はメソッドです"), format!("{name}() と書きます"));
        }
        err(span, format!("{} に {name} というフィールドはありません", a.name))
    }
    pub fn has_methods(t: &Ty) -> bool {
        matches!(t, Ty::Adt(_) | Ty::Dyn(_) | Ty::DynT(_))
    }
    fn find_method(&self, t: &Ty, name: &str, span: Span) -> Res<Target> {
        let none = || err(span, format!("{} に {name} というメソッドはありません", self.show(t)));
        if let Ty::DynT(k) = t {
            return match self.ts.traits[*k].methods.iter().find(|m| m.0 == name) {
                Some((_, s, f)) => Ok(Target::Virt(*s, *f)),
                None => none(),
            };
        }
        let (Ty::Adt(i) | Ty::Dyn(i)) = t else { return none() };
        if let Some((x, n)) = name.split_once("::") {
            // d.Cry::cry() のように、どちらのものかを書いたとき
            return match self.ts.names.get(x) {
                Some(Named::Trait(k)) if self.ts.adts[*i].traits.contains(k) => match self.ts.traits[*k].methods.iter().find(|m| m.0 == n) {
                    Some((_, s, _)) => Ok(Target::Virt(*s, self.ts.adts[*i].vt[s])),
                    None => err(span, format!("{x} に {n} というメソッドはありません")),
                },
                Some(Named::Adt(p)) if self.is_child(*i, *p) => match self.pick(*p, n, span)? {
                    Some((s, _)) => Ok(Target::Virt(s, self.ts.adts[*i].vt[&s])),
                    None => err(span, format!("{x} に {n} というメソッドはありません")),
                },
                _ => err(span, format!("{} は {x} を持っていません", self.show(t))),
            };
        }
        match self.pick(*i, name, span)? {
            Some((s, f)) => Ok(Target::Virt(s, f)),
            None if self.ts.adts[*i].statics.contains_key(name) => err_help(span, format!("{name} は self を取らない関数です"), format!("{}::{name}(..) と書きます", self.ts.adts[*i].name)),
            None => none(),
        }
    }
    /// 名前からメソッドを1つに決める。その型の本体に書いたものが最優先
    fn pick(&self, i: usize, name: &str, span: Span) -> Res<Option<(usize, usize)>> {
        let a = &self.ts.adts[i];
        let mut v: Vec<(usize, usize)> = a.vt.iter().filter(|(s, _)| self.ts.sels[**s] == name).map(|(s, f)| (*s, *f)).collect();
        v.sort();
        // 親の pri は、親の中でだけ見える
        let all = v.clone();
        v.retain(|(_, f)| !self.ts.fns[*f].decl.attrs.pri || self.owner == self.ts.fns[*f].body_of);
        if v.is_empty() && !all.is_empty() {
            return err(span, format!("{name} は pri なので、外からは呼べません"));
        }
        if let Some(x) = v.iter().find(|(_, f)| self.ts.fns[*f].body_of == Some(i)) {
            return Ok(Some(*x));
        }
        if v.len() > 1 && v.iter().any(|x| x.1 != v[0].1) {
            return err_help(span, format!("{name} の候補が2つ以上あります"), format!("x.型かtraitの名前::{name}() と書きます"));
        }
        Ok(v.first().copied())
    }

    pub fn user_method(&mut self, r: R, t: &Ty, name: &str, args: &[Expr], span: Span, want_super: bool) -> Res<R> {
        let target = if want_super {
            let Some(p) = self.owner.and_then(|i| self.ts.adts[i].parent) else { return err(span, "super は、継承した struct のメソッドの中だけで使えます") };
            match self.pick(p, name, span)? {
                Some((_, f)) if self.ts.fns[f].decl.body.is_none() => return err(span, format!("親の {name} には本体がありません")),
                Some((_, f)) => Target::Fixed(f),
                None => return err(span, format!("親に {name} というメソッドはありません")),
            }
        } else {
            self.find_method(t, name, span)?
        };
        let (Target::Virt(_, f) | Target::Fixed(f)) = target;
        if let (Ty::DynT(_), true) = (t, mentions_self(&self.ts.fns[f].decl)) {
            return err(span, format!("{name} は Self を使うので、dyn からは呼べません"));
        }
        let (pre, me) = self.receiver(r, f, name, span)?;
        let mut hs = vec![me];
        hs.extend(self.args(f, 1, args, span)?);
        let h = match target {
            Target::Virt(s, _) => H::Virt(s, hs, span),
            Target::Fixed(f) => H::Call(f, hs, span),
        };
        let ret = self.sigs[f].1.clone();
        Ok(val(if let Some(p) = pre { H::Block(vec![p, h]) } else { h }, ret))
    }
    /// `self` に渡すもの。1つ目は、先に済ませておくこと
    fn receiver(&mut self, r: R, f: usize, name: &str, span: Span) -> Res<(Option<H>, H)> {
        let mode = match &self.ts.fns[f].decl.params[0].2.k {
            TyK::Ref(_, true) => Via::Mut,
            TyK::Ref(_, false) => Via::Shared,
            _ => Via::Own,
        };
        Ok(match (mode, r) {
            (Via::Shared, R::Pl { p, .. }) => (None, H::Read(p)),
            (Via::Mut, R::Pl { p, mutable, name, .. }) => {
                self.need_mut(mutable, &name, span)?;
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
    fn args(&mut self, f: usize, skip: usize, args: &[Expr], span: Span) -> Res<Vec<H>> {
        let ps = self.sigs[f].0[skip..].to_vec();
        if ps.len() != args.len() {
            return err(span, format!("{} の引数は {} 個ですが、{} 個渡しています", self.ts.fns[f].decl.name, ps.len(), args.len()));
        }
        args.iter().zip(&ps).map(|(a, t)| self.to(a, t)).collect()
    }
    /// `User::new(..)`、`Length::Meter(..)`。当てはまらなければ `None`
    pub fn path_call(&mut self, q: &str, f: &str, args: &[Expr], span: Span) -> Res<Option<R>> {
        if q != "Self" && !matches!(self.ts.names.get(q), Some(Named::Adt(_))) {
            return Ok(None);
        }
        let i = self.adt_named(q, span)?;
        if self.ts.adts[i].is_enum && self.ts.adts[i].variants.iter().any(|v| v.con.name == f) {
            return Ok(Some(self.variant_value(i, f, args, span)?));
        }
        let Some(&id) = self.ts.adts[i].statics.get(f) else {
            if self.pick(i, f, span)?.is_some() {
                return err_help(span, format!("{f} はメソッドです"), format!("x.{f}(..) と書きます"));
            }
            return err(span, format!("{}::{f} が見つかりません", self.ts.adts[i].name));
        };
        if self.ts.fns[id].decl.attrs.pri && self.owner != self.ts.fns[id].body_of {
            return err(span, format!("{f} は pri なので、外からは呼べません"));
        }
        let hs = self.args(id, 0, args, span)?;
        Ok(Some(val(H::Call(id, hs, span), self.sigs[id].1.clone())))
    }
    /// `Skill::Divine`、`Session::MAX`
    pub fn path_value(&mut self, q: &str, n: &str, span: Span) -> Res<Option<R>> {
        if q != "Self" && !matches!(self.ts.names.get(q), Some(Named::Adt(_))) {
            return Ok(None);
        }
        let i = self.adt_named(q, span)?;
        if let Some(c) = self.ts.adts[i].consts.get(n).cloned() {
            return Ok(Some(self.use_const(&c, span)?));
        }
        if !self.ts.adts[i].is_enum {
            return err(span, format!("{}::{n} が見つかりません", self.ts.adts[i].name));
        }
        Ok(Some(self.variant_value(i, n, &[], span)?))
    }
    /// 自作の型の演算子。左が自作の型でなければ `None`
    pub fn operator(&mut self, name: &str, tr: &str, r: R, args: &[Expr], span: Span) -> Res<Result<R, R>> {
        let (R::Val { ty, .. } | R::Pl { ty, .. }) = &r;
        let t = self.unref(ty);
        if !Self::has_methods(&t) {
            return Ok(Err(r));
        }
        if let (Ty::Adt(i) | Ty::Dyn(i), Some(Named::Trait(k))) = (&t, self.ts.names.get(tr))
            && !self.ts.adts[*i].traits.contains(k)
        {
            return err_help(span, format!("{} にこの計算はありません", self.show(&t)), format!("has {tr} を付けて、{name} を書きます"));
        }
        Ok(Ok(self.user_method(r, &t, &format!("{tr}::{name}"), args, span, false)?))
    }

    // ---- 変換とパターン ----
    /// `x as Werewolf`、`id as u64`。違う型なら失敗する変換でなければ `None`
    pub fn narrow(&mut self, h: H, from: &Ty, to: &Ty, span: Span) -> Option<H> {
        match from {
            Ty::Union(ms) if ms.contains(to) => Some(H::Case(b(h), self.case(to).id, span)),
            _ => {
                let Ty::Adt(c) = to else { return None };
                self.sub(to, from).then(|| H::Down(b(h), self.family(*c), span, self.show(to)))
            }
        }
    }
    /// この型と子孫の、値の番号。
    fn family(&self, i: usize) -> Vec<usize> {
        let mut v = vec![self.ts.adts[i].con.id];
        for k in &self.ts.adts[i].kids {
            v.extend(self.family(*k));
        }
        v
    }
    /// 型の名前で当てるパターン。
    pub fn ty_pat(&mut self, p: &Pat, te: &TyExpr, inner: &Pat, t: &Ty, refutable: bool, via: Via) -> Res<PatH> {
        let w = self.ty(te)?;
        if w == *t {
            return self.pat_via(inner, t, refutable, via);
        }
        let only = || if refutable { Ok(()) } else { err_help(p.span, "ここには、必ず当てはまるパターンだけを書けます", "分けるときは match、if、let .. else を使います") };
        if let Ty::Union(ms) = t {
            only()?;
            let Some(m) = ms.iter().find(|m| **m == w).or_else(|| ms.iter().find(|m| self.sub(&w, m))).cloned() else {
                return err(te.span, format!("{} の中に {} はありません", self.show(t), self.show(&w)));
            };
            let q = self.ty_pat(p, te, inner, &m, true, via)?;
            return Ok(PatH::Obj(vec![self.case(&m).id], vec![(0, q)]));
        }
        if let (Ty::Adt(c), true) = (&w, self.sub(&w, t)) {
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
            let i = self.adt_named(name, p.span)?;
            let w = Ty::Adt(i);
            if let Ty::Union(ms) = t {
                let Some(m) = ms.iter().find(|m| **m == w || self.sub(&w, m)).cloned() else {
                    return err(p.span, format!("{} の中に {name} はありません", self.show(t)));
                };
                let q = self.con_pat(p, q, name, args, &m, refutable, via)?;
                return Ok(PatH::Obj(vec![self.case(&m).id], vec![(0, q)]));
            }
            if w != *t && !self.sub(&w, t) {
                return err(p.span, format!("{} の値が {name} になることはありません", self.show(t)));
            }
            if w != *t && !refutable {
                return err(p.span, "ここには、必ず当てはまるパターンだけを書けます");
            }
            let fields = self.ts.adts[i].fields.clone();
            let ps = self.field_pats(p, name, args, &fields, refutable, via)?;
            return Ok(PatH::Obj(self.family(i), ps));
        }
        let Ty::Adt(i) = t else { return err(p.span, format!("{name} で受けていますが、値は {} です", self.show(t))) };
        if let Some(q) = q
            && self.adt_named(q, p.span)? != *i
        {
            return err(p.span, format!("{q}::{name} で受けていますが、値は {} です", self.show(t)));
        }
        let k = self.variant(*i, name, p.span)?;
        if !refutable && self.ts.adts[*i].variants.len() > 1 {
            return err_help(p.span, "ここには、必ず当てはまるパターンだけを書けます", "分けるときは match、if、let .. else を使います");
        }
        let (id, fields) = (self.ts.adts[*i].variants[k].con.id, self.ts.adts[*i].variants[k].fields.clone());
        let ps = self.field_pats(p, name, args, &fields, refutable, via)?;
        Ok(PatH::Obj(vec![id], ps))
    }
    fn field_pats(&mut self, p: &Pat, name: &str, args: &PArgs, fields: &[FieldT], refutable: bool, via: Via) -> Res<Vec<(usize, PatH)>> {
        let named = fields.first().is_some_and(|f| !f.name.starts_with(|c: char| c.is_ascii_digit()));
        match args {
            PArgs::Unit if fields.is_empty() => Ok(vec![]),
            PArgs::Unit => err_help(p.span, format!("{name} には中身があります"), if named { format!("{name} {{ .. }} と書くと、中身を見ずに受けられます") } else { format!("{name}(_) のように受けます") }),
            PArgs::Tup(v) => {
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

    /// 必ず当てはまるパターンか。
    fn always(&mut self, p: &Pat, t: &Ty) -> bool {
        match (&p.k, t) {
            (P::Wild | P::Bind(..), _) => true,
            (P::Tup(v), Ty::Tup(ts)) => v.iter().zip(ts).all(|(p, t)| {
                let t = self.unref(t);
                self.always(p, &t)
            }),
            (P::Or(v), t) => v.iter().any(|p| self.always(p, t)),
            (P::Ty(te, _), t) => self.ty(te).is_ok_and(|w| w == *t || self.sub(t, &w)),
            (P::Con(Some(q), n, a), Ty::Adt(i)) if q.is_empty() => {
                let Ok(j) = self.adt_named(n, p.span) else { return false };
                self.is_child(*i, j) && self.all_args(a, &self.ts.adts[j].fields.clone())
            }
            (P::Con(_, n, a), Ty::Adt(i)) if self.ts.adts[*i].variants.len() == 1 => {
                let v = &self.ts.adts[*i].variants[0];
                v.con.name == *n && self.all_args(a, &self.ts.adts[*i].variants[0].fields.clone())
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
    /// 受けきれていない場合があれば、その例を返す。
    pub fn missing(&mut self, t: &Ty, ps: &[&Pat]) -> Option<String> {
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
        match &t {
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
            Ty::Adt(i) if self.ts.adts[*i].is_enum => {
                for k in 0..self.ts.adts[*i].variants.len() {
                    let v = &self.ts.adts[*i].variants[k];
                    let (n, fields) = (v.con.name.clone(), v.fields.clone());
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
            Ty::Adt(i) if self.ts.adts[*i].sealed => self.ts.adts[*i].kids.clone().into_iter().find_map(|k| self.missing(&Ty::Adt(k), &flat).map(|m| if m == "残り" { self.ts.adts[k].name.clone() } else { m })),
            Ty::Union(ms) => ms.iter().find_map(|m| self.missing(m, &flat).map(|x| if x == "残り" { self.show(m) } else { x })),
            _ => Some("残り".into()),
        }
    }
}

fn is_method(g: &Func) -> bool {
    g.params.first().is_some_and(|p| p.0 == "self")
}
/// `self` 以外の所で `Self` を使うか。
fn mentions_self(g: &Func) -> bool {
    fn has(t: &TyExpr) -> bool {
        match &t.k {
            TyK::Name(n, v) => n == "Self" || v.iter().any(has),
            TyK::Tup(v) | TyK::Union(v) => v.iter().any(has),
            TyK::Arr(t, _) | TyK::Ref(t, _) | TyK::Minus(t, _) | TyK::Dyn(t) => has(t),
            TyK::Ranged(..) => false,
        }
    }
    let skip = is_method(g) as usize;
    g.params[skip..].iter().any(|p| has(&p.2)) || g.ret.as_ref().is_some_and(has)
}
