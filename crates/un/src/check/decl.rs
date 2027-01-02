//! 型の宣言を読む。struct、enum、union、trait、継承。
//!
//! メソッドの呼び分けは、名前ではなく「メソッドの番号」で行う。
//! 番号は、最初に宣言した型か trait ごとに別なので、`Animal::cry` と `Cry::cry` は混ざらない。

use super::*;
use std::collections::BTreeSet;

/// 最初からある trait。同じ名前で書けば、そちらが使われる。
/// `Ord` の `cmp` は、書かなければフィールドの順に比べる。`Show` は、書かなければ `名前 { .. }` の形になる。
pub const PRELUDE: &str = "
trait Add { fn add(&self, o: &Self) -> Self; }
trait Sub { fn sub(&self, o: &Self) -> Self; }
trait Mul { fn mul(&self, o: &Self) -> Self; }
trait Div { fn div(&self, o: &Self) -> Self; }
trait Rem { fn rem(&self, o: &Self) -> Self; }
trait Neg { fn neg(&self) -> Self; }
trait Not { fn not(&self) -> Self; }
trait Concat { fn concat(&self, o: &Self) -> Self; }
trait BitAnd { fn bit_and(&self, o: &Self) -> Self; }
trait BitOr { fn bit_or(&self, o: &Self) -> Self; }
trait BitXor { fn bit_xor(&self, o: &Self) -> Self; }
trait Shl { fn shl(&self, n: u32) -> Self; }
trait Shr { fn shr(&self, n: u32) -> Self; }
trait WrapAdd { fn wrap_add(&self, o: &Self) -> Self; }
trait WrapSub { fn wrap_sub(&self, o: &Self) -> Self; }
trait WrapMul { fn wrap_mul(&self, o: &Self) -> Self; }
trait SatAdd { fn sat_add(&self, o: &Self) -> Self; }
trait SatSub { fn sat_sub(&self, o: &Self) -> Self; }
trait SatMul { fn sat_mul(&self, o: &Self) -> Self; }
trait Ord { fn cmp(&self, o: &Self) -> Ordering; }
trait Show { fn show(&self) -> String; }
trait Hash { }
trait Index<I, T> { fn index(&self, i: I) -> &T; }
trait IndexSet<I, T> { fn index_set(&mut self, i: I, x: T); }
trait Iter<T> { fn next(&mut self) -> Option<T>; }
trait FromList<T> { fn from_list(v: Vec<T>) -> Self; }
trait FromPairs<K, V> { fn from_pairs(v: Vec<(K, V)>) -> Self; }
trait From<T> { fn from(x: T) -> Self; }
trait Read { fn read() -> Self; }
trait Unwrap<T> { fn unwrap(self) -> T; }
enum Result<T, E> { Ok(T), Err(E) }
error InputError { message: String }
error ParseError { message: String }
enum Ordering { Less, Equal, Greater }
";

#[derive(Default)]
pub struct Types {
    pub adts: Vec<Adt>,
    pub traits: Vec<Trait>,
    /// trait の宣言と、型の引数を入れて作った trait の番号
    trait_decls: Vec<Rc<TraitDecl>>,
    pub trait_ids: HashMap<(usize, Vec<Ty>), usize>,
    /// 型の引数を決める前の trait の番号
    pub bases: Vec<usize>,
    pub names: HashMap<String, Named>,
    /// メソッドの番号から、名前
    pub sels: Vec<String>,
    /// 関数の番号から、宣言と持ち主
    pub fns: Vec<FnInfo>,
    pub consts: HashMap<String, Const>,
    /// union に入る型の包み。型ごとに1つ
    pub cases: Vec<(Ty, usize)>,
    pub cons: usize,
    /// error の子。`fails DbError` は trait の宣言にも書けるので、ほかの親子より先に調べる
    pub error_kids: Vec<Vec<usize>>,
    pub error_parent: Vec<Option<usize>>,
    /// error の番号から、大事かどうか。宣言の `@critical` と、`@file critical(..)` など
    pub crits: HashMap<usize, bool>,
    /// 最初からある trait の数。番号はここまで
    pub prelude: usize,
    /// 定数や既定値を展開している深さ
    pub depth: usize,
}

#[derive(Clone)]
pub enum Named {
    Adt(usize),
    Trait(usize),
    Union(TyExpr),
}

/// 型の引数1つ。`num` は `const n: usize` の型
#[derive(Clone)]
pub struct Tp {
    pub name: String,
    pub num: Option<Ty>,
}
/// 型の引数に付けた条件。
#[derive(Clone, Default)]
pub struct Bound {
    /// `T: Animal`
    pub sup: Option<Ty>,
    /// `T: i64 | f64`
    pub one_of: Vec<Ty>,
    pub has: Vec<usize>,
}

#[derive(Clone)]
pub struct FnInfo {
    pub decl: Rc<Func>,
    /// 本体の中の `Self`
    pub self_ty: Option<Ty>,
    /// どの型の関数か
    pub owner: Option<usize>,
    /// struct や enum の `{ }` の中に書いたものなら、その型
    pub body_of: Option<usize>,
    /// 持ち主の型の引数が先で、関数自身のものが後
    pub tps: Rc<Vec<Tp>>,
    pub bounds: Rc<Vec<Bound>>,
    /// 関数自身の、型の引数の数
    pub own: usize,
    /// 先頭の型の引数のうち、もう決まっているもの。`From<Celsius>` の関数なら Celsius
    pub fixed: Vec<Ty>,
    /// `fails` に書いた、起きてよいエラー
    pub fails: Option<BTreeSet<usize>>,
}

#[derive(Default, Clone)]
pub struct Trait {
    /// 名前、番号、宣言(既定の本体があればそれを使う)
    pub methods: Vec<(String, usize, usize)>,
    pub statics: Vec<(String, usize)>,
    pub consts: Vec<Const>,
}

/// 型の中のフィールドや親は、自分の型の引数 (`Ty::Param`) を使って持っている。
pub struct Adt {
    pub name: String,
    pub tps: Rc<Vec<Tp>>,
    pub bounds: Rc<Vec<Bound>>,
    pub sealed: bool,
    pub is_enum: bool,
    pub is_error: bool,
    pub parent: Option<(usize, Vec<Ty>)>,
    pub kids: Vec<usize>,
    /// 親のものが先
    pub fields: Vec<FieldT>,
    pub variants: Vec<VariantT>,
    /// 値の番号。型の引数が違っても同じ
    pub con: usize,
    pub vt: HashMap<usize, usize>,
    pub statics: HashMap<String, Vec<usize>>,
    /// `@implicit` の付いた変換の関数
    pub implicit: Vec<usize>,
    /// 値と、宣言した型
    pub consts: HashMap<String, (Const, usize)>,
    pub traits: BTreeSet<usize>,
}

#[derive(Clone)]
pub struct FieldT {
    pub name: String,
    pub ty: Ty,
    pub expr: TyExpr,
    pub default: Option<Expr>,
    pub pri: bool,
    pub owner: usize,
}

pub struct VariantT {
    pub name: String,
    pub con: usize,
    pub named: bool,
    pub fields: Vec<FieldT>,
}

impl Checker {
    pub fn declare_types(&mut self, f: &File) -> Res<()> {
        let prelude = crate::parse::parse(PRELUDE).expect("PRELUDE");
        let mine: Vec<&str> = f.traits.iter().map(|t| t.name.as_str()).collect();
        let mut traits: Vec<TraitDecl> = prelude.traits.into_iter().filter(|t| !mine.contains(&t.name.as_str())).collect();
        // 演算子などが呼ぶ関数は、失敗できない
        traits.iter_mut().flat_map(|t| &mut t.funcs).for_each(|g| g.attrs.open = !["read", "unwrap"].contains(&g.name.as_str()));
        // 同じ名前の型を自分で書いたときは、名前を変えて残してある
        if f.types[super::fail::ORDER].name != "Ordering"
            && let Some(t) = traits.iter_mut().find(|t| t.name == "Ord").and_then(|t| t.funcs[0].ret.as_mut())
        {
            t.k = TyK::Name(" Ordering".into(), vec![]);
        }
        self.ts.prelude = traits.len();
        traits.extend(f.traits.iter().cloned());

        for (i, t) in traits.iter().enumerate() {
            self.name_type(&t.name, t.span, Named::Trait(i))?;
            self.inf.traits.push(t.name.clone());
        }
        for (i, t) in f.types.iter().enumerate() {
            self.name_type(&t.name, t.span, Named::Adt(i))?;
            self.inf.names.push(t.name.clone());
            self.inf.copy_adt.push(t.is_enum && t.variants.iter().all(|v| v.fields.is_empty()));
            let con = self.con_id();
            self.ts.adts.push(Adt {
                name: t.name.clone(),
                // 条件を読む前に、数だけは決めておく
                tps: Rc::new(t.tps.iter().map(|t| Tp { name: t.name.clone(), num: t.num.as_ref().map(|_| USIZE) }).collect()),
                bounds: Rc::default(),
                sealed: t.attrs.sealed,
                is_enum: t.is_enum,
                is_error: t.is_error,
                parent: None,
                kids: vec![],
                fields: vec![],
                variants: vec![],
                con,
                vt: HashMap::new(),
                statics: HashMap::new(),
                implicit: vec![],
                consts: HashMap::new(),
                traits: BTreeSet::new(),
            });
        }
        self.ts.error_kids = vec![vec![]; f.types.len()];
        self.ts.error_parent = vec![None; f.types.len()];
        for (i, t) in f.types.iter().enumerate().filter(|t| t.1.is_error) {
            if let Some(TyExpr { k: TyK::Name(n, _), .. }) = &t.parent
                && let Some(Named::Adt(p)) = self.ts.names.get(n)
                && f.types[*p].is_error
            {
                self.ts.error_kids[*p].push(i);
                self.ts.error_parent[i] = Some(*p);
            }
            if t.attrs.critical {
                self.ts.crits.insert(i, true);
            }
        }
        // このファイルでの受け取り方。ほかのパッケージから来るものを変えるのは、パッケージを作るときに
        for (c, n, s) in &f.marks {
            let Some(Named::Adt(i)) = self.ts.names.get(n).filter(|t| matches!(t, Named::Adt(i) if f.types[*i].is_error)) else {
                return err(*s, format!("{n} という error はありません"));
            };
            self.ts.crits.insert(*i, *c);
            self.marks.push((*i, *s));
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
        for (i, t) in traits.iter().enumerate() {
            if t.tps.is_empty() {
                self.build_trait(i, t)?;
            } else {
                // 型の引数が決まるまでは、中身を作れない
                self.ts.traits.push(Trait::default());
            }
            self.ts.trait_decls.push(Rc::new(t.clone()));
            self.ts.bases.push(i);
        }
        let made = conversions(f)?;
        for (i, t) in f.types.iter().enumerate() {
            let mark = self.ins.needs.len();
            let (tps, bounds) = self.tparams(&t.tps, &[], &[])?;
            for n in &mut self.ins.needs[mark..] {
                n.env = (tps.clone(), bounds.clone());
            }
            self.ts.adts[i].tps = tps;
            self.ts.adts[i].bounds = bounds;
        }
        // 親が先に並ぶ順番を決める。型の中身を読む前に、親子だけをつないでおく
        for (i, t) in f.types.iter().enumerate() {
            let Some(p) = &t.parent else { continue };
            self.enter_adt(i);
            let (TyK::Name(n, _), s) = (&p.k, p.span) else { return err(p.span, "継承元には、struct の名前を書きます") };
            match self.ts.names.get(n) {
                Some(Named::Adt(q)) if !f.types[*q].is_enum => {}
                Some(Named::Trait(_)) => return err_help(s, format!("{n} は trait なので、継承できません"), format!("has {n} と書きます")),
                _ => return err(s, format!("{n} という struct はありません")),
            }
            let Ty::Adt(q, a) = self.ty(p)? else { unreachable!() };
            if t.is_error != f.types[q].is_error {
                return err(s, if t.is_error { format!("{n} は error ではないので、error の親にはできません") } else { format!("{n} は error なので、子も error と書きます") });
            }
            if f.types[q].attrs.final_ {
                return err(s, format!("{n} は @final なので、継承できません"));
            }
            self.ts.adts[i].parent = Some((q, a.to_vec()));
            self.ts.adts[q].kids.push(i);
        }
        let mut order = vec![];
        for (i, t) in f.types.iter().enumerate() {
            let (mut chain, mut j) = (vec![], Some(i));
            while let Some(k) = j.filter(|k| !order.contains(k)) {
                if chain.contains(&k) {
                    return err(t.span, format!("{} の継承が輪になっています", t.name));
                }
                chain.push(k);
                j = self.ts.adts[k].parent.as_ref().map(|p| p.0);
            }
            order.extend(chain.into_iter().rev());
        }
        self.leave();
        for im in &f.impls {
            if im.tr.0.is_empty() {
                continue;
            }
            if !matches!(self.ts.names.get(&im.tr.0), Some(Named::Trait(_))) {
                return err(im.tr.1, format!("{} という trait はありません", im.tr.0));
            }
            let Some(Named::Adt(i)) = self.ts.names.get(&im.target.0) else {
                continue;
            };
            let same = im.target.2.len() == im.tps.len() && im.target.2.iter().zip(&im.tps).all(|(a, t)| matches!(&a.k, TyK::Name(n, v) if *n == t.name && v.is_empty()));
            if !same || im.tps.len() != self.ts.adts[*i].tps.len() {
                let n = &im.target.0;
                return err_help(im.target.1, "型の引数は、そのまま並べます", format!("impl<T> {} for {n}<T> のように書きます", im.tr.0));
            }
            if let Some(t) = im.tps.iter().find(|t| t.sup.is_some() || !t.has.is_empty()) {
                return err(t.span, "条件を付けた impl は、まだ書けません");
            }
        }
        for i in order {
            let impls: Vec<&Impl> = f.impls.iter().chain(&made).filter(|m| m.target.0 == f.types[i].name).collect();
            self.build_adt(i, &f.types[i], &impls)?;
        }
        for im in &f.impls {
            if !matches!(self.ts.names.get(&im.target.0), Some(Named::Adt(_))) {
                self.add_prim(im)?;
                self.leave();
            }
        }
        // `has Ord` の型は、フィールドも全部比べられないといけない
        if let Some(&Named::Trait(ord)) = self.ts.names.get("Ord") {
            for (i, t) in f.types.iter().enumerate().filter(|(i, _)| self.ts.adts[*i].traits.contains(&ord) && !self.own_order(*i)).collect::<Vec<_>>() {
                self.enter_adt(i);
                let a = &self.ts.adts[i];
                let all: Vec<FieldT> = a.fields.iter().chain(a.variants.iter().flat_map(|v| &v.fields)).cloned().collect();
                if let Some(f) = all.iter().find(|f| !self.has_trait(&f.ty, ord)) {
                    return err(t.span, format!("{} の {} は大小を比べられないので、{} に Ord は付けられません", t.name, f.name, t.name));
                }
            }
        }
        self.leave();
        self.check_needs()
    }

    /// 型の引数と条件を読む。持ち主の分が前に付く。
    pub fn tparams(&mut self, v: &[TParam], tps: &[Tp], bounds: &[Bound]) -> Res<(Rc<Vec<Tp>>, Rc<Vec<Bound>>)> {
        let mut out = tps.to_vec();
        for t in v {
            if tps.iter().any(|o| o.name == t.name) {
                return err(t.span, format!("{} は、外側の型の引数と同じ名前です", t.name));
            }
            let num = t.num.as_ref().map(|n| self.ty(n)).transpose()?;
            if num.as_ref().is_some_and(|t| !matches!(t, Ty::Int(_))) {
                return err(t.span, "const の引数に使えるのは、今は整数だけです");
            }
            out.push(Tp { name: t.name.clone(), num });
        }
        let out = Rc::new(out);
        let args = (0..out.len()).map(Ty::Param).collect();
        let old = self.set_env(out.clone(), args);
        let mut bs = bounds.to_vec();
        for t in v {
            let mut b = Bound::default();
            match t.sup.as_ref().map(|s| self.ty(s).map(|t| (t, s.span))).transpose()? {
                None => {}
                Some((Ty::Union(v), _)) => b.one_of = v.to_vec(),
                Some((t @ Ty::Adt(i, _), _)) if !self.ts.adts[i].is_enum => b.sup = Some(t),
                Some((t, s)) => return err_help(s, format!("{} は、型の条件に使えません", self.show(&t)), "struct の名前か、i64 | f64 のような並びを書きます"),
            }
            for r in &t.has {
                b.has.push(self.trait_ref(r, false)?);
            }
            bs.push(b);
        }
        self.restore_env(old);
        Ok((out, Rc::new(bs)))
    }
    /// `Show` や `From<Celsius>` の番号。型の引数があれば、その型のための trait を作る
    /// `own` なら、`struct Stack<T> has Index<usize, T>` のように、その型の引数も使える
    pub fn trait_ref(&mut self, (n, span, args): &TraitRef, own: bool) -> Res<usize> {
        let Some(&Named::Trait(k)) = self.ts.names.get(n) else { return err(*span, format!("{n} という trait はありません")) };
        let d = self.ts.trait_decls[k].clone();
        if d.tps.len() != args.len() {
            return err(*span, format!("{n} の型の引数は {} 個ですが、{} 個書いています", d.tps.len(), args.len()));
        }
        if args.is_empty() {
            return Ok(k);
        }
        let args = args.iter().map(|t| self.ty(t)).collect::<Res<Vec<_>>>()?;
        if args.iter().any(|t| t.any(&|t| matches!(t, Ty::Var(_)) || (!own && matches!(t, Ty::Param(_))))) {
            return err(*span, format!("{n} の型の引数には、まだ決まった型しか書けません"));
        }
        if let Some(i) = self.ts.trait_ids.get(&(k, args.clone())) {
            return Ok(*i);
        }
        let i = self.ts.traits.len();
        self.ts.trait_ids.insert((k, args.clone()), i);
        let show = args.iter().map(|t| self.show(t)).collect::<Vec<_>>().join(", ");
        self.inf.traits.push(format!("{n}<{show}>"));
        let tps = Rc::new(d.tps.iter().map(|t| Tp { name: t.name.clone(), num: t.num.as_ref().map(|_| USIZE) }).collect::<Vec<_>>());
        let bounds = std::mem::replace(&mut self.bounds, Rc::new(vec![Bound::default(); tps.len()]));
        let old = self.set_env(tps, args.clone());
        let fixed = std::mem::replace(&mut self.fixed, args);
        let r = self.build_trait(i, &d);
        self.fixed = fixed;
        self.restore_env(old);
        self.bounds = bounds;
        self.ts.trait_decls.push(d);
        self.ts.bases.push(k);
        r?;
        Ok(i)
    }
    pub fn set_env(&mut self, tps: Rc<Vec<Tp>>, args: Vec<Ty>) -> (Rc<Vec<Tp>>, Vec<Ty>) {
        (std::mem::replace(&mut self.tps, tps), std::mem::replace(&mut self.targs, args))
    }
    pub fn restore_env(&mut self, old: (Rc<Vec<Tp>>, Vec<Ty>)) {
        (self.tps, self.targs) = old;
    }
    /// 最初からある `Ord` と `Show` の関数の番号。同じ名前の trait を自分で書いたときは無い
    pub fn sel_of(&self, n: &str) -> Option<usize> {
        let Some(&Named::Trait(k)) = self.ts.names.get(n) else { return None };
        (k < self.ts.prelude).then(|| self.ts.traits[k].methods[0].1)
    }
    /// 比べ方を自分で書いた型か
    pub fn own_order(&self, i: usize) -> bool {
        self.sel_of("Ord").is_some_and(|s| self.ts.adts[i].vt.contains_key(&s))
    }
    /// `t` に、`n` という名前の trait が付いているか。型の引数は問わない
    pub fn has_base(&self, t: &Ty, n: &str) -> bool {
        let Some(&Named::Trait(k)) = self.ts.names.get(n) else { return false };
        let is = |j: &usize| self.ts.bases[*j] == k;
        match self.inf.get(t) {
            Ty::Adt(i, _) | Ty::Dyn(i, _) => self.ts.adts[i].traits.iter().any(is),
            Ty::DynT(j) => is(&j),
            Ty::Param(p) => self.bounds[p].has.iter().any(is),
            _ => false,
        }
    }
    /// 型の引数を使って付けた trait も含めて、`k` が付いているか
    pub fn has_given(&self, t: &Ty, k: usize) -> bool {
        let (Ty::Adt(i, a), Some((base, want))) = (self.inf.full(t), self.ts.trait_ids.iter().find(|x| *x.1 == k).map(|x| x.0)) else { return false };
        let mut up = Some(i);
        while let Some(o) = up {
            let args = self.lift(i, &a, o).unwrap_or_default();
            let up_has = |j: &usize| self.ts.adts[o].parent.as_ref().is_some_and(|p| self.ts.adts[p.0].traits.contains(j));
            if self.ts.trait_ids.iter().any(|((b, v), j)| b == base && self.ts.adts[o].traits.contains(j) && !up_has(j) && v.iter().map(|t| t.subst(&args)).eq(want.iter().cloned())) {
                return true;
            }
            up = self.ts.adts[o].parent.as_ref().map(|p| p.0);
        }
        false
    }
    /// この型の宣言の中にいることにする。
    fn enter_adt(&mut self, i: usize) {
        let a = &self.ts.adts[i];
        self.tps = a.tps.clone();
        self.bounds = a.bounds.clone();
        self.targs = (0..self.tps.len()).map(Ty::Param).collect();
        self.inf.params = self.tps.iter().map(|t| t.name.clone()).collect();
        self.self_ty = Some(Ty::Adt(i, Rc::new(self.targs.clone())));
    }
    fn leave(&mut self) {
        (self.tps, self.bounds, self.targs, self.self_ty) = (Rc::default(), Rc::default(), vec![], None);
    }
    fn name_type(&mut self, n: &str, span: Span, k: Named) -> Res<()> {
        if !n.trim_start().starts_with(char::is_uppercase) {
            return err(span, format!("型の名前は大文字で始めます: {n}"));
        }
        if ["Vec", "Deque", "Map", "Set", "Option", "String", "Self", "Some", "None"].contains(&n) {
            return err(span, format!("{n} は最初からある名前なので、使えません"));
        }
        if self.ts.names.insert(n.into(), k).is_some() {
            return err(span, format!("{n} は2回定義されています"));
        }
        Ok(())
    }
    pub fn con_id(&mut self) -> usize {
        self.ts.cons += 1;
        self.ts.cons
    }
    /// 関数を登録し、番号を返す。型の引数は、今の持ち主の分の後に並べる。
    pub fn add_fn(&mut self, decl: &Func, self_ty: Option<Ty>, owner: Option<usize>, body: bool) -> Res<usize> {
        let mark = self.ins.needs.len();
        let (tps, bounds) = self.tparams(&decl.tps, &self.tps.clone(), &self.bounds.clone())?;
        let mut args: Vec<Ty> = (0..tps.len()).map(Ty::Param).collect();
        args[..self.fixed.len()].clone_from_slice(&self.fixed);
        let old = self.set_env(tps.clone(), args);
        let sig = self.sig(decl, &self_ty)?;
        let fails = decl.fails.as_ref().map(|e| self.fails_ty(e)).transpose()?;
        self.restore_env(old);
        for (k, t) in sig.0.iter().enumerate() {
            if let Ty::Str | Ty::Slice(_) = t {
                return err_help(decl.params[k].2.span, "大きさの決まらない型です", "& を付けます");
            }
        }
        // 引数の型の条件は、この関数の型の引数と条件の下で確かめる
        for n in &mut self.ins.needs[mark..] {
            n.env = (tps.clone(), bounds.clone());
        }
        self.sigs.push(sig);
        self.ts.fns.push(FnInfo { decl: Rc::new(decl.clone()), self_ty, owner, body_of: owner.filter(|_| body), tps, bounds, own: decl.tps.len(), fixed: self.fixed.clone(), fails });
        let id = self.sigs.len() - 1;
        // fn send { .. } の中で、引数の型が同じものは選びようがない
        if (id - decl.alt.unwrap_or(0)..id).any(|o| self.sigs[o].0 == self.sigs[id].0) {
            return err_help(decl.span, format!("{} に、引数の型が同じものが2つあります", decl.name), "戻り値の型だけが違うものは選べません");
        }
        Ok(id)
    }
    pub fn sig(&mut self, g: &Func, self_ty: &Option<Ty>) -> Res<(Vec<Ty>, Ty)> {
        let old = std::mem::replace(&mut self.self_ty, self_ty.clone());
        let shut = std::mem::replace(&mut self.shut, g.attrs.open);
        let mut ps = g.params.iter().map(|p| self.ty(&p.2)).collect::<Res<Vec<_>>>()?;
        for (k, t) in ps.iter_mut().enumerate() {
            // 引数で受け取った関数のエラーは、呼ぶ所でわかる
            if let Ty::Fn(.., e) = t
                && e.0.contains(&ANY)
            {
                *e = Fx::new([of_arg(k)]);
            }
        }
        let r = g.ret.as_ref().map_or(Ok(unit()), |t| self.ty(t))?;
        (self.self_ty, self.shut) = (old, shut);
        if let (true, Some(t)) = (has_mut(&r), &g.ret) {
            return err(t.span, "&mut を返すのは、借用の検査ができる段階5からです");
        }
        Ok((ps, r))
    }

    fn build_trait(&mut self, i: usize, t: &TraitDecl) -> Res<()> {
        let mut out = Trait { consts: t.consts.clone(), ..Trait::default() };
        for g in &t.funcs {
            if !matches!(g.alt, Some(k) if k > 0) && (out.methods.iter().any(|m| m.0 == g.name) || out.statics.iter().any(|m| m.0 == g.name)) {
                return err(g.span, format!("{} は2回定義されています", g.name));
            }
            if g.body.is_some() && mentions_self(g) {
                return err_help(g.span, "Self を受け取ったり返したりする関数には、まだ既定の本体を書けません", "本体を消して、実装する側で書きます");
            }
            let id = self.add_fn(g, Some(Ty::DynT(i)), None, false)?;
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
        // 中で別の trait を作ることがあるので、番号を見て入れる
        while self.ts.traits.len() <= i {
            self.ts.traits.push(Trait::default());
        }
        self.ts.traits[i] = out;
        Ok(())
    }

    fn build_adt(&mut self, i: usize, t: &TypeDecl, impls: &[&Impl]) -> Res<()> {
        self.enter_adt(i);
        let me = self.self_ty.clone().unwrap();
        let parent = self.ts.adts[i].parent.clone();
        if let Some((p, pa)) = &parent {
            let a = &self.ts.adts[*p];
            let fields = a.fields.iter().map(|f| FieldT { ty: f.ty.subst(pa), ..f.clone() }).collect();
            let (vt, statics, consts, traits) = (a.vt.clone(), a.statics.clone(), a.consts.clone(), a.traits.clone());
            let a = &mut self.ts.adts[i];
            (a.fields, a.vt, a.statics, a.consts, a.traits) = (fields, vt, statics, consts, traits);
        }
        // フィールドと値
        let fields = self.fields(&t.fields, i, false)?;
        for (f, d) in fields.into_iter().zip(&t.fields) {
            if self.ts.adts[i].fields.iter().any(|g| g.name == f.name) {
                return err(d.span, format!("{} は2回定義されています", f.name));
            }
            self.ts.adts[i].fields.push(f);
        }
        if t.is_enum && t.variants.is_empty() {
            return err(t.span, format!("{} に値がありません", t.name));
        }
        for v in &t.variants {
            if self.ts.adts[i].variants.iter().any(|w| w.name == v.name) {
                return err(v.span, format!("{} は2回定義されています", v.name));
            }
            let fields = self.fields(&v.fields, i, t.attrs.open)?;
            let con = self.con_id();
            self.ts.adts[i].variants.push(VariantT { name: v.name.clone(), con, named: v.named, fields });
        }
        // trait
        let inherited = self.ts.adts[i].traits.clone();
        let mut new = BTreeSet::new();
        let mut impl_ids = vec![];
        for (n, r) in t.has.iter().chain(impls.iter().map(|m| &m.tr)).enumerate() {
            let k = self.trait_ref(r, true)?;
            if !new.insert(k) {
                return err(r.1, format!("{} は2回付いています", self.inf.traits[k]));
            }
            self.ts.adts[i].traits.insert(k);
            if n >= t.has.len() {
                impl_ids.push(k);
            }
        }
        // 本体の中の関数
        for (k, g) in t.funcs.iter().enumerate() {
            if let (Some(h), false) = (t.funcs[..k].iter().find(|h| h.name == g.name), matches!(g.alt, Some(k) if k > 0)) {
                return err_help(g.span, format!("{} は2回定義されています", h.name), format!("引数の型で呼び分けるなら、fn {} {{ (..) {{ .. }} (..) {{ .. }} }} とまとめます", h.name));
            }
            let id = self.add_fn(g, Some(me.clone()), Some(i), true)?;
            self.add_method(i, parent.as_ref().map(|p| p.0), g, id)?;
        }
        for c in &t.consts {
            let over = self.ts.adts[i].consts.contains_key(&c.name) || self.ts.adts[i].traits.iter().any(|k| self.ts.traits[*k].consts.iter().any(|d| d.name == c.name));
            if over != c.attrs.override_ {
                return if over { err_help(c.span, format!("{} は、元にある定数と同じ名前です", c.name), "上書きするときは @override を付けます") } else { err(c.span, format!("上書きする元の {} がありません", c.name)) };
            }
            if c.val.is_none() {
                return err(c.span, format!("{} の値がありません", c.name));
            }
            self.ts.adts[i].consts.insert(c.name.clone(), (c.clone(), i));
        }
        // 後から足した trait
        for (m, k) in impls.iter().zip(impl_ids) {
            // 型の引数の名前は、impl ごとに付けられる
            self.tps = Rc::new(m.tps.iter().zip(self.ts.adts[i].tps.iter()).map(|(a, b)| Tp { name: a.name.clone(), num: b.num.clone() }).collect());
            for g in &m.funcs {
                let id = self.add_fn(g, Some(me.clone()), Some(i), false)?;
                let found: Vec<_> = self.ts.traits[k].methods.iter().filter(|x| x.0 == g.name).cloned().collect();
                let found = self.same_params(id, &found.iter().map(|x| x.2).collect::<Vec<_>>(), &me)?.map(|n| found[n].clone());
                let st: Vec<_> = self.ts.traits[k].statics.iter().filter(|x| x.0 == g.name).cloned().collect();
                let st = self.same_params(id, &st.iter().map(|x| x.1).collect::<Vec<_>>(), &me)?.map(|n| st[n].clone());
                match (found, st) {
                    (Some((_, sel, of)), _) => {
                        self.same_sig(id, of, &me)?;
                        self.ts.adts[i].vt.insert(sel, id);
                    }
                    (_, Some((_, of))) => {
                        self.same_sig(id, of, &me)?;
                        self.add_static(i, &g.name, id);
                        if m.implicit {
                            self.ts.adts[i].implicit.push(id);
                        }
                    }
                    _ => return err(g.span, format!("{} に {} という関数はありません", m.tr.0, g.name)),
                }
            }
            for c in &m.consts {
                if !self.ts.traits[k].consts.iter().any(|d| d.name == c.name) {
                    return err(c.span, format!("{} に {} という定数はありません", m.tr.0, c.name));
                }
                self.ts.adts[i].consts.insert(c.name.clone(), (c.clone(), i));
            }
        }
        // 足りないものを、trait の既定の本体で埋める
        for &k in new.difference(&inherited) {
            for (n, of) in self.ts.traits[k].statics.clone() {
                let mine = self.ts.adts[i].statics.get(&n).cloned().unwrap_or_default();
                let mut found = false;
                for f in mine {
                    found |= self.sig_like(of, &me, f)? == self.sigs[f];
                }
                if !found {
                    return err(t.span, format!("{} に、{} の {n} がありません", t.name, self.inf.traits[k]));
                }
            }
            let tn = &self.inf.traits[k];
            let tr = &self.ts.traits[k];
            let a = &mut self.ts.adts[i];
            for (n, sel, id) in &tr.methods {
                if a.vt.contains_key(sel) {
                    continue;
                }
                // 書かなければ、フィールドの順に比べる
                if k < self.ts.prelude && tn == "Ord" {
                    continue;
                }
                if self.ts.fns[*id].decl.body.is_none() {
                    return err_help(t.span, format!("{} に、{tn} の {n} がありません", t.name), format!("@override fn {n}(..) を書きます"));
                }
                a.vt.insert(*sel, *id);
            }
            for c in &tr.consts {
                if !a.consts.contains_key(&c.name) {
                    if c.val.is_none() {
                        return err(t.span, format!("{} に、{tn} の定数 {} がありません", t.name, c.name));
                    }
                    a.consts.insert(c.name.clone(), (c.clone(), i));
                }
            }
        }
        // 親から受け継いだ、本体の無い関数
        let own_abstract = t.funcs.iter().any(|g| g.body.is_none());
        if let (Some(n), false) = (self.unwritten(i), t.attrs.sealed || own_abstract) {
            return err_help(t.span, format!("{} に {n} がありません", t.name), format!("親に本体が無いので、@override fn {n}(..) を書きます"));
        }
        Ok(())
    }
    /// `open` は、`pub` の enum の値か
    fn fields(&mut self, v: &[Field], owner: usize, open: bool) -> Res<Vec<FieldT>> {
        v.iter()
            .map(|f| {
                self.shut = open || f.attrs.open;
                let ty = self.ty(&f.ty);
                self.shut = false;
                let ty = ty?;
                if has_mut(&ty) {
                    return err(f.ty.span, "&mut をフィールドに入れるのは、借用の検査ができる段階5からです");
                }
                if let Ty::Str | Ty::Slice(_) = ty {
                    return err_help(f.ty.span, "大きさの決まらない型です", "& を付けます");
                }
                if has_range(&f.ty) && (self.ts.adts[owner].is_enum || !rangeable(&f.ty)) {
                    return err_help(f.ty.span, "ここには、まだ範囲を書けません", "struct のフィールドの、整数と、その配列と組に書けます");
                }
                Ok(FieldT { name: f.name.clone(), ty, expr: f.ty.clone(), default: f.default.clone(), pri: f.attrs.pri, owner })
            })
            .collect()
    }
    /// 本体に書いた関数を、表に入れる。上書きなら、元と同じ番号に入れる。
    fn add_method(&mut self, i: usize, p: Option<usize>, g: &Func, id: usize) -> Res<()> {
        let me = self.self_ty.clone().unwrap();
        if !is_method(g) {
            // self を取らないものは、親と同じ名前でも別の関数になる
            if g.body.is_none() {
                return err(g.span, format!("{} の本体がありません", g.name));
            }
            let of: Vec<usize> = self.ts.adts[i].traits.iter().flat_map(|k| self.ts.traits[*k].statics.iter().filter(|s| s.0 == g.name).map(|s| s.1)).collect();
            let of = self.same_params(id, &of, &me)?.map(|k| of[k]);
            if of.is_some() != g.attrs.override_ {
                return if of.is_some() { err_help(g.span, format!("{} は trait の関数です", g.name), "@override を付けます") } else { err(g.span, format!("上書きする元の {} がありません", g.name)) };
            }
            if let Some(of) = of {
                self.same_sig(id, of, &me)?;
            }
            self.add_static(i, &g.name, id);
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
        // 呼び分けるものが並んでいるときは、引数の型が同じものだけが相手になる
        let mut same = vec![];
        for (s, f) in &to {
            if self.sig_like(*f, &me, id)?.0 == self.sigs[id].0 {
                same.push((*s, *f));
            }
        }
        if !same.is_empty() {
            to = same;
        } else if to.len() > 1 || g.alt.is_some() {
            to.retain(|_| !g.attrs.override_);
        }
        if to.is_empty() {
            if g.attrs.override_ {
                return err(g.span, format!("上書きする元の {} がありません", g.name));
            }
            if g.body.is_none() && !g.tps.is_empty() {
                return err(g.span, "型の引数を持つメソッドは上書きできないので、本体が要ります");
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
            // trait のものは、どれを呼ぶかが型を調べるときに決まる
            let of_trait = self.ts.fns[of].owner.is_none() && !p.is_some_and(|p| self.ts.adts[p].vt.contains_key(&sel));
            if !of_trait && (self.ts.fns[of].own > 0 || !g.tps.is_empty()) {
                return err(g.span, "型の引数を持つメソッドは、上書きできません");
            }
            self.same_sig(id, of, &me)?;
            self.ts.adts[i].vt.insert(sel, id);
        }
        Ok(())
    }
    /// 持ち主の型が同じものは足し、親のものは隠す。
    fn add_static(&mut self, i: usize, n: &str, id: usize) {
        let mut v = self.ts.adts[i].statics.remove(n).unwrap_or_default();
        v.retain(|f| self.ts.fns[*f].owner == Some(i));
        v.push(id);
        self.ts.adts[i].statics.insert(n.into(), v);
    }
    /// 候補のうち、引数の型が同じもの。1つしか候補が無ければ、それを返して、違いは後で知らせる
    fn same_params(&mut self, id: usize, cands: &[usize], me: &Ty) -> Res<Option<usize>> {
        for (k, of) in cands.iter().enumerate() {
            if self.sig_like(*of, me, id)?.0 == self.sigs[id].0 {
                return Ok(Some(k));
            }
        }
        Ok((cands.len() == 1).then_some(0))
    }
    /// 元の関数と、引数と戻り値の型が同じか。
    pub fn same_sig(&mut self, id: usize, of: usize, me: &Ty) -> Res<()> {
        let mine = self.ts.fns[id].decl.clone();
        // 元が trait でも親でも、`Self` は自分の型に読み替えて比べる
        let want = self.sig_like(of, me, id)?;
        let conds = |f: &FnInfo| f.bounds[f.tps.len() - f.own..].iter().map(|b| (b.has.clone(), b.one_of.clone(), b.sup.is_some())).collect::<Vec<_>>();
        if conds(&self.ts.fns[of]) != conds(&self.ts.fns[id]) {
            return err_help(mine.span, format!("{} の型の引数が、元と違います", mine.name), "数と、has などの条件を、元と同じにします");
        }
        if want != self.sigs[id] {
            let show = |c: &Self, (p, r): &(Vec<Ty>, Ty)| format!("({}) -> {}", p.iter().map(|t| c.show(t)).collect::<Vec<_>>().join(", "), c.show(r));
            let msg = format!("{} の型が、元と違います", mine.name);
            return err_help(mine.span, msg, format!("元は {}、こちらは {}", show(self, &want), show(self, &self.sigs[id])));
        }
        if want.0.iter().chain([&want.1]).any(|t| t.any(&|t| matches!(t, Ty::Fn(..)))) {
            // 渡される関数は、元の型を通して来ることもあるので、同じものとして集める
            if mine.params.iter().map(|p| &p.2).chain(&mine.ret).any(has_fails) {
                self.over.push((id, want));
            } else {
                self.sigs[id] = want;
            }
        }
        Ok(())
    }
    /// `Self` を `me` と読み替えたときの、引数と戻り値の型。
    pub fn sig_as(&mut self, of: usize, me: &Ty) -> Res<(Vec<Ty>, Ty)> {
        self.sig_own(of, me, &[])
    }
    /// 実装した関数 `id` と比べるための、元の関数の型。関数自身の型の引数は、`id` のものに読み替える
    fn sig_like(&mut self, of: usize, me: &Ty, id: usize) -> Res<(Vec<Ty>, Ty)> {
        let f = &self.ts.fns[id];
        let own: Vec<Ty> = (f.tps.len() - f.own..f.tps.len()).map(Ty::Param).collect();
        self.sig_own(of, me, &own)
    }
    /// `own` は、関数自身の型の引数
    pub fn sig_own(&mut self, of: usize, me: &Ty, own: &[Ty]) -> Res<(Vec<Ty>, Ty)> {
        let info = self.ts.fns[of].clone();
        let mut args = match (info.owner, me) {
            (Some(o), Ty::Adt(i, a) | Ty::Dyn(i, a)) => self.lift(*i, a, o).unwrap_or_default(),
            _ => info.fixed.clone(),
        };
        args.extend(own.iter().cloned());
        args.resize(info.tps.len().max(args.len()), Ty::Never);
        let old = self.set_env(info.tps.clone(), args);
        let r = self.sig(&info.decl, &Some(me.clone()));
        self.restore_env(old);
        r
    }
    /// 本体の無いまま残っているメソッドの名前。
    pub fn unwritten(&self, i: usize) -> Option<String> {
        let mut v: Vec<_> = self.ts.adts[i].vt.iter().filter(|(_, f)| self.ts.fns[**f].decl.body.is_none()).map(|(s, _)| *s).collect();
        v.sort();
        v.first().map(|s| self.ts.sels[*s].clone())
    }
}

/// `@from(Account)` と `@into(Theirs)` から、変換の関数を作る。
fn conversions(f: &File) -> Res<Vec<Impl>> {
    let find = |n: &str, s: Span| match f.types.iter().find(|t| t.name == n) {
        Some(t) if t.is_enum => err(s, format!("{n} は enum なので、同じ名前を写すことができません")),
        Some(t) if !t.tps.is_empty() => err(s, format!("{n} は型の引数を持つので、まだ使えません")),
        Some(t) => Ok(t),
        None => err(s, format!("{n} という struct はありません")),
    };
    let mut out = vec![];
    for t in &f.types {
        for (n, s) in &t.attrs.from {
            out.push(conversion(f, find(n, *s)?, find(&t.name, *s)?, *s, t.attrs.implicit)?);
        }
        for (n, s) in &t.attrs.into {
            out.push(conversion(f, find(&t.name, *s)?, find(n, *s)?, *s, t.attrs.implicit)?);
        }
    }
    Ok(out)
}
/// 同じ名前のフィールドを写す `impl From<a> for z`。
fn conversion(f: &File, a: &TypeDecl, z: &TypeDecl, span: Span, implicit: bool) -> Res<Impl> {
    fn all<'a>(f: &'a File, t: &'a TypeDecl) -> Vec<&'a Field> {
        let mut v = match &t.parent {
            Some(TyExpr { k: TyK::Name(n, _), .. }) => f.types.iter().find(|p| p.name == *n && p.name != t.name).map_or(vec![], |p| all(f, p)),
            _ => vec![],
        };
        v.extend(&t.fields);
        v
    }
    let from = all(f, a);
    let (mut pats, mut inits) = (vec![], vec![]);
    for (k, g) in all(f, z).into_iter().enumerate() {
        // 名前が違うときは、どちらの側に書いてもよい
        let want = g.attrs.from.first().map_or(&g.name, |x| &x.0);
        let src = from.iter().find(|h| h.attrs.into.iter().any(|x| x.0 == g.name)).or_else(|| from.iter().find(|h| h.name == *want));
        let Some(h) = src else {
            if g.default.is_some() {
                continue;
            }
            return err_help(span, format!("{} に {want} がないので、{} の {} を埋められません", a.name, z.name, g.name), "名前が違うなら、フィールドに @from(元の名前) を付けます");
        };
        let tmp = format!(" {k}");
        pats.push((h.name.clone(), span, Pat { k: P::Bind(tmp.clone(), false), span }));
        inits.push((g.name.clone(), span, Expr { k: E::Var(tmp), span }));
    }
    let name = |n: &str| TyExpr { k: TyK::Name(n.into(), vec![]), span };
    let pat = Pat { k: P::Con(Some(String::new()), a.name.clone(), PArgs::Named(pats, true)), span };
    let take = Stmt { k: S::Let(pat, None, Some(Expr { k: E::Var(" from".into()), span })), span };
    let make = Expr { k: E::New(None, "Self".into(), vec![], inits, None), span };
    let g = Func {
        name: "from".into(),
        span,
        tps: vec![],
        params: vec![(" from".into(), false, name(&a.name))],
        at: vec![span],
        defs: vec![None],
        many: false,
        alt: None,
        ret: Some(name("Self")),
        fails: None,
        body: Some(Block { stmts: vec![take], last: Some(Box::new(make)), span }),
        attrs: Attrs::default(),
    };
    Ok(Impl { tps: vec![], tr: ("From".into(), span, vec![name(&a.name)]), implicit, target: (z.name.clone(), span, vec![]), consts: vec![], funcs: vec![g] })
}

pub fn is_method(g: &Func) -> bool {
    g.params.first().is_some_and(|p| p.0 == "self")
}
/// フィールドに書ける範囲か。整数と、その配列と組だけ
pub fn rangeable(t: &TyExpr) -> bool {
    match &t.k {
        TyK::Ranged(..) => true,
        TyK::Arr(e, _) => rangeable(e),
        TyK::Name(n, v) if n == "Vec" || n == "Deque" => v.iter().all(rangeable),
        TyK::Tup(v) => v.iter().all(rangeable),
        _ => !has_range(t),
    }
}
/// 関数の型に `fails` を書いているか
fn has_fails(t: &TyExpr) -> bool {
    match &t.k {
        TyK::Name(_, v) | TyK::Tup(v) | TyK::Union(v) => v.iter().any(has_fails),
        TyK::Fn(v, r, e) => e.is_some() || v.iter().any(has_fails) || has_fails(r),
        TyK::Arr(t, _) | TyK::Ref(t, _) | TyK::Minus(t, _) | TyK::Dyn(t) => has_fails(t),
        TyK::Ranged(..) | TyK::Num(_) => false,
    }
}
/// `self` 以外の所で `Self` を使うか。
pub fn mentions_self(g: &Func) -> bool {
    fn has(t: &TyExpr) -> bool {
        match &t.k {
            TyK::Name(n, v) => n == "Self" || v.iter().any(has),
            TyK::Tup(v) | TyK::Union(v) => v.iter().any(has),
            TyK::Fn(v, r, _) => v.iter().any(has) || has(r),
            TyK::Arr(t, _) | TyK::Ref(t, _) | TyK::Minus(t, _) | TyK::Dyn(t) => has(t),
            TyK::Ranged(..) | TyK::Num(_) => false,
        }
    }
    let skip = is_method(g) as usize;
    g.params[skip..].iter().any(|p| has(&p.2)) || g.ret.as_ref().is_some_and(has)
}
