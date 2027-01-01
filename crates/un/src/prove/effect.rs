//! 式が、どの変数のどこを書き換えるか。

use super::*;
use crate::types::Ty;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum How {
    /// 要素だけ。Map なら値だけ
    Elems,
    /// Map や Set のキーが増えるだけ
    Keys,
    /// 長さと要素
    Len,
    /// 全部
    All,
}
/// 変数の番号、フィールドの並び、書き換え方
pub type Mods = BTreeSet<(usize, Vec<usize>, How)>;
/// 関数ごとの、`&mut` の引数の書き換え方
pub type Effects = Vec<Mods>;

/// 増えなくなるまで、呼ぶ側に伝えていく。
pub fn effects(p: &Program) -> Effects {
    let mut eff: Effects = vec![Mods::new(); p.funcs.len()];
    loop {
        let mut grew = false;
        for (i, f) in p.funcs.iter().enumerate() {
            let mut m = Mods::new();
            mods(p, &eff, f, &f.body, &mut m);
            m.retain(|x| x.0 < f.params && matches!(f.tys[x.0], Ty::Mut(_)));
            grew |= m.len() > eff[i].len();
            eff[i].append(&mut m);
        }
        if !grew {
            return eff;
        }
    }
}

/// 場所の先頭の、フィールドだけの部分と、残りがあるか。
pub fn lead(p: &Place) -> (Vec<usize>, usize) {
    let f: Vec<usize> = p.proj.iter().map_while(|x| if let Proj::Field(i) = x { Some(*i) } else { None }).collect();
    let n = f.len();
    (f, n)
}
fn touch(p: &Place, how: How, out: &mut Mods) {
    if let Root::Slot(i, _) = p.root {
        let (f, n) = lead(p);
        let how = match p.proj.get(n) {
            Some(Proj::Entry(..)) => How::Keys,
            Some(_) => How::Elems,
            None => how,
        };
        out.insert((i, f, how));
    }
}
/// `&mut` を渡す引数なら、その場所。
pub fn borrowed<'a>(h: &'a H, tys: &[Ty]) -> Option<(usize, &'a [Proj])> {
    match h {
        H::RefMut(Place { root: Root::Slot(i, _), proj }) => Some((*i, proj)),
        H::Take(i, ..) if matches!(tys[*i], Ty::Mut(_)) => Some((*i, &[])),
        H::Read(Place { root: Root::Slot(i, _), proj }) if matches!(tys[*i], Ty::Mut(_)) && proj.is_empty() => Some((*i, &[])),
        _ => None,
    }
}
/// この呼び出しで動くかもしれない関数。わからなければ `None`
pub fn targets(p: &Program, h: &H) -> Option<Vec<usize>> {
    match h {
        H::Call(k, ..) => Some(vec![p.calls[*k].0]),
        H::Virt(sel, ..) => Some(p.vts.iter().filter_map(|v| v.get(sel).map(|x| x.0)).collect()),
        _ => None,
    }
}
/// 呼び出しの `k` 番目の引数が、どう書き換えられるか。
pub fn on_arg(p: &Program, eff: &Effects, h: &H, k: usize) -> Vec<(Vec<usize>, How)> {
    match targets(p, h) {
        Some(fs) => fs.iter().flat_map(|f| eff[*f].iter().filter(|m| m.0 == k).map(|m| (m.1.clone(), m.2))).collect(),
        None => vec![(vec![], How::All)],
    }
}

/// 処理の都合で作った変数に入れた、`&mut` の参照。元の場所をそのまま使っているのと同じ
pub fn alias<'a>(h: &'a H, names: &[String]) -> Option<(usize, &'a H, &'a Place)> {
    match h {
        H::Bind(PatH::Bind(s), r) if names[*s].is_empty() || names[*s].starts_with(' ') => match &**r {
            h @ H::RefMut(p @ Place { root: Root::Slot(..), .. }) => Some((*s, h, p)),
            _ => None,
        },
        _ => None,
    }
}
/// 呼び出しの引数と、その前に済ませること。既定値を使うときは、1つ目の引数の中に、引数を変数に入れる式が並んでいる
pub fn unpack<'a>(args: &'a [H], names: &[String]) -> (&'a [H], Vec<&'a H>) {
    let Some((H::Block(v), rest)) = args.split_first() else { return (&[], args.iter().collect()) };
    let (last, pre) = v.split_last().unwrap();
    if !pre.iter().all(|h| matches!(h, H::Bind(PatH::Bind(_), _))) {
        return (&[], args.iter().collect());
    }
    let real = |h: &'a H| match h {
        H::Take(s, ..) => pre.iter().filter_map(|b| alias(b, names)).find(|a| a.0 == *s).map_or(h, |a| a.1),
        h => h,
    };
    (pre, std::iter::once(last).chain(rest).map(real).collect())
}
/// 配列や Map の中身を渡すとき。`entry(k).or_insert(v)` なら、渡す前にキーも増える
pub fn inner(proj: &[Proj]) -> How {
    if proj.iter().any(|x| matches!(x, Proj::Entry(..))) { How::Keys } else { How::Elems }
}
/// 場所の型。わからなければ `Ty::Never`
pub fn ty_at(prog: &Program, tys: &[Ty], p: &Place) -> Ty {
    let Root::Slot(i, _) = p.root else { return Ty::Never };
    p.proj.iter().fold(tys[i].clone(), |t, x| match (x, strip(&t)) {
        (Proj::Field(k), Ty::Tup(v)) => v.get(*k).cloned().unwrap_or(Ty::Never),
        (Proj::Field(k), Ty::Adt(i, a) | Ty::Dyn(i, a)) => prog.adts[*i].fields.get(*k).map_or(Ty::Never, |t| t.subst(a)),
        (Proj::Field(_), _) => Ty::Never,
        (_, t) => Cx::elem(t),
    })
}

pub fn mods(p: &Program, eff: &Effects, f: &FuncH, h: &H, out: &mut Mods) {
    let (prog, func, tys) = (p, f, &f.tys[..]);
    for q in h.pats() {
        let mut v = vec![];
        q.slots(&mut v);
        out.extend(v.into_iter().map(|i| (i, vec![], How::All)));
    }
    match h {
        H::Store(p, _) | H::StoreSame(p, ..) | H::RefMut(p) => touch(p, How::All, out),
        H::SortKey(p, ..) => touch(p, How::Elems, out),
        H::MutMethod(m, p, ..) => {
            let how = match m {
                M::Swap | M::Sort | M::Reverse => How::Elems,
                M::Insert if matches!(ty_at(prog, tys, p), Ty::Map(..) | Ty::Set(_)) => How::Keys,
                _ => How::Len,
            };
            touch(p, how, out);
        }
        H::ReadVar(i, ..) | H::FillFn(i, ..) => drop(out.insert((*i, vec![], How::All))),
        H::Call(_, v, _) | H::Virt(_, v, _) | H::CallV(_, v, _) => {
            let (pre, v) = unpack(v, &func.names);
            for b in pre {
                match alias(b, &func.names) {
                    Some((s, h, _)) => {
                        out.insert((s, vec![], How::All));
                        h.kids(&mut |h| mods(p, eff, func, h, out));
                    }
                    None => mods(p, eff, func, b, out),
                }
            }
            for (k, a) in v.into_iter().enumerate() {
                let Some((i, proj)) = borrowed(a, tys) else {
                    mods(p, eff, func, a, out);
                    continue;
                };
                for (path, how) in on_arg(p, eff, h, k) {
                    let (mut f, n) = (vec![], proj.len());
                    f.extend(proj.iter().map_while(|x| if let Proj::Field(i) = x { Some(*i) } else { None }));
                    if f.len() < n {
                        out.insert((i, f, inner(proj)));
                    } else {
                        f.extend(path);
                        out.insert((i, f, how));
                    }
                }
                // 添字の式の中
                a.kids(&mut |h| mods(p, eff, func, h, out));
            }
            if let H::CallV(f, ..) = h {
                mods(p, eff, func, f, out);
            }
            return;
        }
        _ => {}
    }
    // `m.entry(k).or_insert(v)` は、読むだけに見えても足すことがある
    if let Some(x) = places(h)
        && x.proj.iter().any(|x| matches!(x, Proj::Entry(..)))
    {
        touch(x, How::Keys, out);
    }
    h.kids(&mut |h| mods(p, eff, func, h, out));
}
fn places(h: &H) -> Option<&Place> {
    match h {
        H::Read(p) | H::RefMut(p) | H::Len(p) | H::Store(p, _) | H::StoreSame(p, ..) | H::MutMethod(_, p, ..) => Some(p),
        _ => None,
    }
}
