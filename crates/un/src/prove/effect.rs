//! 式が、どの変数のどこを書き換えるか。

use super::*;
use crate::types::Ty;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum How {
    /// 要素だけ
    Elems,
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
            mods(p, &eff, &f.tys, &f.body, &mut m);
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
        out.insert((i, f, if n < p.proj.len() { How::Elems } else { how }));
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

pub fn mods(p: &Program, eff: &Effects, tys: &[Ty], h: &H, out: &mut Mods) {
    for q in h.pats() {
        let mut v = vec![];
        q.slots(&mut v);
        out.extend(v.into_iter().map(|i| (i, vec![], How::All)));
    }
    match h {
        H::Store(p, _) | H::StoreSame(p, ..) | H::RefMut(p) => touch(p, How::All, out),
        H::SortKey(p, ..) => touch(p, How::Elems, out),
        H::MutMethod(m, p, ..) => touch(p, if let M::Swap | M::Sort | M::Reverse = m { How::Elems } else { How::Len }, out),
        H::ReadVar(i, ..) | H::FillFn(i, ..) => drop(out.insert((*i, vec![], How::All))),
        H::Call(_, v, _) | H::Virt(_, v, _) | H::CallV(_, v, _) => {
            for (k, a) in v.iter().enumerate() {
                let Some((i, proj)) = borrowed(a, tys) else {
                    mods(p, eff, tys, a, out);
                    continue;
                };
                for (path, how) in on_arg(p, eff, h, k) {
                    let (mut f, n) = (vec![], proj.len());
                    f.extend(proj.iter().map_while(|x| if let Proj::Field(i) = x { Some(*i) } else { None }));
                    if f.len() < n {
                        out.insert((i, f, How::Elems));
                    } else {
                        f.extend(path);
                        out.insert((i, f, how));
                    }
                }
                // 添字の式の中
                a.kids(&mut |h| mods(p, eff, tys, h, out));
            }
            if let H::CallV(f, ..) = h {
                mods(p, eff, tys, f, out);
            }
            return;
        }
        _ => {}
    }
    // `m.entry(k).or_insert(v)` は、読むだけに見えても足すことがある
    if let Some(x) = places(h)
        && x.proj.iter().any(|x| matches!(x, Proj::Entry(..)))
    {
        touch(x, How::All, out);
    }
    h.kids(&mut |h| mods(p, eff, tys, h, out));
}
fn places(h: &H) -> Option<&Place> {
    match h {
        H::Read(p) | H::RefMut(p) | H::Len(p) | H::Store(p, _) | H::StoreSame(p, ..) | H::MutMethod(_, p, ..) => Some(p),
        _ => None,
    }
}
