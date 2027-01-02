//! `match` の腕に、前の腕で受けていない値が残っているか。
//!
//! 腕を1行、組の要素などを1列とした表で考える。値の種類を1つずつ選び、その種類に合う行だけを残して、次の列へ進む。
//! 種類を数え切れない型では「残っている」と答えるので、正しい腕をエラーにすることは無い

use crate::hir::PatH;
use crate::run::Value;

/// 1列目に選ぶ、値の種類
#[derive(Clone)]
enum Head<'a> {
    Some,
    None,
    /// 組の要素の数
    Tup(usize),
    /// 配列の長さ
    Arr(usize),
    /// 型や enum の値の番号と、フィールドの数
    Con(usize, usize),
    /// この範囲の整数か文字
    Int(i128, i128),
    Lit(&'a Value),
    /// どの行にも出てこない値
    Other,
}

const WILD: &PatH = &PatH::Wild;
const TRUE: &Value = &Value::Bool(true);
const FALSE: &Value = &Value::Bool(false);

fn wild(p: &PatH) -> bool {
    matches!(p, PatH::Wild | PatH::Bind(_))
}
/// `x @ p` の中身
fn bare(p: &PatH) -> &PatH {
    match p {
        PatH::And(v) => bare(v.iter().find(|p| !wild(bare(p))).unwrap_or(WILD)),
        p => p,
    }
}
/// 整数か文字のパターンなら、その範囲
fn range(p: &PatH) -> Option<(i128, i128)> {
    match p {
        PatH::Range(a, z) => Some((*a, *z)),
        PatH::Lit(Value::Int(n)) => Some((*n, *n)),
        PatH::Lit(Value::Char(c)) => Some((*c as i128, *c as i128)),
        _ => None,
    }
}

/// このパターンが見ている、型 `id` のフィールドの数
fn width(p: &PatH, id: usize) -> usize {
    match p {
        PatH::Obj(c, f) if c.contains(&id) => f.iter().map(|f| f.0 + 1).max().unwrap_or(0),
        PatH::Is(_, p) => width(p, id),
        _ => 0,
    }
}

/// `rows` のどれにも当てはまらず、`q` に当てはまる値があるか。
pub fn useful(rows: &[Vec<&PatH>], q: &[&PatH]) -> bool {
    let Some((p, rest)) = q.split_first() else { return rows.is_empty() };
    if matches!(p, PatH::And(_)) || rows.iter().any(|r| matches!(r[0], PatH::And(_))) {
        let rows: Vec<_> = rows.iter().map(|r| [&[bare(r[0])], &r[1..]].concat()).collect();
        return useful(&rows, &[&[bare(p)], rest].concat());
    }
    if let PatH::Or(v) = p {
        return v.iter().any(|p| useful(rows, &[&[p], rest].concat()));
    }
    if rows.iter().any(|r| matches!(r[0], PatH::Or(_))) {
        let mut flat = vec![];
        for r in rows {
            match r[0] {
                PatH::Or(v) => flat.extend(v.iter().map(|p| [&[p], &r[1..]].concat())),
                _ => flat.push(r.clone()),
            }
        }
        return useful(&flat, q);
    }
    heads(rows, p).iter().any(|h| {
        // 中身が別の型のパターンなど、ここで比べられないもの
        let Some(q) = pick(h, q) else { return true };
        useful(&rows.iter().filter_map(|r| pick(h, r)).collect::<Vec<_>>(), &q)
    })
}

/// `q` に当てはまる値の種類を並べる。
fn heads<'a>(rows: &[Vec<&'a PatH>], q: &'a PatH) -> Vec<Head<'a>> {
    let all = || rows.iter().map(|r| r[0]).chain([q]);
    // 一番長いものより長ければ、どれも同じ扱いになる
    let long = || all().map(|p| if let PatH::Row(a, _, z) = p { a.len() + z.len() } else { 0 }).max().unwrap_or(0) + 1;
    let width = |id: usize| all().map(|p| width(p, id)).max().unwrap_or(0);
    match q {
        PatH::Some(_) => vec![Head::Some],
        PatH::None => vec![Head::None],
        PatH::Tup(v) => vec![Head::Tup(v.len())],
        PatH::Is(ids, _) | PatH::Obj(ids, _) => ids.iter().map(|i| Head::Con(*i, width(*i))).collect(),
        PatH::Row(a, None, z) => vec![Head::Arr(a.len() + z.len())],
        PatH::Row(a, _, z) => (a.len() + z.len()..=long()).map(Head::Arr).collect(),
        PatH::Or(_) | PatH::And(_) => unreachable!("先に分けている"),
        PatH::Lit(_) | PatH::Range(..) => {
            let Some((a, z)) = range(q) else {
                let PatH::Lit(v) = q else { unreachable!() };
                return vec![Head::Lit(v)];
            };
            // ほかの行の範囲の端で切れば、切れ端の中の値は、どの行でも同じ扱いになる
            let mut cut = vec![a];
            for (x, y) in rows.iter().filter_map(|r| range(r[0])) {
                cut.extend([x, y + 1].into_iter().filter(|c| a < *c && *c <= z));
            }
            cut.sort();
            cut.dedup();
            cut.push(z + 1);
            cut.windows(2).filter(|w| w[0] < w[1]).map(|w| Head::Int(w[0], w[1] - 1)).collect()
        }
        PatH::Wild | PatH::Bind(_) => match all().find(|p| !wild(p)) {
            Some(PatH::Tup(v)) => vec![Head::Tup(v.len())],
            Some(PatH::Some(_) | PatH::None) => vec![Head::Some, Head::None],
            Some(PatH::Row(..)) => (0..=long()).map(Head::Arr).collect(),
            Some(PatH::Lit(Value::Bool(_))) => vec![Head::Lit(TRUE), Head::Lit(FALSE)],
            _ => vec![Head::Other],
        },
    }
}

/// この種類の値だけを考えて、1列目を中身の列に置き換える。当てはまらない行なら `None`
fn pick<'a>(h: &Head, r: &[&'a PatH]) -> Option<Vec<&'a PatH>> {
    let (p, rest) = (r[0], &r[1..]);
    let inner: Vec<&'a PatH> = match (h, p) {
        (Head::Con(id, _), PatH::Is(ids, p)) if ids.contains(id) => return pick(h, &[&[&**p], rest].concat()),
        (Head::Con(id, n), PatH::Obj(ids, f)) if ids.contains(id) => (0..*n).map(|i| f.iter().find(|f| f.0 == i).map_or(WILD, |f| &f.1)).collect(),
        (Head::Some, PatH::Some(p)) => vec![p],
        (Head::None, PatH::None) => vec![],
        (Head::Tup(_), PatH::Tup(v)) => v.iter().collect(),
        (Head::Arr(n), PatH::Row(a, m, z)) if a.len() + z.len() == *n || (m.is_some() && a.len() + z.len() < *n) => {
            a.iter().chain(std::iter::repeat_n(WILD, n - a.len() - z.len())).chain(z).collect()
        }
        (Head::Int(a, z), p) if range(p).is_some_and(|(x, y)| x <= *a && *z <= y) => vec![],
        (Head::Lit(v), PatH::Lit(w)) if *v == w => vec![],
        (h, PatH::Wild | PatH::Bind(_)) => {
            let n = match h {
                Head::Some => 1,
                Head::Tup(n) | Head::Con(_, n) | Head::Arr(n) => *n,
                _ => 0,
            };
            vec![WILD; n]
        }
        _ => return None,
    };
    Some([&inner[..], rest].concat())
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Rng(u64);
    impl Rng {
        fn n(&mut self, n: u64) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (self.0 >> 33) % n
        }
    }
    /// 試す型。組、`Option`、整数、bool、2種類の値を持つ enum
    #[derive(Clone)]
    enum Kind {
        Int,
        Bool,
        Opt(Box<Kind>),
        Tup(Vec<Kind>),
        Enum(Vec<Kind>),
    }
    #[derive(Clone, Debug)]
    enum Val {
        Int(i128),
        Bool(bool),
        Opt(Option<Box<Val>>),
        Tup(Vec<Val>),
        Enum(usize, Vec<Val>),
    }
    fn kind(r: &mut Rng, deep: u64) -> Kind {
        match r.n(if deep == 0 { 2 } else { 5 }) {
            0 => Kind::Int,
            1 => Kind::Bool,
            2 => Kind::Opt(Box::new(kind(r, deep - 1))),
            3 => Kind::Tup((0..1 + r.n(2)).map(|_| kind(r, deep - 1)).collect()),
            _ => Kind::Enum((0..1 + r.n(2)).map(|_| kind(r, deep - 1)).collect()),
        }
    }
    fn many(k: &[Kind]) -> Vec<Vec<Val>> {
        k.iter().fold(vec![vec![]], |all, k| all.iter().flat_map(|a| values(k).into_iter().map(|v| [a.clone(), vec![v]].concat())).collect())
    }
    fn values(k: &Kind) -> Vec<Val> {
        match k {
            Kind::Int => (-1..6).map(Val::Int).collect(),
            Kind::Bool => vec![Val::Bool(true), Val::Bool(false)],
            Kind::Opt(k) => values(k).into_iter().map(|v| Val::Opt(Some(Box::new(v)))).chain([Val::Opt(None)]).collect(),
            Kind::Tup(k) => many(k).into_iter().map(Val::Tup).collect(),
            Kind::Enum(k) => (0..2).flat_map(|i| many(k).into_iter().map(move |v| Val::Enum(i, v))).collect(),
        }
    }
    fn pat(r: &mut Rng, k: &Kind) -> PatH {
        match r.n(8) {
            0 | 1 => return PatH::Wild,
            2 => return PatH::Or((0..2).map(|_| pat(r, k)).collect()),
            _ => {}
        }
        match k {
            Kind::Int if r.n(2) == 0 => PatH::Lit(Value::Int(r.n(5) as i128)),
            Kind::Int => PatH::Range(r.n(4) as i128, 1 + r.n(4) as i128),
            Kind::Bool => PatH::Lit(Value::Bool(r.n(2) == 0)),
            Kind::Opt(k) => if r.n(3) == 0 { PatH::None } else { PatH::Some(Box::new(pat(r, k))) },
            Kind::Tup(k) => PatH::Tup(k.iter().map(|k| pat(r, k)).collect()),
            Kind::Enum(k) => {
                let ids = if r.n(3) == 0 { vec![0, 1] } else { vec![r.n(2) as usize] };
                let f: Vec<(usize, PatH)> = k.iter().enumerate().map(|(i, k)| (i, if r.n(5) == 0 { PatH::Wild } else { pat(r, k) })).collect();
                match r.n(4) {
                    0 => PatH::Is(ids, Box::new(PatH::Wild)),
                    1 => PatH::Is(ids.clone(), Box::new(PatH::Obj(ids, f))),
                    _ => PatH::Obj(ids, f),
                }
            }
        }
    }
    fn hit(p: &PatH, v: &Val) -> bool {
        match (p, v) {
            (PatH::Wild, _) => true,
            (PatH::Or(ps), v) => ps.iter().any(|p| hit(p, v)),
            (PatH::Lit(Value::Int(a)), Val::Int(b)) => a == b,
            (PatH::Lit(Value::Bool(a)), Val::Bool(b)) => a == b,
            (PatH::Range(a, z), Val::Int(b)) => a <= b && b <= z,
            (PatH::None, Val::Opt(None)) => true,
            (PatH::Some(p), Val::Opt(Some(v))) => hit(p, v),
            (PatH::Tup(p), Val::Tup(v)) => p.iter().zip(v).all(|(p, v)| hit(p, v)),
            (PatH::Is(ids, p), Val::Enum(i, _)) => ids.contains(i) && hit(p, v),
            (PatH::Obj(ids, f), Val::Enum(i, v)) => ids.contains(i) && f.iter().all(|(k, p)| hit(p, &v[*k])),
            _ => false,
        }
    }
    /// 「来ない」と言った腕に、来る値があってはいけない。全部の値を並べて確かめる
    #[test]
    fn brute_force() {
        let (mut r, mut found, mut missed) = (Rng(7), 0, 0);
        for _ in 0..20000 {
            let k = kind(&mut r, 2);
            let rows: Vec<PatH> = (0..1 + r.n(4)).map(|_| pat(&mut r, &k)).collect();
            let q = pat(&mut r, &k);
            let real = values(&k).iter().any(|v| hit(&q, v) && !rows.iter().any(|p| hit(p, v)));
            let got = useful(&rows.iter().map(|p| vec![p]).collect::<Vec<_>>(), &[&q]);
            assert!(got || !real, "{rows:?} {q:?}");
            found += !got as u32;
            missed += (got && !real) as u32;
        }
        assert!(found > 20 * missed, "{found} {missed}");
    }
}
