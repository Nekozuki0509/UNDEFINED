//! 整数の一次式についての証明器。
//!
//! 「わかっていること」と「示したいことの否定」が両立しないことを示す。
//! 1. 一次不等式の集まりは、単体法で両立するかを調べる
//! 2. 「または」は、今の解に合わないものだけを場合分けする
//! 3. 変数どうしのかけ算は1つの変数とみなし、要るときだけ、成り立つ不等式を足す
//!
//! 時間ではなく手数で打ち切るので、どのマシンでも結果は同じになる。

use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// 値のわからない整数。一度作ったら、表す値は変わらない。
pub type Atom = u32;

/// 一次式。`c + Σ 係数 * Atom`。番号の順に並び、係数は0でない
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Lin {
    pub c: i128,
    pub t: Vec<(Atom, i128)>,
}

impl Lin {
    pub fn n(c: i128) -> Lin {
        Lin { c, t: vec![] }
    }
    pub fn atom(a: Atom) -> Lin {
        Lin { c: 0, t: vec![(a, 1)] }
    }
    pub fn constant(&self) -> Option<i128> {
        self.t.is_empty().then_some(self.c)
    }
    /// `self + k * o`。128ビットを超えるなら `None`
    pub fn add_mul(&self, o: &Lin, k: i128) -> Option<Lin> {
        let c = self.c.checked_add(o.c.checked_mul(k)?)?;
        let (mut t, mut i, mut j) = (Vec::with_capacity(self.t.len() + o.t.len()), 0, 0);
        while i < self.t.len() || j < o.t.len() {
            let ord = match (self.t.get(i), o.t.get(j)) {
                (Some(a), Some(b)) => a.0.cmp(&b.0),
                (Some(_), None) => Ordering::Less,
                _ => Ordering::Greater,
            };
            let x = match ord {
                Ordering::Less => self.t[i],
                Ordering::Greater => (o.t[j].0, o.t[j].1.checked_mul(k)?),
                Ordering::Equal => (self.t[i].0, self.t[i].1.checked_add(o.t[j].1.checked_mul(k)?)?),
            };
            i += (ord != Ordering::Greater) as usize;
            j += (ord != Ordering::Less) as usize;
            if x.1 != 0 {
                t.push(x);
            }
        }
        Some(Lin { c, t })
    }
    pub fn scale(&self, k: i128) -> Option<Lin> {
        Lin::n(0).add_mul(self, k)
    }
    /// `a` を `v` に置き換える
    pub fn subst(&self, a: Atom, v: &Lin) -> Option<Lin> {
        match self.t.iter().find(|x| x.0 == a) {
            None => Some(self.clone()),
            Some(&(_, k)) => self.add_mul(&Lin::atom(a), -k)?.add_mul(v, k),
        }
    }
}

/// 条件。否定は中に押し込んである。
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum F {
    True,
    False,
    /// 一次式 <= 0
    Le(Lin),
    And(Rc<Vec<F>>),
    Or(Rc<Vec<F>>),
}

impl F {
    pub fn and(v: Vec<F>) -> F {
        F::list(v, F::True, F::False, F::And)
    }
    pub fn or(v: Vec<F>) -> F {
        F::list(v, F::False, F::True, F::Or)
    }
    fn list(mut v: Vec<F>, unit: F, zero: F, mk: fn(Rc<Vec<F>>) -> F) -> F {
        v.retain(|f| *f != unit);
        match v.len() {
            _ if v.contains(&zero) => zero,
            0 => unit,
            1 => v.pop().unwrap(),
            _ => mk(Rc::new(v)),
        }
    }
    pub fn not(&self) -> F {
        match self {
            F::True => F::False,
            F::False => F::True,
            // l <= 0 の否定は -l + 1 <= 0。表せないほど大きいときは、作る側で避けてある
            F::Le(l) => l.scale(-1).and_then(|l| l.add_mul(&Lin::n(1), 1)).map_or(F::True, le0),
            F::And(v) => F::or(v.iter().map(F::not).collect()),
            F::Or(v) => F::and(v.iter().map(F::not).collect()),
        }
    }
    pub fn atoms(&self, out: &mut BTreeSet<Atom>) {
        match self {
            F::Le(l) => out.extend(l.t.iter().map(|x| x.0)),
            F::And(v) | F::Or(v) => v.iter().for_each(|f| f.atoms(out)),
            _ => {}
        }
    }
}
/// `l <= 0`
pub fn le0(l: Lin) -> F {
    match l.constant() {
        Some(c) if c <= 0 => F::True,
        Some(_) => F::False,
        None => F::Le(l),
    }
}

/// 他の値から決まる値。同じ式なら同じ番号になる。
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Def {
    /// 何もわからない
    Free,
    /// 正の数で割った商(小さいほうに丸める)
    Div(Lin, i128),
    /// 2つの積。番号の順
    Mul(Atom, Atom),
    /// 2 の何乗か
    Pow2(Lin),
    /// 負でない2つの数の、ビットごとの「または」(true) か「排他的または」
    BitOr(Lin, Lin, bool),
}

/// 作った値の表。
pub struct Atoms {
    /// 1つのことを示すのに使ってよい手数
    steps: usize,
    pub lo: Vec<Option<i128>>,
    pub hi: Vec<Option<i128>>,
    pub def: Vec<Def>,
    index: HashMap<Def, Atom>,
}

/// これより大きい範囲は「わからない」とみなす。計算が128ビットを超えないように
pub const BIG: i128 = 1 << 100;

impl Atoms {
    pub fn new(steps: usize) -> Atoms {
        Atoms { steps, lo: vec![], hi: vec![], def: vec![], index: HashMap::new() }
    }
    pub fn free(&mut self, lo: Option<i128>, hi: Option<i128>) -> Atom {
        self.lo.push(lo.filter(|x| *x > -BIG));
        self.hi.push(hi.filter(|x| *x < BIG));
        self.def.push(Def::Free);
        self.def.len() as Atom - 1
    }
    pub fn get(&mut self, d: Def) -> Atom {
        if let Some(a) = self.index.get(&d) {
            return *a;
        }
        let (lo, hi) = match &d {
            Def::Pow2(_) => (Some(1), None),
            Def::BitOr(..) => (Some(0), None),
            Def::Mul(a, b) => {
                let r = mul_range(self.range(*a), self.range(*b));
                (r.0, r.1)
            }
            _ => (None, None),
        };
        let a = self.free(lo, hi);
        self.def[a as usize] = d.clone();
        self.index.insert(d, a);
        a
    }
    fn range(&self, a: Atom) -> (Option<i128>, Option<i128>) {
        (self.lo[a as usize], self.hi[a as usize])
    }
    /// 値の範囲。ほかの条件は使わない
    pub fn bounds(&self, l: &Lin) -> (Option<i128>, Option<i128>) {
        let (mut lo, mut hi) = (Some(l.c), Some(l.c));
        for &(a, k) in &l.t {
            let (mut x, mut y) = self.range(a);
            if k < 0 {
                (x, y) = (y, x);
            }
            let add = |s: Option<i128>, x: Option<i128>| s?.checked_add(x?.checked_mul(k)?);
            (lo, hi) = (add(lo, x), add(hi, y));
        }
        (lo, hi)
    }
}
impl Atoms {
    /// 「x <= 5」のような、1つの値だけの条件も使って見積もった範囲
    pub fn estimate(&self, l: &Lin, known: &[F]) -> (Option<i128>, Option<i128>) {
        let mut b: HashMap<Atom, (Option<i128>, Option<i128>)> = HashMap::new();
        for f in known {
            if let F::Le(Lin { c, t }) = f
                && let [(a, k)] = t[..]
            {
                // k*a <= -c
                let r = b.entry(a).or_insert_with(|| self.range(a));
                let x = if k > 0 { (-c).div_euclid(k) } else { -(-c).div_euclid(-k) };
                if k > 0 {
                    r.1 = Some(r.1.map_or(x, |h| h.min(x)));
                } else {
                    r.0 = Some(r.0.map_or(x, |h| h.max(x)));
                }
            }
        }
        fn get(at: &Atoms, a: Atom, b: &HashMap<Atom, (Option<i128>, Option<i128>)>) -> (Option<i128>, Option<i128>) {
            let r = b.get(&a).copied().unwrap_or(at.range(a));
            let Def::Mul(x, y) = at.def[a as usize] else { return r };
            let m = mul_range(get(at, x, b), get(at, y, b));
            (m.0.into_iter().chain(r.0).max(), m.1.into_iter().chain(r.1).min())
        }
        let (mut lo, mut hi) = (Some(l.c), Some(l.c));
        for &(a, k) in &l.t {
            let (mut x, mut y) = get(self, a, &b);
            if k < 0 {
                (x, y) = (y, x);
            }
            let add = |s: Option<i128>, x: Option<i128>| s?.checked_add(x?.checked_mul(k)?);
            (lo, hi) = (add(lo, x), add(hi, y));
        }
        (lo, hi)
    }
}
fn mul_range(a: (Option<i128>, Option<i128>), b: (Option<i128>, Option<i128>)) -> (Option<i128>, Option<i128>) {
    if let (Some(x), Some(y)) = (a.0, b.0)
        && x >= 0
        && y >= 0
    {
        return (x.checked_mul(y), a.1.zip(b.1).and_then(|(x, y)| x.checked_mul(y)));
    }
    let (Some(p), Some(q), Some(r), Some(s)) = (a.0, a.1, b.0, b.1) else { return (None, None) };
    let v: Option<Vec<i128>> = [(p, r), (p, s), (q, r), (q, s)].iter().map(|(x, y)| x.checked_mul(*y)).collect();
    v.map_or((None, None), |v| (v.iter().min().copied(), v.iter().max().copied()))
}

// ---- 分数 ----

/// 分数。分母は正で、約分してある
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q {
    n: i128,
    d: i128,
}
const ZERO: Q = Q { n: 0, d: 1 };
/// 途中でやめた理由
#[derive(Clone, Copy, PartialEq)]
enum Stop {
    /// 手数を使い切った
    Steps,
    /// 計算が128ビットを超えた。途中の状態は壊れているかもしれない
    Over,
}
use Stop::{Over, Steps};
type O<T> = Result<T, Stop>;

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
    // ほとんどは小さい数。64ビットのほうがずっと速い
    if let (Ok(mut x), Ok(mut y)) = (u64::try_from(a), u64::try_from(b)) {
        while y != 0 {
            (x, y) = (y, x % y);
        }
        return x as i128;
    }
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.min(i128::MAX as u128) as i128
}
impl Q {
    fn int(n: i128) -> Q {
        Q { n, d: 1 }
    }
    fn new(n: i128, d: i128) -> O<Q> {
        if d == 1 {
            return Ok(Q { n, d });
        }
        let g = gcd(n, d) * d.signum();
        Ok(Q { n: n.checked_div(g).ok_or(Over)?, d: d.checked_div(g).ok_or(Over)? })
    }
    fn mul(self, o: Q) -> O<Q> {
        if self.d == 1 && o.d == 1 {
            return Ok(Q { n: self.n.checked_mul(o.n).ok_or(Over)?, d: 1 });
        }
        let (g, h) = (gcd(self.n, o.d).max(1), gcd(o.n, self.d).max(1));
        let n = (self.n / g).checked_mul(o.n / h).ok_or(Over)?;
        Ok(Q { n, d: (self.d / h).checked_mul(o.d / g).ok_or(Over)? })
    }
    fn add(self, o: Q) -> O<Q> {
        if self.d == o.d {
            return Q::new(self.n.checked_add(o.n).ok_or(Over)?, self.d);
        }
        let g = gcd(self.d, o.d);
        let a = self.n.checked_mul(o.d / g).ok_or(Over)?;
        let b = o.n.checked_mul(self.d / g).ok_or(Over)?;
        Q::new(a.checked_add(b).ok_or(Over)?, (self.d / g).checked_mul(o.d).ok_or(Over)?)
    }
    fn neg(self) -> Q {
        Q { n: -self.n, d: self.d }
    }
    fn inv(self) -> O<Q> {
        Q::new(self.d, self.n)
    }
    /// 整数と比べる
    fn cmp_int(self, k: i128) -> Ordering {
        // 整数部分で比べれば、かけ算が要らない
        let f = self.n.div_euclid(self.d);
        f.cmp(&k).then(if self.d == 1 { Ordering::Equal } else { Ordering::Greater })
    }
}

// ---- 単体法 ----

/// 変数を、ほかの変数の一次式で表したもの。番号の順
type Row = Vec<(usize, Q)>;

struct Core<'a> {
    at: &'a Atoms,
    col: HashMap<Atom, usize>,
    /// 変数が表す Atom。式に付けた変数なら `None`
    atom: Vec<Option<Atom>>,
    /// 一次式(定数なし)に付けた変数
    named: HashMap<Vec<(Atom, i128)>, usize>,
    /// 基底の変数なら、その式
    row: Vec<Option<Row>>,
    val: Vec<Q>,
    lo: Vec<Option<i128>>,
    hi: Vec<Option<i128>>,
    /// 範囲を狭める前の値。後戻りに使う
    trail: Vec<(usize, bool, Option<i128>)>,
    /// 今仮定している式(<= 0)。積の不等式を作るのに使う
    facts: Vec<Lin>,
    muls: Vec<(Atom, Atom, Atom)>,
    divs: Vec<(Atom, Lin, i128)>,
    pows: Vec<(Atom, Lin)>,
    ors: Vec<(Atom, Lin, Lin, bool)>,
    steps: usize,
}

/// 両立しない
struct Clash;

impl<'a> Core<'a> {
    fn new(at: &'a Atoms, atoms: &BTreeSet<Atom>, steps: usize) -> Self {
        let mut c = Core { at, col: HashMap::new(), atom: vec![], named: HashMap::new(), row: vec![], val: vec![], lo: vec![], hi: vec![], trail: vec![], facts: vec![], muls: vec![], divs: vec![], pows: vec![], ors: vec![], steps };
        for &a in atoms {
            let (lo, hi) = at.range(a);
            let v = c.fresh(Some(a), None, Q::int(lo.or(hi).unwrap_or(0)));
            (c.lo[v], c.hi[v]) = (lo, hi);
            c.col.insert(a, v);
            match &at.def[a as usize] {
                Def::Mul(x, y) => c.muls.push((a, *x, *y)),
                Def::Div(l, k) => c.divs.push((a, l.clone(), *k)),
                Def::Pow2(e) => c.pows.push((a, e.clone())),
                Def::BitOr(x, y, k) => c.ors.push((a, x.clone(), y.clone(), *k)),
                _ => {}
            }
        }
        c
    }
    fn fresh(&mut self, a: Option<Atom>, row: Option<Row>, v: Q) -> usize {
        self.atom.push(a);
        self.row.push(row);
        self.val.push(v);
        self.lo.push(None);
        self.hi.push(None);
        self.val.len() - 1
    }
    fn eval(&self, l: &Lin) -> O<Q> {
        let mut s = Q::int(l.c);
        for (a, k) in &l.t {
            let Some(v) = self.col.get(a) else { return Err(Over) };
            s = s.add(self.val[*v].mul(Q::int(*k))?)?;
        }
        Ok(s)
    }
    /// 今の解で成り立っているか
    fn holds(&self, f: &F) -> O<bool> {
        Ok(match f {
            F::True => true,
            F::False => false,
            F::Le(l) => self.eval(l)?.n <= 0,
            F::And(v) => {
                for f in v.iter() {
                    if !self.holds(f)? {
                        return Ok(false);
                    }
                }
                true
            }
            F::Or(v) => {
                for f in v.iter() {
                    if self.holds(f)? {
                        return Ok(true);
                    }
                }
                false
            }
        })
    }
    /// 一次式の、定数を除いた部分に当たる変数。
    fn name(&mut self, t: Vec<(Atom, i128)>) -> O<usize> {
        if let [(a, 1)] = t[..] {
            return Ok(self.col[&a]);
        }
        if let Some(v) = self.named.get(&t) {
            return Ok(*v);
        }
        let mut row: Row = vec![];
        for (a, k) in &t {
            let v = self.col[a];
            let k = Q::int(*k);
            row = match &self.row[v] {
                Some(r) => add_row(&row, r, k)?,
                None => add_row(&row, &vec![(v, Q::int(1))], k)?,
            };
        }
        let x = self.eval(&Lin { c: 0, t: t.clone() })?;
        let v = self.fresh(None, Some(row), x);
        self.named.insert(t, v);
        Ok(v)
    }
    /// `l <= 0` を仮定に足す。
    fn assume(&mut self, l: &Lin) -> O<Result<(), Clash>> {
        if l.t.is_empty() {
            return Ok(if l.c <= 0 { Ok(()) } else { Err(Clash) });
        }
        let g = l.t.iter().fold(0, |g, x| gcd(g, x.1)) * l.t[0].1.signum();
        let t: Vec<_> = l.t.iter().map(|x| (x.0, x.1 / g)).collect();
        self.facts.push(l.clone());
        let v = self.name(t)?;
        // g * v <= -c
        let c = l.c.checked_neg().ok_or(Over)?;
        if g > 0 { self.bound(v, true, c.div_euclid(g)) } else { self.bound(v, false, -(c.div_euclid(-g))) }
    }
    fn bound(&mut self, v: usize, upper: bool, k: i128) -> O<Result<(), Clash>> {
        let old = if upper { self.hi[v] } else { self.lo[v] };
        if old.is_some_and(|o| if upper { o <= k } else { o >= k }) {
            return Ok(Ok(()));
        }
        self.trail.push((v, upper, old));
        if upper {
            self.hi[v] = Some(k);
        } else {
            self.lo[v] = Some(k);
        }
        if let (Some(a), Some(z)) = (self.lo[v], self.hi[v])
            && a > z
        {
            return Ok(Err(Clash));
        }
        let c = self.val[v].cmp_int(k);
        if self.row[v].is_none() && c == (if upper { Ordering::Greater } else { Ordering::Less }) {
            self.set(v, Q::int(k))?;
        }
        Ok(Ok(()))
    }
    /// 基底でない変数の値を変える。
    fn set(&mut self, v: usize, x: Q) -> O<()> {
        let d = x.add(self.val[v].neg())?;
        self.val[v] = x;
        for i in 0..self.row.len() {
            if let Some(r) = &self.row[i]
                && let Some(k) = coef(r, v)
            {
                self.val[i] = self.val[i].add(k.mul(d)?)?;
            }
        }
        Ok(())
    }
    /// 範囲を全部満たす解を探す。無ければ `Clash`
    fn check(&mut self) -> O<Result<(), Clash>> {
        loop {
            // 番号の一番小さいものを選ぶと、必ず終わる
            let bad = (0..self.row.len()).filter(|i| self.row[*i].is_some()).find_map(|i| {
                if self.lo[i].is_some_and(|k| self.val[i].cmp_int(k).is_lt()) {
                    Some((i, true, self.lo[i].unwrap()))
                } else if self.hi[i].is_some_and(|k| self.val[i].cmp_int(k).is_gt()) {
                    Some((i, false, self.hi[i].unwrap()))
                } else {
                    None
                }
            });
            let Some((i, up, k)) = bad else { return Ok(Ok(())) };
            if self.steps == 0 {
                return Err(Steps);
            }
            self.steps -= 1;
            let r = self.row[i].as_ref().unwrap();
            let j = r.iter().find(|(j, q)| {
                let grow = (q.n > 0) == up;
                if grow { self.hi[*j].is_none_or(|h| self.val[*j].cmp_int(h).is_lt()) } else { self.lo[*j].is_none_or(|l| self.val[*j].cmp_int(l).is_gt()) }
            });
            let Some(&(j, q)) = j else { return Ok(Err(Clash)) };
            let d = Q::int(k).add(self.val[i].neg())?.mul(q.inv()?)?;
            let x = self.val[j].add(d)?;
            self.set(j, x)?;
            self.pivot(i, j, q)?;
        }
    }
    /// 基底の `i` と、そうでない `j` を入れ替える。
    fn pivot(&mut self, i: usize, j: usize, q: Q) -> O<()> {
        let r = self.row[i].take().unwrap();
        // i = q*j + 残り  →  j = i/q - 残り/q
        let k = q.inv()?;
        let mut n: Row = vec![];
        for (v, c) in r.iter().filter(|x| x.0 != j) {
            n.push((*v, c.mul(k)?.neg()));
        }
        let at = n.partition_point(|x| x.0 < i);
        n.insert(at, (i, k));
        for o in 0..self.row.len() {
            if let Some(r) = &self.row[o]
                && let Some(c) = coef(r, j)
            {
                let rest: Row = r.iter().filter(|x| x.0 != j).copied().collect();
                self.row[o] = Some(add_row(&rest, &n, c)?);
            }
        }
        self.row[j] = Some(n);
        Ok(())
    }
    fn undo(&mut self, mark: (usize, usize)) {
        for (v, upper, old) in self.trail.drain(mark.0..).rev() {
            if upper {
                self.hi[v] = old;
            } else {
                self.lo[v] = old;
            }
        }
        self.facts.truncate(mark.1);
    }
    /// 前の問いで使っただけの式を捨てる。残しておくと、計算のたびに全部直すことになる
    fn sweep(&mut self) {
        let (row, lo, hi) = (&mut self.row, &self.lo, &self.hi);
        self.named.retain(|_, v| {
            let idle = row[*v].is_some() && lo[*v].is_none() && hi[*v].is_none();
            if idle {
                row[*v] = None;
            }
            !idle
        });
    }
    fn mark(&self) -> (usize, usize) {
        (self.trail.len(), self.facts.len())
    }

    /// 条件を仮定に足す。「または」は後で考える。
    fn add(&mut self, f: &F, ors: &mut Vec<F>) -> O<Result<(), Clash>> {
        match f {
            F::True => {}
            F::False => return Ok(Err(Clash)),
            F::Le(l) => return self.assume(l),
            F::And(v) => {
                for f in v.iter() {
                    if let Err(c) = self.add(f, ors)? {
                        return Ok(Err(c));
                    }
                }
            }
            F::Or(_) => ors.push(f.clone()),
        }
        Ok(Ok(()))
    }
    /// 両立しないことを示せたか。false のときは、両立する解が `val` に残っている。
    /// 手数が足りないときは `Over`
    fn unsat(&mut self, ors: &[F], depth: usize) -> O<bool> {
        let mut extra = vec![];
        for _ in 0..(self.at.steps / 75).max(1) {
            if self.check()?.is_err() {
                return Ok(true);
            }
            // 今の解に合わない「または」を、場合の少ないものから
            let mut pick: Option<&F> = None;
            for f in ors.iter().chain(&extra) {
                let n = |f: &F| if let F::Or(v) = f { v.len() } else { 0 };
                if pick.is_none_or(|p| n(f) < n(p)) && !self.holds(f)? {
                    pick = Some(f);
                }
            }
            if let Some(f) = pick.cloned() {
                return self.split(&f, ors, &extra, depth);
            }
            if let Some(f) = self.lemma()? {
                if self.add(&f, &mut extra)?.is_err() {
                    return Ok(true);
                }
                continue;
            }
            // 整数でない解なら、その両側に分ける
            let frac = (0..self.val.len()).find(|i| self.atom[*i].is_some() && self.val[*i].d != 1);
            let Some(i) = frac else { return Ok(false) };
            let (a, n) = (Lin::atom(self.atom[i].unwrap()), self.val[i].n.div_euclid(self.val[i].d));
            let down = a.add_mul(&Lin::n(n), -1).ok_or(Over)?;
            let up = Lin::n(n + 1).add_mul(&a, -1).ok_or(Over)?;
            return self.split(&F::or(vec![F::Le(down), F::Le(up)]), ors, &extra, depth);
        }
        Err(Steps)
    }
    fn split(&mut self, f: &F, ors: &[F], extra: &[F], depth: usize) -> O<bool> {
        if depth > (self.at.steps / 125).min(2000) || self.steps == 0 {
            return Err(Steps);
        }
        self.steps -= 1;
        let F::Or(v) = f else { unreachable!() };
        for a in v.iter() {
            let mark = self.mark();
            let mut rest: Vec<F> = ors.iter().chain(extra).filter(|o| *o != f).cloned().collect();
            let done = match self.add(a, &mut rest) {
                Ok(Err(Clash)) => Ok(true),
                Ok(Ok(())) => self.unsat(&rest, depth + 1),
                Err(e) => Err(e),
            };
            self.undo(mark);
            if !done? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// 積などについて成り立つ条件のうち、今の解が破っているもの。
    fn lemma(&self) -> O<Option<F>> {
        let check = |f: F| -> O<Option<F>> { Ok(if self.holds(&f)? { None } else { Some(f) }) };
        for &(p, x, y) in &self.muls {
            let (p, a, z) = (Lin::atom(p), Lin::atom(x), Lin::atom(y));
            let want = self.eval(&a)?.mul(self.eval(&z)?)?;
            if self.eval(&p)? == want {
                continue;
            }
            // (a - la)(z - lz) >= 0 など、端どうしの組み合わせ
            let (ra, rz) = ((self.lo[self.col[&x]], self.hi[self.col[&x]]), (self.lo[self.col[&y]], self.hi[self.col[&y]]));
            for (m, n, flip) in [(ra.0, rz.0, false), (ra.1, rz.1, false), (ra.0, rz.1, true), (ra.1, rz.0, true)] {
                let (Some(m), Some(n)) = (m, n) else { continue };
                // m*z + n*a - m*n - p <= 0
                let l = m.checked_mul(n).and_then(|mn| Lin::n(-mn).add_mul(&z, m)?.add_mul(&a, n)?.add_mul(&p, -1)?.scale(if flip { -1 } else { 1 }));
                if let Some(l) = l
                    && let Some(f) = check(le0(l))?
                {
                    return Ok(Some(f));
                }
            }
            // 仮定に、0以上の数をかけたもの
            for (k, o) in [(x, y), (y, x)] {
                if self.lo[self.col[&o]].is_none_or(|l| l < 0) {
                    continue;
                }
                for f in self.facts.iter().filter(|f| f.t.iter().any(|t| t.0 == k)) {
                    if let Some(l) = self.times(f, o)
                        && let Some(f) = check(le0(l))?
                    {
                        return Ok(Some(f));
                    }
                }
            }
        }
        for (q, l, k) in &self.divs {
            // q = a / k で a + 残り <= 0 なら、k*q + 残り <= 0。整数なので、さらに詰められることがある
            let &[(a, 1)] = &l.t[..] else { continue };
            for f in self.facts.iter().filter(|f| f.t.contains(&(a, 1))) {
                let g = f.add_mul(&Lin::atom(a), -1).and_then(|f| f.add_mul(&Lin::atom(*q), *k)?.add_mul(&Lin::n(-l.c), 1));
                if let Some(g) = g
                    && let Some(f) = check(le0(tight(g)))?
                {
                    return Ok(Some(f));
                }
            }
        }
        for (i, (p, e)) in self.pows.iter().enumerate() {
            for (q, g) in &self.pows[i + 1..] {
                // e < g なら 2*2^e <= 2^g
                for (p, e, q, g) in [(p, e, q, g), (q, g, p, e)] {
                    let Some(d) = g.add_mul(e, -1) else { continue };
                    let f = F::or(vec![le0(d), F::Le(Lin::n(0).add_mul(&Lin::atom(*p), 2).unwrap().add_mul(&Lin::atom(*q), -1).unwrap())]);
                    if let Some(f) = check(f)? {
                        return Ok(Some(f));
                    }
                }
            }
        }
        for (r, a, z, or) in &self.ors {
            let r = Lin::atom(*r);
            let le = |a: &Lin, z: &Lin| a.add_mul(z, -1).map(le0);
            let mut v = vec![a.add_mul(z, 1).and_then(|s| le(&r, &s))];
            if *or {
                v.extend([le(a, &r), le(z, &r)]);
            }
            for (p, _) in &self.pows {
                // どちらも 2^k 未満なら、結果も 2^k 未満
                let p = Lin::atom(*p);
                let less = r.add_mul(&p, -1).and_then(|l| l.add_mul(&Lin::n(1), 1)).map(le0);
                v.push(le(&p, a).zip(le(&p, z)).zip(less).map(|((a, z), l)| F::or(vec![a, z, l])));
            }
            for f in v.into_iter().flatten() {
                if let Some(f) = check(f)? {
                    return Ok(Some(f));
                }
            }
        }
        Ok(None)
    }
    /// `f * o`。出てくる積が全部、もうあるときだけ
    fn times(&self, f: &Lin, o: Atom) -> Option<Lin> {
        let mut l = Lin::n(0).add_mul(&Lin::atom(o), f.c)?;
        for &(a, k) in &f.t {
            let p = self.at.index.get(&Def::Mul(a.min(o), a.max(o))).filter(|p| self.col.contains_key(p))?;
            l = l.add_mul(&Lin::atom(*p), k)?;
        }
        Some(l)
    }
}
/// 係数の公約数で割る。定数は、整数で成り立つ範囲で一番きつくする
fn tight(l: Lin) -> Lin {
    let g = l.t.iter().fold(0, |g, x| gcd(g, x.1));
    if g <= 1 {
        return l;
    }
    Lin { c: -(-l.c).div_euclid(g), t: l.t.into_iter().map(|x| (x.0, x.1 / g)).collect() }
}
fn coef(r: &Row, v: usize) -> Option<Q> {
    r.binary_search_by_key(&v, |x| x.0).ok().map(|i| r[i].1)
}
/// `a + k * b`
fn add_row(a: &Row, b: &Row, k: Q) -> O<Row> {
    let (mut out, mut i, mut j) = (Vec::with_capacity(a.len() + b.len()), 0, 0);
    while i < a.len() || j < b.len() {
        let (x, y) = (a.get(i).map_or(usize::MAX, |x| x.0), b.get(j).map_or(usize::MAX, |x| x.0));
        let mut q = ZERO;
        if x <= y {
            q = a[i].1;
            i += 1;
        }
        if y <= x {
            q = q.add(b[j].1.mul(k)?)?;
            j += 1;
        }
        if q.n != 0 {
            out.push((x.min(y), q));
        }
    }
    Ok(out)
}

/// 1つのことを示すのに使ってよい手数。今までの例では、一番難しいものでも76で済んでいる
pub const STEPS: usize = 3000;

/// 示せたか。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Yes,
    No,
    /// 手数が足りなくて、調べきれなかった
    Tired,
    /// 数が大きすぎて、調べきれなかった
    Big,
}

/// `known` のもとで、`goals` のそれぞれが成り立つと示せるか。
pub fn prove_each(at: &Atoms, known: &[F], goals: &[F]) -> Vec<Answer> {
    let mut out: Vec<Option<Answer>> = goals.iter().map(|g| if let F::True = g { Some(Answer::Yes) } else { None }).collect();
    if out.iter().all(Option::is_some) {
        return out.into_iter().map(Option::unwrap).collect();
    }
    if known.contains(&F::False) {
        return vec![Answer::Yes; goals.len()];
    }
    // 示したいことに関わる条件だけを集める
    let mut atoms = BTreeSet::new();
    goals.iter().for_each(|g| g.atoms(&mut atoms));
    if let [F::False] = goals {
        // 「わかっていること」そのものが両立しないかを聞かれている
        known.iter().for_each(|f| f.atoms(&mut atoms));
    }
    let sets: Vec<BTreeSet<Atom>> = known
        .iter()
        .map(|f| {
            let mut s = BTreeSet::new();
            f.atoms(&mut s);
            s
        })
        .collect();
    let mut used = vec![false; known.len()];
    loop {
        let n = atoms.len();
        for a in atoms.clone() {
            match &at.def[a as usize] {
                Def::Free => {}
                Def::Div(l, _) | Def::Pow2(l) => atoms.extend(l.t.iter().map(|x| x.0)),
                Def::Mul(a, b) => atoms.extend([*a, *b]),
                Def::BitOr(a, b, _) => atoms.extend(a.t.iter().chain(&b.t).map(|x| x.0)),
            }
        }
        for (u, s) in used.iter_mut().zip(&sets) {
            if !*u && !s.is_disjoint(&atoms) {
                *u = true;
                atoms.extend(s);
            }
        }
        if atoms.len() == n {
            break;
        }
    }
    let known: Vec<&F> = known.iter().zip(&used).filter(|x| *x.1).map(|x| x.0).collect();
    // 計算があふれたら、状態を作り直して続きから
    while prove_in(at, &known, goals, &atoms, &mut out).is_err() {}
    out.into_iter().map(|o| o.unwrap_or(Answer::No)).collect()
}
/// 仮定を全部入れた状態を作る。両立しなければ `None`
fn start<'a>(at: &'a Atoms, known: &[&F], atoms: &BTreeSet<Atom>) -> O<Option<(Core<'a>, Vec<F>)>> {
    let mut c = Core::new(at, atoms, at.steps);
    let mut ors = vec![];
    for &a in atoms {
        if let Def::Div(l, k) = &at.def[a as usize] {
            // k*q <= l <= k*q + k - 1
            let q = Lin::atom(a).scale(*k).ok_or(Over)?;
            let low = q.add_mul(l, -1).ok_or(Over)?;
            let high = l.add_mul(&q, -1).and_then(|x| x.add_mul(&Lin::n(k - 1), -1)).ok_or(Over)?;
            if c.assume(&low)?.is_err() || c.assume(&high)?.is_err() {
                return Ok(None);
            }
        }
    }
    for f in known {
        if c.add(f, &mut ors)?.is_err() {
            return Ok(None);
        }
    }
    Ok(Some((c, ors)))
}
/// 途中で計算があふれたら `Err`。そのとき `out` は、必ず1つ以上進んでいる
fn prove_in(at: &Atoms, known: &[&F], goals: &[F], atoms: &BTreeSet<Atom>, out: &mut [Option<Answer>]) -> Result<(), ()> {
    let (mut c, ors) = match start(at, known, atoms) {
        Ok(Some(x)) => x,
        r => {
            // 仮定が両立しないなら、何でも成り立つ
            out.iter_mut().for_each(|o| *o = o.or(Some(if r.is_ok() { Answer::Yes } else { Answer::Big })));
            return Ok(());
        }
    };
    // 1つ解が見つかれば、その解で成り立たないものは全部、示せないとわかる
    let drop = |c: &Core, out: &mut [Option<Answer>]| {
        for (o, g) in out.iter_mut().zip(goals) {
            if o.is_none() && c.holds(g).is_ok_and(|h| !h) {
                *o = Some(Answer::No);
            }
        }
    };
    let many = goals.len() > 1;
    for i in 0..goals.len() {
        if out[i].is_some() {
            continue;
        }
        c.steps = at.steps;
        let mark = c.mark();
        let mut rest = ors.clone();
        let r = match c.add(&goals[i].not(), &mut rest) {
            Ok(Err(Clash)) => Ok(true),
            Ok(Ok(())) => c.unsat(&rest, 0),
            Err(e) => Err(e),
        };
        out[i] = Some(match r {
            Ok(true) => Answer::Yes,
            Ok(false) => Answer::No,
            Err(Steps) => Answer::Tired,
            Err(Over) => Answer::Big,
        });
        if r == Err(Over) {
            return Err(());
        }
        if (r, many) == (Ok(false), true) {
            drop(&c, out);
        }
        c.undo(mark);
        c.sweep();
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// 小さな範囲を総当たりして、「示せた」が本当に正しいかを確かめる
    #[test]
    fn brute_force() {
        let mut seed = 1u64;
        let mut r = |n: i128| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed >> 11) as i128 % n
        };
        let (mut yes, mut truth) = (0, 0);
        for round in 0..8000 {
            // 半分では、2 の何乗かと、ビットごとの計算も混ぜる
            let bits = round % 2 == 1;
            let mut at = Atoms::new(STEPS);
            for _ in 0..3 {
                let lo = r(5) - if bits { 0 } else { 2 };
                at.free(Some(lo), Some(lo + r(4)));
            }
            let base = Lin { c: r(5), t: vec![(0, 1), (1, 1 + r(2))] };
            at.get(Def::Div(base.clone(), 2 + r(3)));
            at.get(Def::Mul(r(2) as Atom, 2));
            if bits {
                at.get(Def::Pow2(Lin::atom(1)));
                at.get(Def::Pow2(Lin { c: r(3), t: vec![(2, 1)] }));
                at.get(Def::BitOr(Lin::atom(0), Lin { c: r(3), t: vec![(1, 1)] }, r(2) == 0));
            }
            let n = at.def.len();
            let mut atom = |k: usize| -> F {
                let mut l = Lin::n(r(13) - 6);
                for _ in 0..k {
                    l = l.add_mul(&Lin::atom(r(n as i128) as Atom), r(7) - 3).unwrap();
                }
                le0(l)
            };
            let mut known = vec![];
            for _ in 0..3 {
                known.push(F::or(vec![atom(2), atom(1), atom(2).not()]));
                known.push(atom(3));
            }
            let goals: Vec<F> = (0..4).map(|i| if i % 2 == 0 { atom(2) } else { F::and(vec![atom(1), F::or(vec![atom(2), atom(1)])]) }).collect();
            let got = prove_each(&at, &known, &goals);
            // 総当たり
            let mut real = vec![true; goals.len()];
            let (lo, hi): (Vec<_>, Vec<_>) = (0..3).map(|i| (at.lo[i].unwrap(), at.hi[i].unwrap())).unzip();
            for a in lo[0]..=hi[0] {
                for b in lo[1]..=hi[1] {
                    for c in lo[2]..=hi[2] {
                        let mut v = vec![a, b, c];
                        let ev = |l: &Lin, v: &[i128]| l.c + l.t.iter().map(|x| x.1 * v[x.0 as usize]).sum::<i128>();
                        for d in &at.def[3..] {
                            v.push(match d {
                                Def::Div(l, k) => ev(l, &v).div_euclid(*k),
                                Def::Mul(x, y) => v[*x as usize] * v[*y as usize],
                                Def::Pow2(l) => 1 << ev(l, &v),
                                Def::BitOr(x, y, or) => {
                                    let (x, y) = (ev(x, &v), ev(y, &v));
                                    if *or { x | y } else { x ^ y }
                                }
                                Def::Free => unreachable!(),
                            });
                        }
                        fn holds(f: &F, v: &[i128], ev: &dyn Fn(&Lin, &[i128]) -> i128) -> bool {
                            match f {
                                F::True => true,
                                F::False => false,
                                F::Le(l) => ev(l, v) <= 0,
                                F::And(x) => x.iter().all(|f| holds(f, v, ev)),
                                F::Or(x) => x.iter().any(|f| holds(f, v, ev)),
                            }
                        }
                        if known.iter().all(|f| holds(f, &v, &ev)) {
                            for (t, g) in real.iter_mut().zip(&goals) {
                                *t &= holds(g, &v, &ev);
                            }
                        }
                    }
                }
            }
            for ((g, t), f) in got.iter().zip(&real).zip(&goals) {
                let g = *g == Answer::Yes;
                assert!(!g || *t, "示せないはずのものを示した: {known:?} => {f:?}");
                if !bits {
                    yes += g as usize;
                    truth += *t as usize;
                }
            }
        }
        // 正しいもののうち、示せた割合
        assert!(yes * 100 >= truth * 97, "{yes} / {truth}");
    }
}
