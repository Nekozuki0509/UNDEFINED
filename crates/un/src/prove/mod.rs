//! 実行せずに、添字の範囲外・桁あふれ・ゼロ除算などが起きないことを示す。
//!
//! 読む順番: この説明 → `value` (値と状態) → `eval` (式を1つずつ) → `cycle` (ループ) → `solve` (証明器)
//!
//! 1. 関数の本体を、値を記号にしたまま上から順に追う。`if` の中では、その条件も「わかっていること」に入れる
//! 2. 添字などの所で「範囲に収まるか」を証明器に聞く
//! 3. ループでは「何周しても成り立つこと」の候補を機械的に並べ、崩れたものを消していく
//!
//! 今は関数を1つずつ調べる。引数の条件や戻り値の条件は、まだ推論しない。

mod cycle;
mod effect;
mod eval;
mod solve;
mod value;

use crate::ast::Op;
use crate::diag::Span;
use crate::hir::*;
use std::collections::{BTreeMap, HashMap, HashSet};
use value::*;

/// 何を示すか。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Index,
    Zero,
    Over,
    /// `usize<0..n>` の範囲
    Range,
    /// 配列の長さ
    Len,
    /// `Option` の中身がある
    Some,
    Key,
    Type,
}
impl Kind {
    pub fn name(self) -> &'static str {
        match self {
            Kind::Index => "添字",
            Kind::Zero => "ゼロ除算",
            Kind::Over => "桁あふれ",
            Kind::Range => "範囲",
            Kind::Len => "長さ",
            Kind::Some => "値の有無",
            Kind::Key => "キー",
            Kind::Type => "型",
        }
    }
}

/// 示す所の1つ。
#[derive(Clone, Debug)]
pub struct Site {
    pub span: Span,
    pub kind: Kind,
    pub ok: bool,
    /// 示せなかったとき、足りない条件。変数の名前で書けるときだけ
    pub need: Option<String>,
}

/// プログラム全体を調べる。
pub fn prove(p: &Program) -> Vec<Site> {
    let eff = effect::effects(p);
    let mut all: BTreeMap<(u32, u32, Kind), Site> = BTreeMap::new();
    for f in &p.funcs {
        let mut c = Cx::new(p, f, &eff);
        c.function();
        // 型の引数ごとに作った関数は、全部で示せたときだけ「示せた」とする
        for (k, s) in c.sites {
            let old = all.entry(k).or_insert_with(|| s.clone());
            if old.ok && !s.ok {
                *old = s;
            }
        }
    }
    all.into_values().collect()
}

/// 1つの関数を調べている途中の、全部の状態。
struct Cx<'a> {
    p: &'a Program,
    f: &'a FuncH,
    eff: &'a effect::Effects,
    at: solve::Atoms,
    /// 結果を記録するか。ループの候補を絞っている間や、`else` で受ける式の中では記録しない
    report: bool,
    sites: BTreeMap<(u32, u32, Kind), Site>,
    /// 関数の中に出てくる数。候補の相手に使う
    consts: Vec<i128>,
    loops: Vec<Frame>,
    /// 同じ式の結果は、同じ値にする
    same: HashMap<(Op, solve::Lin, solve::Lin), solve::Lin>,
    /// ループごとに、前に調べたときに残った候補。外側の仮定は弱くなる一方なので、一度消えたものは調べ直さない。
    /// 残ったものは毎回確かめるので、正しさには影響しない
    seen: HashMap<*const H, HashSet<cycle::Cand>>,
    mods: HashMap<*const H, std::rc::Rc<effect::Mods>>,
}

/// ループを1周する間に、途中で抜けた状態。
#[derive(Default)]
struct Frame {
    id: usize,
    brk: Vec<(St, V)>,
    cont: Vec<St>,
}

impl<'a> Cx<'a> {
    fn new(p: &'a Program, f: &'a FuncH, eff: &'a effect::Effects) -> Self {
        let mut consts = vec![];
        literals(&f.body, &mut consts);
        consts.extend([0, 1]);
        consts.sort_by_key(|n| (n.unsigned_abs(), *n < 0));
        consts.dedup();
        consts.truncate(24);
        let mut at = solve::Atoms::default();
        assert_eq!(at.free(Some(0), Some(MAX_STEPS)), CLOCK);
        Cx { p, f, eff, at, report: false, sites: BTreeMap::new(), consts, loops: vec![], same: HashMap::new(), seen: HashMap::new(), mods: HashMap::new() }
    }
    fn function(&mut self) {
        let clock = self.at.free(Some(0), Some(MAX_STEPS));
        let mut st = St::new(solve::Lin::atom(clock));
        for i in 0..self.f.params {
            let v = self.fresh(&self.f.tys[i].clone());
            st.env.insert(i, v);
        }
        let H::Block(v) = &self.f.body else { unreachable!("関数の本体") };
        self.report = true;
        // 引数の条件。本当は呼ぶ側の責任だが、まだ呼ぶ側に伝えていない
        for h in &v[..self.f.pre] {
            let v = self.eval(&mut st, h);
            if let H::HasLen(a, ..) | H::InRange(a, ..) = h
                && let H::Read(Place { root: Root::Slot(i, _), .. }) = **a
            {
                st.env.insert(i, v);
            }
        }
        for h in &v[self.f.pre..] {
            self.eval(&mut st, h);
        }
    }
    /// `goal` を示せるかを記録する。調べた後は、成り立つとしてよい。
    /// 示せない所も実行時には調べるので、通り過ぎたなら成り立っている
    fn check(&mut self, st: &mut St, kind: Kind, span: Span, goal: solve::F) {
        if self.report && !st.dead && goal != solve::F::True {
            let ok = self.prove(st, &goal);
            let need = if ok { None } else { self.show(st, &goal) };
            let s = self.sites.entry((span.lo, span.hi, kind)).or_insert(Site { span, kind, ok: true, need: None });
            if s.ok && !ok {
                (s.ok, s.need) = (false, need);
            }
        }
        st.assume(goal);
    }
    fn prove(&self, st: &St, goal: &solve::F) -> bool {
        self.prove_each(st, std::slice::from_ref(goal))[0]
    }
    fn prove_each(&self, st: &St, goals: &[solve::F]) -> Vec<bool> {
        if st.dead {
            return vec![true; goals.len()];
        }
        if goals.is_empty() {
            return vec![];
        }
        solve::prove_each(&self.at, &st.known.list(), goals)
    }

    // ---- エラーに出す文 ----
    /// 条件を、ソースの変数の名前で書く。名前の無い値があれば `None`
    fn show(&self, st: &St, f: &solve::F) -> Option<String> {
        let mut names: HashMap<solve::Atom, String> = HashMap::new();
        for (i, v) in &st.env {
            let n = &self.f.names[*i];
            if !n.is_empty() {
                name_atoms(v, n.clone(), &mut names);
            }
        }
        for (i, d) in self.at.def.iter().enumerate() {
            if let solve::Def::Mul(a, b) = d
                && let (Some(x), Some(y)) = (names.get(a), names.get(b))
            {
                let s = format!("{x} * {y}");
                names.insert(i as solve::Atom, s);
            }
        }
        // 「0以上」など、型からわかることは書かない
        let parts = match f {
            solve::F::And(v) => v.iter().filter(|f| !self.prove(st, f)).collect(),
            f => vec![f],
        };
        let v: Option<Vec<String>> = parts.into_iter().map(|f| show_f(f, &names)).collect();
        v.filter(|v| !v.is_empty()).map(|v| v.join(" かつ "))
    }
}
fn show_f(f: &solve::F, names: &HashMap<solve::Atom, String>) -> Option<String> {
    let solve::F::Le(l) = f else {
        let solve::F::Or(v) = f else { return None };
        return v.iter().map(|f| show_f(f, names)).collect::<Option<Vec<_>>>().map(|v| v.join(" または "));
    };
    let side = |neg: bool| -> Option<Vec<String>> {
        l.t.iter()
            .filter(|x| (x.1 < 0) == neg)
            .map(|(a, k)| {
                let n = names.get(a)?;
                Some(if k.abs() == 1 { n.clone() } else { format!("{} * {n}", k.abs()) })
            })
            .collect()
    };
    // 128ビットに収まるかの境目は、数で見せてもわからない
    if l.c.abs() > solve::BIG / 2 {
        return None;
    }
    // a + c <= z
    let (mut a, mut z, mut c) = (side(false)?, side(true)?, l.c);
    let mut op = "<=";
    if a.is_empty() && c > 0 {
        // c <= z は、そのまま読める
    } else if c > 0 {
        c -= 1;
        op = "<";
    }
    let lone = |n: i128, v: &mut Vec<String>| {
        if n != 0 || v.is_empty() {
            v.push(n.to_string());
        }
    };
    if z.is_empty() || c < 0 {
        lone(-c, &mut z);
        lone(0, &mut a);
    } else {
        lone(c, &mut a);
    }
    Some(format!("{} {op} {}", a.join(" + "), z.join(" + ")))
}

fn name_atoms(v: &V, n: String, out: &mut HashMap<solve::Atom, String>) {
    let mut put = |l: &solve::Lin, n: String| {
        if let ([(a, 1)], 0) = (&l.t[..], l.c) {
            out.entry(*a).or_insert(n);
        }
    };
    match v {
        V::Int(l) => put(l, n),
        V::Arr(l, _) | V::Str(l) => put(l, format!("{n}.len")),
        V::Tup(v) => v.iter().enumerate().for_each(|(i, v)| name_atoms(v, format!("{n}.{i}"), out)),
        _ => {}
    }
}
fn literals(h: &H, out: &mut Vec<i128>) {
    if let H::Const(crate::run::Value::Int(n)) = h {
        out.push(*n);
    }
    h.kids(&mut |h| literals(h, out));
}
