//! 実行せずに、添字の範囲外・桁あふれ・ゼロ除算などが起きないことを示す。
//!
//! 読む順番: この説明 → `value` (値と状態) → `eval` (式を1つずつ) → `cycle` (ループ) → `spec` (関数をまたぐ推論) → `solve` (証明器)
//!
//! 1. 関数の本体を、値を記号にしたまま上から順に追う。`if` の中では、その条件も「わかっていること」に入れる
//! 2. 添字などの所で「範囲に収まるか」を証明器に聞く
//! 3. ループでは「何周しても成り立つこと」の候補を機械的に並べ、崩れたものを消していく
//!
//! 4. 引数と戻り値の条件も、同じやり方で見つける (`spec`)

mod cycle;
mod effect;
mod eval;
mod solve;
mod spec;
mod value;

use crate::ast::Op;
use crate::diag::Span;
use crate::hir::*;
pub use solve::{Answer, STEPS};
use spec::{Req, Spec, What};
use std::cell::RefCell;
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
    /// 呼び出しなら、条件を求めている関数の名前と、その中の場所
    pub from: Option<(String, Span)>,
    /// 調べた結果。`Tired` なら、条件が足りないのではなく、調べきれなかった
    pub answer: Answer,
}

type Sites = BTreeMap<(u32, u32, Kind), Site>;
type Specs = Vec<RefCell<Spec>>;
type Seen = HashMap<*const H, HashSet<cycle::Cand>>;

/// プログラム全体を調べる。
pub fn prove(p: &Program) -> Vec<Site> {
    let eff = effect::effects(p);
    let mut all = vec![0, 1];
    p.funcs.iter().for_each(|f| literals(&f.body, &mut all));
    p.lambdas.iter().for_each(|l| literals(&l.body, &mut all));
    let all = pick_consts(all);
    let specs: Specs = p.funcs.iter().map(|_| RefCell::default()).collect();
    // どこから呼ばれるかわからない関数では、引数のことは何も言えない
    let mut open = spec::escaped(p);
    open.push(p.main);
    for f in &open {
        specs[*f].borrow_mut().pre = Some(vec![]);
    }
    let cx = |f: usize| Cx::new(p, f, &eff, &specs, &all);
    let reached = |f: &usize| specs[*f].borrow().pre.is_some();

    // 引数と戻り値の条件を、崩れなくなるまで絞る
    let mut order: Vec<usize> = (0..p.funcs.len()).collect();
    order.sort_by_key(|f| *f != p.main);
    let calls: Vec<Vec<usize>> = p.funcs.iter().map(|f| spec::callees(p, &f.body)).collect();
    // 前に調べたときに使った条件の数。条件は減るだけなので、数が同じなら中身も同じ
    let input = |f: usize| -> Vec<Option<usize>> {
        let post = calls[f].iter().map(|g| specs[*g].borrow().post.as_ref().map(Vec::len));
        post.chain([specs[f].borrow().pre.as_ref().map(Vec::len)]).collect()
    };
    let mut done: Vec<Option<Vec<Option<usize>>>> = vec![None; p.funcs.len()];
    let mut seen: Vec<Seen> = p.funcs.iter().map(|_| Seen::new()).collect();
    for round in 0.. {
        let mut changed = false;
        for f in order.iter().copied().filter(|f| reached(f)) {
            let now = input(f);
            if done[f].as_ref() == Some(&now) {
                continue;
            }
            done[f] = Some(now);
            changed = true;
            let mut c = cx(f);
            c.seen = std::mem::take(&mut seen[f]);
            c.function(&[]);
            seen[f] = c.seen;
        }
        if !changed {
            break;
        }
        if round == 40 {
            // 時間がかかりすぎるときは、条件なしとして調べ直す
            for s in &specs {
                let mut s = s.borrow_mut();
                (s.pre, s.post) = (s.pre.as_ref().map(|_| vec![]), s.post.as_ref().map(|_| vec![]));
            }
        }
    }

    // 示せない所があれば、足りない条件を呼ぶ側に求めて、調べ直す
    let mut sites: Vec<Sites> = vec![];
    for _ in 0..8 {
        sites.clear();
        let mut asked = false;
        for f in 0..p.funcs.len() {
            if !reached(&f) {
                sites.push(Sites::new());
                continue;
            }
            let mut c = cx(f);
            c.report = true;
            if specs[f].borrow().req.is_empty() {
                c.seen = seen[f].clone();
            }
            c.function(&[]);
            if !open.contains(&f) {
                let mut new = std::mem::take(&mut c.wants);
                let old = specs[f].borrow().req.clone();
                new.retain(|r| !old.contains(r));
                if new.is_empty() {
                    // まず、ほかの条件に頼らずに済むものを探す
                    new = wish(&cx, f, &c.sites, true);
                    if new.is_empty() {
                        new = wish(&cx, f, &c.sites, false);
                    }
                }
                asked |= !new.is_empty();
                specs[f].borrow_mut().req.extend(new);
            }
            sites.push(c.sites);
        }
        if !asked {
            break;
        }
    }

    let mut all = Sites::new();
    for (k, s) in sites.into_iter().flatten() {
        // 型の引数ごとに作った関数は、全部で示せたときだけ「示せた」とする
        let old = all.entry(k).or_insert_with(|| s.clone());
        if old.ok && !s.ok {
            *old = s;
        }
    }
    all.into_values().collect()
}
/// 引数の式としては書けない条件のうち、あれば示せるようになるものを1つずつ試して探す。
/// 「配列のどの要素も n 未満」など
fn wish<'a>(cx: &dyn Fn(usize) -> Cx<'a>, f: usize, sites: &Sites, alone: bool) -> Vec<Req> {
    // 桁あふれは、大きさを絞りすぎる変な条件が見つかるので、対象にしない
    let mut left: Vec<&Site> = sites.values().filter(|s| !s.ok && s.answer != Answer::Tired && matches!(s.kind, Kind::Index | Kind::Range | Kind::Len)).collect();
    if left.is_empty() {
        return vec![];
    }
    let mut out = vec![];
    let look = |extra: &[cycle::Cand]| {
        let mut c = cx(f);
        (c.report, c.alone) = (true, alone);
        c.function(extra);
        c
    };
    // 条件を足さなくても示せている所
    let base: Vec<Site> = look(&[]).sites.into_values().filter(|s| s.ok).collect();
    let mut first = cx(f);
    first.alone = alone;
    for (w, text) in first.wishes().into_iter().take(300) {
        let c = look(std::slice::from_ref(&w));
        let (name, now) = (c.f.name.clone(), c.sites);
        let ok = |s: &Site| now.get(&(s.span.lo, s.span.hi, s.kind)).is_some_and(|s| s.ok);
        // ほかの所が示せなくなるなら、そこで行き止まりになって「示せた」ことになっただけ
        if !base.iter().all(ok) {
            continue;
        }
        let solved = |s: &&Site| ok(s);
        if let Some(s) = left.iter().find(|s| solved(s)) {
            let from = s.from.clone().unwrap_or((name, s.span));
            out.push(Req { what: What::Cand(w, text), kind: s.kind, from });
            left.retain(|s| !solved(s));
        }
        if left.is_empty() {
            break;
        }
    }
    out
}

/// 1つの関数を調べている途中の、全部の状態。
struct Cx<'a> {
    p: &'a Program,
    f: &'a FuncH,
    id: usize,
    eff: &'a effect::Effects,
    specs: &'a Specs,
    at: solve::Atoms,
    /// 結果を記録するか。ループの候補を絞っている間や、`else` で受ける式の中では記録しない
    report: bool,
    /// 関数をまたぐ条件を確かめるか。ループの候補を絞っている間は確かめない
    live: bool,
    /// 引数について、どの呼び出しでも成り立つことを使わないか
    alone: bool,
    /// クロージャの中なら1以上
    inside: usize,
    sites: Sites,
    /// 呼ぶ側に求めたいこと
    wants: Vec<Req>,
    /// 関数に入った時点の状態と、そこで仮定したこと
    entry: Option<St>,
    start: Known,
    /// 関数の中に出てくる数と、プログラム全体に出てくる数。候補の相手に使う
    consts: Vec<i128>,
    all_consts: &'a [i128],
    loops: Vec<Frame>,
    /// 同じ式の結果は、同じ値にする
    same: HashMap<(Op, solve::Lin, solve::Lin), solve::Lin>,
    /// ループごとに、前に調べたときに残った候補。外側の仮定は弱くなる一方なので、一度消えたものは調べ直さない。
    /// 残ったものは毎回確かめるので、正しさには影響しない
    seen: Seen,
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
    fn new(p: &'a Program, id: usize, eff: &'a effect::Effects, specs: &'a Specs, all_consts: &'a [i128]) -> Self {
        let f = &p.funcs[id];
        let mut consts = vec![0, 1];
        literals(&f.body, &mut consts);
        let mut at = solve::Atoms::new(p.steps);
        assert_eq!(at.free(Some(0), Some(MAX_STEPS)), CLOCK);
        Cx {
            p,
            f,
            id,
            eff,
            specs,
            at,
            report: false,
            live: true,
            alone: false,
            inside: 0,
            sites: Sites::new(),
            wants: vec![],
            entry: None,
            start: Known::default(),
            consts: pick_consts(consts),
            all_consts,
            loops: vec![],
            same: HashMap::new(),
            seen: HashMap::new(),
            mods: HashMap::new(),
        }
    }
    /// 関数を1つ調べる。`extra` は、試しに仮定する引数の条件
    fn function(&mut self, extra: &[cycle::Cand]) {
        let mut st = self.enter(extra);
        let H::Block(v) = &self.f.body else { unreachable!("関数の本体") };
        // 引数に書いた条件。守れない呼び出しがあれば、そちらに求める
        for h in &v[..self.f.pre] {
            let v = self.eval(&mut st, h);
            if let H::HasLen(a, ..) | H::InRange(a, ..) = h
                && let H::Read(Place { root: Root::Slot(i, _), .. }) = **a
            {
                st.env.insert(i, v);
            }
        }
        let mut v = UNKNOWN;
        let H::Block(hs) = &self.f.body else { unreachable!() };
        for h in &hs[self.f.pre..] {
            v = self.eval(&mut st, h);
        }
        self.leave(&st, v);
    }
    /// `goal` を示せるかを記録する。調べた後は、成り立つとしてよい。
    /// 示せない所も実行時には調べるので、通り過ぎたなら成り立っている
    fn check(&mut self, st: &mut St, kind: Kind, span: Span, goal: solve::F) {
        self.check_for(st, kind, span, goal, None);
    }
    /// `why` は、呼び出しのときに、条件を求めている所と、条件の説明
    fn check_for(&mut self, st: &mut St, kind: Kind, span: Span, goal: solve::F, why: Option<(&(String, Span), Option<String>)>) {
        if self.report && !st.dead && (goal != solve::F::True || why.is_some()) {
            let a = solve::prove_each(&self.at, &st.known.list(), std::slice::from_ref(&goal))[0];
            let ok = a == Answer::Yes;
            let (from, text) = why.map_or((None, None), |(f, t)| (Some(f.clone()), t));
            if !ok {
                let parts = match &goal {
                    solve::F::And(v) => v.iter().filter(|f| !self.prove(st, f)).cloned().collect(),
                    f => vec![f.clone()],
                };
                for g in parts {
                    if let Some(what) = self.lift(st, &g) {
                        let r = Req { what, kind, from: from.clone().unwrap_or((self.f.name.clone(), span)) };
                        if !self.wants.contains(&r) {
                            self.wants.push(r);
                        }
                    }
                }
            }
            let need = if ok { None } else { self.show(st, &goal).or(text) };
            let s = self.sites.entry((span.lo, span.hi, kind)).or_insert(Site { span, kind, ok: true, need: None, from: None, answer: a });
            if s.ok && !ok {
                (s.ok, s.need, s.from, s.answer) = (false, need, from, a);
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
        solve::prove_each(&self.at, &st.known.list(), goals).into_iter().map(|a| a == Answer::Yes).collect()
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
/// 候補の相手にする数を、多すぎないように選ぶ。小さいものと、大きいもの
fn pick_consts(mut v: Vec<i128>) -> Vec<i128> {
    v.sort_by_key(|n| (n.unsigned_abs(), *n < 0));
    v.dedup();
    if v.len() > 24 {
        v.drain(16..v.len() - 8);
    }
    v
}
fn literals(h: &H, out: &mut Vec<i128>) {
    if let H::Const(crate::run::Value::Int(n)) = h {
        out.push(*n);
    }
    h.kids(&mut |h| literals(h, out));
}
