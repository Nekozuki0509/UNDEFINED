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
mod inv;
mod eval;
mod solve;
mod spec;
mod value;

use crate::ast::Op;
use crate::diag::{Error, Span};
use crate::hir::*;
pub use solve::{Answer, STEPS};
use spec::{Req, Spec, What};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use value::*;
pub use value::MAX_STEPS;

/// 何を示すか。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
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
    /// 終わりのある範囲
    End,
    /// 小数を整数に変えられる
    Float,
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
            Kind::End => "範囲の終わり",
            Kind::Float => "小数",
        }
    }
}

/// 条件を求めている関数の名前と、その中の場所
#[derive(Clone, Debug)]
pub struct Origin {
    pub name: String,
    pub at: Span,
    /// そこへ着くまでの呼び出し。`at` に近いものが先
    pub via: Vec<Span>,
}
/// 同じ所なら、どの道から来ても同じ条件
impl PartialEq for Origin {
    fn eq(&self, o: &Origin) -> bool {
        self.name == o.name && self.at == o.at
    }
}
impl Origin {
    fn through(mut self, call: Span) -> Origin {
        if self.via.len() < 8 && !self.via.contains(&call) {
            self.via.push(call);
        }
        self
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
    pub from: Option<Origin>,
    /// 調べた結果。`Tired` なら、条件が足りないのではなく、調べきれなかった
    pub answer: Answer,
}

type Sites = BTreeMap<(u32, u32, Kind), Site>;
type Specs = Vec<RefCell<Spec>>;
type Seen = HashMap<*const H, HashSet<cycle::Cand>>;

impl Site {
    /// 示せなかったことを伝える文。
    pub fn error(&self, steps: usize) -> Error {
        let (msg, fix) = match self.kind {
            Kind::Index => ("添字が範囲の中だと示せません", "v[i] else { .. } で受けるか、前に assert(i < v.len); と書きます"),
            Kind::Zero => ("割る数が 0 でないと示せません", "前に if や assert(x != 0); で確かめます"),
            Kind::Over => ("結果が型に収まると示せません", "x = x + y else { .. } のように受けるか、止まる計算 +| -| *| か、一周する計算 +% -% *% を使います"),
            Kind::Range => ("範囲に入ると示せません", "else { .. } で受けるか、前に assert(..); で確かめます"),
            Kind::Len => ("配列の長さが合うと示せません", "前に assert(v.len == n); のように確かめます"),
            Kind::Some => ("値があると示せません", "else { .. } で受けます"),
            Kind::Key => ("このキーがあると示せません", "m[k] else { .. } で受けるか、m.contains(k) で確かめてから使います"),
            Kind::End => ("終わりの無い範囲なので、止まりません", "0..n のように、終わりを書きます"),
            Kind::Float => ("この小数を、整数に変えられると示せません", "x as i64 else { .. } のように受けます。大きすぎる数や、数でないもの (NaN) は変えられません"),
            Kind::Type => ("この型の値だと示せません", "else { .. } で受けるか、match で分けます"),
        };
        let mut help = vec![];
        match self.answer {
            Answer::Tired => help.push(format!("条件が複雑すぎて、調べきれませんでした。@file prove_steps({}); のように、手数を増やせます", steps * 10)),
            Answer::Big => help.push("数が大きくなりすぎて、調べきれませんでした。入力などの範囲を書くと、示せることがあります".into()),
            _ => {}
        }
        help.extend(self.need.as_ref().map(|n| format!("足りないこと: {n}")));
        let mut from = vec![];
        match &self.from {
            Some(f) => {
                from.extend(f.via.iter().rev().map(|s| (String::new(), *s)));
                from.push((String::new(), f.at));
                from[0].0 = format!("{} の中で要ります:", f.name);
            }
            None => help.push(fix.into()),
        }
        Error { span: self.span, msg: msg.into(), help: Some(help.join("\n    ")).filter(|h| !h.is_empty()), via: vec![], why: None, from }
    }
}

/// 調べた結果。
pub struct Report {
    pub sites: Vec<Site>,
    /// 一度も呼ばれないので、調べていない関数
    pub idle: Vec<Written>,
    /// 作った関数ごとに、呼ばれることがあるか
    pub reached: Vec<bool>,
    /// 結果がいつも同じ条件
    pub always: Vec<(Span, bool)>,
    /// 中が失敗しないので、要らない `else`
    pub needless: Vec<Span>,
    /// 必ず失敗する `assert`
    pub fails: Vec<Span>,
    /// 必ず成り立ち、消しても何も示せなくならない `assert`
    pub holds: Vec<Span>,
    /// 上のうち、今の呼び出し方だから成り立つもの。呼び方が変われば、要るかもしれない
    pub by_calls: HashSet<Span>,
}
/// 警告のために調べること。どの回でも成り立ったものだけが残る
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Mark {
    True(Span),
    False(Span),
    Else(Span),
    Fail(Span),
    Hold(Span),
}
/// 示せなかった所を、エラーにする。
pub fn errors(p: &Program, r: &Report) -> Vec<Error> {
    if p.allow_panic {
        return vec![];
    }
    let fails = r.fails.iter().map(|s| Error { span: *s, msg: "この assert は、必ず失敗します".into(), help: Some("ここには来ないはずなら、unreachable() と書きます".into()), via: vec![], why: None, from: vec![] });
    r.sites.iter().filter(|s| !s.ok).map(|s| s.error(p.steps)).chain(fails).collect()
}

/// プログラム全体を調べる。
pub fn prove(p: &Program) -> Report {
    let mut r = prove_without(p, &HashSet::new());
    // 証明の手がかりになっている assert もある。消したつもりで調べ直して、示せていた所が全部残るものだけにする
    let good: Vec<_> = r.sites.iter().filter(|s| s.ok).map(|s| (s.span, s.kind)).collect();
    let fine = |skip: &HashSet<Span>| {
        let now: HashSet<_> = prove_without(p, skip).sites.iter().filter(|s| s.ok).map(|s| (s.span, s.kind)).collect();
        good.iter().all(|s| now.contains(s))
    };
    let all: HashSet<Span> = r.holds.iter().copied().collect();
    if !all.is_empty() && !fine(&all) {
        let mut skip = HashSet::new();
        // 多すぎるときは、残りは要るものとしておく
        for s in r.holds.iter().take(20) {
            skip.insert(*s);
            if !fine(&skip) {
                skip.remove(s);
            }
        }
        r.holds.retain(|s| skip.contains(s));
    }
    r
}
/// `skip` の `assert` は、書いていないものとして調べる
fn prove_without(p: &Program, skip: &HashSet<Span>) -> Report {
    let eff = effect::effects(p);
    let mut all = vec![0, 1];
    p.funcs.iter().for_each(|f| literals(&f.body, &mut all));
    p.lambdas.iter().for_each(|l| literals(&l.body, &mut all));
    let all = pick_consts(all);
    let specs: Specs = p.funcs.iter().map(|_| RefCell::default()).collect();
    // 誰が呼ぶかわからないので、引数については何も決めつけない
    p.implied.iter().chain([&p.main]).for_each(|f| specs[*f].borrow_mut().pre = Some(vec![]));
    let values = spec::escaped(p);
    let invs = inv::Invs::new(p);
    let cx = |f: usize| Cx::new(p, f, &eff, &specs, &invs, &all, &values, skip);
    let reached = |f: &usize| specs[*f].borrow().pre.is_some();

    // 引数と戻り値の条件を、崩れなくなるまで絞る
    let mut order: Vec<usize> = (0..p.funcs.len()).collect();
    order.sort_by_key(|f| *f != p.main);
    let calls: Vec<Vec<usize>> = p.funcs.iter().map(|f| spec::callees(p, &f.body, &values)).collect();
    // 前に調べたときに使った条件の数。条件は減るだけなので、数が同じなら中身も同じ
    let input = |f: usize| -> Vec<Option<usize>> {
        let post = calls[f].iter().map(|g| specs[*g].borrow().post.as_ref().map(Vec::len));
        post.chain([specs[f].borrow().pre.as_ref().map(Vec::len)]).chain(invs.sizes()).collect()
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
            invs.clear();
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
            if f != p.main && !p.implied.contains(&f) {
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
    // 警告を調べる。関数だけを見て言えることと、今の呼び出し方も使えば言えることを分ける
    let mut look = |alone: bool| -> HashSet<Mark> {
        let mut marks: HashMap<Mark, bool> = HashMap::new();
        for f in (0..p.funcs.len()).filter(reached) {
            let mut c = cx(f);
            (c.report, c.alone, c.marks) = (true, alone, Some(HashMap::new()));
            c.seen = std::mem::take(&mut seen[f]);
            c.function(&[]);
            seen[f] = c.seen;
            for (k, v) in c.marks.unwrap() {
                *marks.entry(k).or_insert(true) &= v;
            }
        }
        marks.into_iter().filter(|m| m.1).map(|m| m.0).collect()
    };
    // 調べ直しのときは、警告は要らない。
    // 示せない所が残っていれば、関数の中から求めた条件を、呼ぶ側が守っているとは限らない
    let own = if skip.is_empty() { look(true) } else { HashSet::new() };
    let all_marks = if skip.is_empty() && all.values().all(|s| s.ok) { look(false) } else { HashSet::new() };
    let mut out = Report { sites: all.into_values().collect(), idle: idle(p, &|f| reached(&f)), reached: (0..p.funcs.len()).map(|f| reached(&f)).collect(), always: vec![], needless: vec![], fails: vec![], holds: vec![], by_calls: HashSet::new() };
    for m in own.union(&all_marks).copied() {
        if let (false, Mark::True(s) | Mark::False(s) | Mark::Else(s) | Mark::Hold(s)) = (own.contains(&m), m) {
            out.by_calls.insert(s);
        }
        match m {
            Mark::True(s) => out.always.push((s, true)),
            Mark::False(s) => out.always.push((s, false)),
            Mark::Else(s) if s != Span::default() => out.needless.push(s),
            Mark::Else(_) => {}
            Mark::Fail(s) if own.contains(&m) => out.fails.push(s),
            Mark::Fail(_) => {}
            Mark::Hold(s) => out.holds.push(s),
        }
    }
    out.holds.sort();
    out
}
/// 一度も呼ばれない関数。
fn idle(p: &Program, reached: &dyn Fn(usize) -> bool) -> Vec<Written> {
    let used: HashSet<Span> = p.funcs.iter().enumerate().filter(|f| reached(f.0)).map(|f| f.1.span).collect();
    p.written.iter().filter(|f| !used.contains(&f.span)).cloned().collect()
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
            let from = s.from.clone().map_or(Origin { name, at: s.span, via: vec![] }, |f| f.through(s.span));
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
    /// struct のフィールドについて、いつも成り立つこと
    invs: &'a inv::Invs,
    at: solve::Atoms,
    /// 結果を記録するか。ループの候補を絞っている間や、`else` で受ける式の中では記録しない
    report: bool,
    /// 関数をまたぐ条件を確かめるか。ループの候補を絞っている間は確かめない
    live: bool,
    /// 引数について、どの呼び出しでも成り立つことを使わないか
    alone: bool,
    /// `else` で受ける式の中なら、その外での `report`
    seal: Option<bool>,
    /// 書いていないことにする `assert`
    skip: &'a HashSet<Span>,
    /// 警告のために調べているなら、その結果
    marks: Option<HashMap<Mark, bool>>,
    /// クロージャの中なら1以上
    inside: usize,
    /// struct について言えることを、まだ足してはいけないか
    mute: bool,
    sites: Sites,
    /// 呼ぶ側に求めたいこと
    wants: Vec<Req>,
    /// 関数に入った時点の状態と、そこで仮定したこと
    entry: Option<St>,
    start: Known,
    /// 関数の中に出てくる数と、プログラム全体に出てくる数。候補の相手に使う
    consts: Vec<i128>,
    all_consts: &'a [i128],
    /// 値として渡される関数
    values: &'a [usize],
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
    fn new(p: &'a Program, id: usize, eff: &'a effect::Effects, specs: &'a Specs, invs: &'a inv::Invs, all_consts: &'a [i128], values: &'a [usize], skip: &'a HashSet<Span>) -> Self {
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
            invs,
            at,
            report: false,
            live: true,
            alone: false,
            seal: None,
            skip,
            marks: None,
            inside: 0,
            mute: false,
            sites: Sites::new(),
            wants: vec![],
            entry: None,
            start: Known::default(),
            consts: pick_consts(consts),
            all_consts,
            values,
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
    fn check_for(&mut self, st: &mut St, kind: Kind, span: Span, goal: solve::F, why: Option<(&Origin, Option<String>)>) {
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
                        let r = Req { what, kind, from: from.clone().map_or_else(|| Origin { name: self.f.name.clone(), at: span, via: vec![] }, |f: Origin| f.through(span)) };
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
    /// 警告のために、いつも成り立つかを記録する
    fn mark(&mut self, st: &St, m: Mark, f: &solve::F) {
        // そもそも来ない所なら、何でも示せてしまう
        if !self.report || self.marks.is_none() || st.dead || self.prove(st, &solve::F::False) {
            return;
        }
        let ok = self.prove(st, f);
        *self.marks.as_mut().unwrap().entry(m).or_insert(true) &= ok;
    }
    /// 128ビットに収まるか。本当の端より少し厳しい条件で調べるので、通り過ぎても、その条件が成り立つとは言えない
    fn check_big(&mut self, st: &mut St, span: Span, goal: solve::F) {
        let (known, dead) = (st.known.clone(), st.dead);
        self.check(st, Kind::Over, span, goal);
        (st.known, st.dead) = (known, dead);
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
