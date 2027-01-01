//! 「競プロのコードが、条件を書き足さずにどこまで証明できるか」を測る試作。
//!
//! 仕組み:
//! - 本体を記号のまま実行し、添字・あふれ・ゼロ除算の条件を Z3 に聞く
//! - ループでは「ずっと成り立つこと」の候補を機械的に並べ、崩れたものを消していく(Houdini 法)
//! - 関数の引数の条件も、呼び出し側から同じ方法で推論する

mod parse;
use parse::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

struct Z3 {
    _p: Child,
    i: ChildStdin,
    o: BufReader<ChildStdout>,
    n: usize,
    unknown: usize,
}

impl Z3 {
    fn new() -> Self {
        let mut p = Command::new("z3").arg("-in").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("z3 を起動できません。pip install z3-solver などで入れてください");
        let mut i = p.stdin.take().unwrap();
        writeln!(i, "(set-option :timeout 400)").unwrap();
        Z3 { i, o: BufReader::new(p.stdout.take().unwrap()), _p: p, n: 0, unknown: 0 }
    }
    fn ask(&mut self) -> String {
        self.i.flush().unwrap();
        let mut s = String::new();
        self.o.read_line(&mut s).unwrap();
        s.trim().to_string()
    }
}

/// 配列の要素について、全要素で成り立つこと。
#[derive(Clone, Debug, PartialEq)]
enum Sh {
    /// `bot`: 要素がまだ1つも無い(何を言っても成り立つ)
    Int { base: String, facts: BTreeSet<(bool, String)>, bot: bool },
    Bool,
    Tup(Vec<Sh>),
    Arr { len: Option<String>, el: Box<Sh> },
}

#[derive(Clone, Debug)]
enum V {
    Int(String, String),
    Bool(String),
    Arr(String, Sh),
    Tup(Vec<V>),
    Unit,
}

#[derive(Clone)]
struct St {
    env: BTreeMap<String, V>,
    pc: Vec<String>,
}

#[derive(Default)]
struct Loop {
    brk: Vec<St>,
    cont: Vec<St>,
}


struct Cx {
    z: Z3,
    fresh: usize,
    fns: HashMap<String, Func>,
    spec: HashMap<String, FnSpec>,
    loops: Vec<Loop>,
    rets: Vec<(St, V)>,
    report: bool,
    plain: bool,
    consts: BTreeSet<i128>,
    res: BTreeMap<(usize, &'static str, String), bool>,
    cur_ret: Option<Ty>,
    cur_fn: String,
    cur_names: HashMap<String, String>,
    /// ループごとに、前に調べたとき生き残った候補。外側の仮定は弱くなる一方なので、
    /// 一度消えた候補が復活することはない。残ったものは毎回確かめ直すので、結果の正しさには影響しない。
    seen: HashMap<String, BTreeSet<String>>,
    visits: usize,
}

#[derive(Clone, Default)]
struct FnSpec {
    /// 引数だけで書いた条件。`{x}` と `{x.len}` が引数を指す。
    pre: BTreeSet<String>,
    /// 引数の配列の要素の条件: (引数, 何番目の整数か, <= か, 式)
    el: BTreeSet<(String, usize, bool, String)>,
    called: bool,
    /// 戻り値の条件。`{ret}` が戻り値を指す。
    post: BTreeSet<String>,
}

fn range(base: &str) -> (i128, String) {
    let u = |b: u32| (0, if b == 128 { "340282366920938463463374607431768211455".into() } else { ((1u128 << b) - 1).to_string() });
    let s = |b: u32| (-(1i128 << (b - 1)), ((1i128 << (b - 1)) - 1).to_string());
    match base {
        "usize" | "u64" => u(64),
        "i64" | "isize" => s(64),
        "u32" => u(32),
        "i32" => s(32),
        "u16" => u(16),
        "u8" => u(8),
        "u128" => u(128),
        "lit" => s(64),
        b => panic!("type {b}"),
    }
}
fn num(n: i128) -> String {
    if n < 0 { format!("(- {})", -n) } else { n.to_string() }
}

impl Cx {
    fn prove(&mut self, st: &St, goal: &str) -> bool {
        if goal == "true" {
            return true;
        }
        self.z.n += 1;
        let mut q = String::from("(push)\n");
        for p in &st.pc {
            q += &format!("(assert {p})\n");
        }
        q += &format!("(assert (not {goal}))\n(check-sat)\n");
        self.z.i.write_all(q.as_bytes()).unwrap();
        let r = self.z.ask();
        self.z.i.write_all(b"(pop)\n").unwrap();
        assert!(!r.contains("error"), "{r}\n{q}");
        self.z.unknown += (r == "unknown") as usize;
        r == "unsat"
    }
    /// 候補をまとめて調べ、成り立つものだけ残す。
    /// 反例が出るたびに、その反例で崩れる候補を一度に捨てる。
    fn prove_each(&mut self, st: &St, goals: Vec<String>) -> Vec<bool> {
        if goals.is_empty() {
            return vec![];
        }
        let mut q = String::from("(push)\n");
        for p in &st.pc {
            q += &format!("(assert {p})\n");
        }
        // 各候補に名前を付けておく
        for (i, g) in goals.iter().enumerate() {
            q += &format!("(declare-const c!{i} Bool)\n(assert (= c!{i} {g}))\n");
        }
        self.z.i.write_all(q.as_bytes()).unwrap();
        let mut alive = vec![true; goals.len()];
        loop {
            let live: Vec<usize> = (0..goals.len()).filter(|i| alive[*i]).collect();
            if live.is_empty() {
                break;
            }
            let names: Vec<String> = live.iter().map(|i| format!("c!{i}")).collect();
            write!(self.z.i, "(push)\n(assert (not (and true {})))\n(check-sat)\n", names.join(" ")).unwrap();
            self.z.n += 1;
            let r = self.z.ask();
            assert!(!r.contains("error"), "{r}");
            let mut dropped = false;
            if r == "sat" {
                write!(self.z.i, "(get-value ({}))\n(echo \"end\")\n", names.join(" ")).unwrap();
                let mut txt = String::new();
                loop {
                    let l = self.z.ask();
                    if l.contains("end") {
                        break;
                    }
                    txt += &l;
                    txt.push(' ');
                }
                for i in &live {
                    if txt.contains(&format!("(c!{i} false)")) {
                        alive[*i] = false;
                        dropped = true;
                    }
                }
            }
            writeln!(self.z.i, "(pop)").unwrap();
            if r == "unsat" {
                break;
            }
            if !dropped {
                // 判定できないときは1つずつ
                for i in live {
                    write!(self.z.i, "(push)\n(assert (not c!{i}))\n(check-sat)\n(pop)\n").unwrap();
                    self.z.n += 1;
                    let r = self.z.ask();
                    self.z.unknown += (r == "unknown") as usize;
                    alive[i] = r == "unsat";
                }
                break;
            }
        }
        self.z.i.write_all(b"(pop)\n").unwrap();
        alive
    }
    fn var(&mut self, sort: &str) -> String {
        self.fresh += 1;
        let n = format!("v{}", self.fresh);
        writeln!(self.z.i, "(declare-const {n} {sort})").unwrap();
        n
    }
    fn check(&mut self, st: &mut St, line: usize, kind: &'static str, what: String, goal: String) {
        if self.report {
            let ok = self.prove(st, &goal);
            let e = self.res.entry((line, kind, what)).or_insert(true);
            *e &= ok;
        }
        st.pc.push(goal); // 実行時の検査を通った後なので、以後は成り立つとしてよい
    }

    // ---- 値を作る ----
    fn fresh_int(&mut self, st: &mut St, base: &str) -> String {
        let v = self.var("Int");
        let (lo, hi) = range(base);
        st.pc.push(format!("(<= {} {v} {hi})", num(lo)));
        v
    }
    fn sh_of_ty(&mut self, st: &mut St, t: &Ty, plain: bool) -> Sh {
        match t {
            Ty::Int(b, r) => {
                let mut facts = BTreeSet::new();
                if let (Some(r), false) = (r, plain) {
                    let (lo, hi) = (&r.0, &r.1);
                    let (lo, hi) = (self.int(st, lo), self.int(st, hi));
                    facts.insert((false, lo));
                    facts.insert((true, hi));
                }
                Sh::Int { base: b.clone(), facts, bot: false }
            }
            Ty::Bool => Sh::Bool,
            Ty::Tup(v) => Sh::Tup(v.iter().map(|t| self.sh_of_ty(st, t, plain)).collect()),
            Ty::Arr(t, n) => {
                let len = n.as_ref().map(|n| self.int(st, n));
                Sh::Arr { len, el: Box::new(self.sh_of_ty(st, t, plain)) }
            }
            Ty::Vec(t) => Sh::Arr { len: None, el: Box::new(self.sh_of_ty(st, t, plain)) },
        }
    }
    fn of_sh(&mut self, st: &mut St, sh: &Sh) -> V {
        match sh {
            Sh::Int { base, facts, .. } => {
                let v = self.fresh_int(st, base);
                for (le, t) in facts {
                    st.pc.push(format!("({} {v} {t})", if *le { "<=" } else { ">=" }));
                }
                V::Int(v, base.clone())
            }
            Sh::Bool => V::Bool(self.var("Bool")),
            Sh::Tup(v) => V::Tup(v.iter().map(|s| self.of_sh(st, s)).collect()),
            Sh::Arr { len, el } => {
                let n = match len {
                    Some(n) => n.clone(),
                    None => self.fresh_len(st),
                };
                V::Arr(n, (**el).clone())
            }
        }
    }
    fn fresh_len(&mut self, st: &mut St) -> String {
        let n = self.var("Int");
        // 1要素1バイト以上なので、長さは 2^63 未満
        st.pc.push(format!("(<= 0 {n} 9223372036854775807)"));
        n
    }
    fn bottom(t: &Ty) -> Sh {
        match t {
            Ty::Int(b, _) => Sh::Int { base: b.clone(), facts: BTreeSet::new(), bot: true },
            Ty::Bool => Sh::Bool,
            Ty::Tup(v) => Sh::Tup(v.iter().map(Self::bottom).collect()),
            Ty::Arr(t, _) | Ty::Vec(t) => Sh::Arr { len: None, el: Box::new(Self::bottom(t)) },
        }
    }
    fn bottom_like(v: &V) -> Sh {
        match v {
            V::Int(_, b) => Sh::Int { base: if b == "lit" { "i64".into() } else { b.clone() }, facts: BTreeSet::new(), bot: true },
            V::Bool(_) => Sh::Bool,
            V::Tup(v) => Sh::Tup(v.iter().map(Self::bottom_like).collect()),
            V::Arr(n, el) => Sh::Arr { len: Some(n.clone()), el: Box::new(el.clone()) },
            V::Unit => Sh::Bool,
        }
    }

    // ---- 要素の条件 ----
    /// 条件の相手になる式: 定数と、見えている整数・配列の長さ。
    fn terms(&self, st: &St, skip: &BTreeSet<String>) -> Vec<String> {
        let mut t = BTreeSet::new();
        for c in &self.consts {
            t.insert(num(*c));
        }
        for (n, v) in &st.env {
            match v {
                V::Int(x, _) if !skip.contains(n) => t.insert(x.clone()),
                V::Arr(x, _) if !skip.contains(&format!("{n}.len")) => t.insert(x.clone()),
                _ => false,
            };
        }
        let mut out = vec![];
        for x in t {
            out.push(format!("(- {x} 1)"));
            out.push(x);
        }
        out
    }
    fn all_facts(&self, st: &St) -> Vec<(bool, String)> {
        self.terms(st, &BTreeSet::new()).into_iter().flat_map(|t| [(true, t.clone()), (false, t)]).collect()
    }
    fn store(&mut self, st: &St, sh: &mut Sh, v: &V) {
        match (sh, v) {
            (Sh::Int { facts, bot, .. }, V::Int(x, _)) => {
                let c: Vec<_> = if *bot { self.all_facts(st) } else { facts.iter().cloned().collect() };
                let g = c.iter().map(|(le, t)| format!("({} {x} {t})", if *le { "<=" } else { ">=" })).collect();
                let ok = self.prove_each(st, g);
                *facts = c.into_iter().zip(ok).filter(|x| x.1).map(|x| x.0).collect();
                *bot = false;
            }
            (Sh::Tup(a), V::Tup(b)) => a.iter_mut().zip(b).for_each(|(a, b)| self.store(st, a, b)),
            (Sh::Arr { len, el }, V::Arr(n, s)) => {
                if let Some(l) = len {
                    if l != n && !self.prove(st, &format!("(= {l} {n})")) {
                        *len = None;
                    }
                }
                self.join_sh(st, el, s);
            }
            _ => {}
        }
    }
    fn join_sh(&mut self, st: &St, a: &mut Sh, b: &Sh) {
        match (a, b) {
            (a @ Sh::Int { bot: true, .. }, b) => *a = b.clone(),
            (_, Sh::Int { bot: true, .. }) => {}
            (Sh::Int { facts, .. }, Sh::Int { facts: g, base, .. }) => {
                if facts.is_subset(g) {
                    return;
                }
                let mut s2 = st.clone();
                let sh = Sh::Int { base: base.clone(), facts: g.clone(), bot: false };
                let V::Int(x, _) = self.of_sh(&mut s2, &sh) else { unreachable!() };
                let c: Vec<_> = facts.iter().cloned().collect();
                let goals = c.iter().map(|(le, t)| format!("({} {x} {t})", if *le { "<=" } else { ">=" })).collect();
                let ok = self.prove_each(&s2, goals);
                *facts = c.into_iter().zip(ok).filter(|x| x.1).map(|x| x.0).collect();
            }
            (Sh::Tup(a), Sh::Tup(b)) => a.iter_mut().zip(b).for_each(|(a, b)| self.join_sh(st, a, b)),
            (Sh::Arr { len, el }, Sh::Arr { len: m, el: f }) => {
                if len != m {
                    let same = matches!((&*len, m), (Some(x), Some(y)) if self.prove(st, &format!("(= {x} {y})")));
                    if !same {
                        *len = None;
                    }
                }
                self.join_sh(st, el, f);
            }
            _ => {}
        }
    }
    fn widen_bot(&self, st: &St, sh: &mut Sh, cands: &[(bool, String)]) {
        let _ = st;
        match sh {
            Sh::Int { facts, bot, .. } if *bot => {
                *facts = cands.iter().cloned().collect();
                *bot = false;
            }
            Sh::Tup(v) => v.iter_mut().for_each(|s| self.widen_bot(st, s, cands)),
            Sh::Arr { el, .. } => self.widen_bot(st, el, cands),
            _ => {}
        }
    }
    /// 今の要素の条件から言えることを、候補の中から全部拾う。
    fn strengthen(&mut self, st: &St, sh: &mut Sh, cands: &[(bool, String)]) {
        match sh {
            Sh::Int { base, facts, bot: false } => {
                let mut s2 = st.clone();
                let sh2 = Sh::Int { base: base.clone(), facts: facts.clone(), bot: false };
                let V::Int(x, _) = self.of_sh(&mut s2, &sh2) else { unreachable!() };
                let g = cands.iter().map(|(le, t)| format!("({} {x} {t})", if *le { "<=" } else { ">=" })).collect();
                let ok = self.prove_each(&s2, g);
                facts.extend(cands.iter().zip(ok).filter(|x| x.1).map(|x| x.0.clone()));
            }
            Sh::Tup(v) => v.iter_mut().for_each(|s| self.strengthen(st, s, cands)),
            Sh::Arr { el, .. } => self.strengthen(st, el, cands),
            _ => {}
        }
    }

    // ---- 式 ----
    fn int(&mut self, st: &mut St, e: &Expr) -> String {
        match self.eval(st, e) {
            V::Int(t, _) => t,
            v => panic!("line {}: integer expected, got {v:?}", e.line),
        }
    }
    fn boolean(&mut self, st: &mut St, e: &Expr) -> String {
        match self.eval(st, e) {
            V::Bool(t) => t,
            v => panic!("line {}: bool expected, got {v:?}", e.line),
        }
    }
    fn index(&mut self, st: &mut St, a: &Expr, i: &Expr, line: usize) -> Sh {
        let V::Arr(n, sh) = self.eval(st, a) else { panic!("line {line}: array expected") };
        let t = self.int(st, i);
        self.check(st, line, "添字", show(a) + "[" + &show(i) + "]", format!("(and (<= 0 {t}) (< {t} {n}))"));
        sh
    }
    fn eval(&mut self, st: &mut St, e: &Expr) -> V {
        let line = e.line;
        match &e.k {
            E::Num(n, s) => V::Int(num(*n), s.clone().unwrap_or("lit".into())),
            E::Bool(b) => V::Bool(b.to_string()),
            E::Var(x) => st.env.get(x).cloned().unwrap_or_else(|| panic!("line {line}: unknown {x}")),
            E::Tup(v) => V::Tup(v.iter().map(|e| self.eval(st, e)).collect()),
            E::Neg(a) => {
                let V::Int(t, b) = self.eval(st, a) else { panic!() };
                V::Int(format!("(- {t})"), b)
            }
            E::Not(a) => match self.eval(st, a) {
                V::Bool(t) => V::Bool(format!("(not {t})")),
                V::Int(t, b) if t == "0" => V::Int(range(&b).1, b),
                v => panic!("line {line}: ! {v:?}"),
            },
            E::Len(a) => {
                let V::Arr(n, _) = self.eval(st, a) else { panic!("line {line}: .len") };
                V::Int(n, "usize".into())
            }
            E::Field(a, i) => {
                let V::Tup(mut v) = self.eval(st, a) else { panic!("line {line}: .{i}") };
                v.swap_remove(*i)
            }
            E::Index(a, i) => {
                let sh = self.index(st, a, i, line);
                self.of_sh(st, &sh)
            }
            E::Fill(v, n) => {
                let v = self.eval(st, v);
                let n = self.int(st, n);
                self.check(st, line, "長さ", show(e), format!("(<= 0 {n})"));
                let mut sh = Self::bottom_like(&v);
                self.store(st, &mut sh, &v);
                V::Arr(n, sh)
            }
            E::New(t) => V::Arr("0".into(), Self::bottom(t)),
            E::Bin(op @ ("&&" | "||"), a, b) => {
                let x = self.boolean(st, a);
                let guard = if *op == "&&" { x.clone() } else { format!("(not {x})") };
                let n = st.pc.len();
                st.pc.push(guard.clone());
                let y = self.boolean(st, b);
                let extra: Vec<_> = st.pc.drain(n..).skip(1).collect();
                st.pc.extend(extra.into_iter().map(|p| format!("(=> {guard} {p})")));
                V::Bool(format!("({} {x} {y})", if *op == "&&" { "and" } else { "or" }))
            }
            E::Bin(op, a, b) => {
                let (va, vb) = (self.eval(st, a), self.eval(st, b));
                self.bin(st, op, va, vb, line, show(e))
            }
            E::If(c, t, f) => {
                let c = self.boolean(st, c);
                self.branch(st, c, t, f)
            }
            E::Call(f, args) => self.call(st, f, args, line),
            E::Method(a, m, args) => self.method(st, a, m, args, line),
            E::Range(..) => panic!("line {line}: range"),
        }
    }
    fn bin(&mut self, st: &mut St, op: &str, a: V, b: V, line: usize, what: String) -> V {
        if let (V::Bool(x), V::Bool(y)) = (&a, &b) {
            let e = format!("(= {x} {y})");
            return V::Bool(if op == "==" { e } else { format!("(not {e})") });
        }
        let (V::Int(x, p), V::Int(y, q)) = (a, b) else { panic!("line {line}: {op}") };
        let base = if p == "lit" { q } else { p };
        match op {
            "+" | "-" | "*" => V::Int(format!("({op} {x} {y})"), base),
            "/" | "%" => {
                self.check(st, line, "ゼロ除算", what, format!("(not (= {y} 0))"));
                V::Int(format!("({} {x} {y})", if op == "/" { "div" } else { "mod" }), base)
            }
            "+|" => {
                let hi = range(&base).1;
                V::Int(format!("(ite (<= (+ {x} {y}) {hi}) (+ {x} {y}) {hi})"), base)
            }
            "==" => V::Bool(format!("(= {x} {y})")),
            "!=" => V::Bool(format!("(not (= {x} {y}))")),
            _ => V::Bool(format!("({op} {x} {y})")),
        }
    }
    /// 分岐して、合流する。式としての値は最後の式。
    fn branch(&mut self, st: &mut St, c: String, t: &[Stmt], f: &[Stmt]) -> V {
        let base = st.clone();
        let mut ends = vec![];
        for (g, b) in [(c.clone(), t), (format!("(not {c})"), f)] {
            let mut s = base.clone();
            s.pc.push(g);
            if let Some((mut s, v)) = self.block(s, b) {
                s.env.insert("$v".into(), v);
                ends.push(s);
            }
        }
        match self.join(&base, ends) {
            Some(mut s) => {
                let v = s.env.remove("$v").unwrap_or(V::Unit);
                *st = s;
                v
            }
            None => {
                st.pc.push("false".into());
                V::Unit
            }
        }
    }
    fn join(&mut self, base: &St, mut ends: Vec<St>) -> Option<St> {
        ends.retain(|s| !s.pc.iter().any(|p| p == "false"));
        if ends.len() <= 1 {
            return ends.pop().map(|mut s| {
                s.env.retain(|k, _| base.env.contains_key(k) || k == "$v");
                s
            });
        }
        let n = base.pc.len();
        let keys: Vec<String> = ends[0].env.keys().filter(|k| ends.iter().all(|s| s.env.contains_key(*k))).cloned().collect();
        let mut out = St { env: BTreeMap::new(), pc: base.pc.clone() };
        let mut eq: Vec<Vec<String>> = vec![vec![]; ends.len()];
        for k in keys.into_iter().filter(|k| base.env.contains_key(k) || k == "$v") {
            let vs: Vec<V> = ends.iter().map(|s| s.env[&k].clone()).collect();
            let v = self.join_v(&ends, &vs, &mut eq);
            out.env.insert(k, v);
        }
        let alts: Vec<String> = ends
            .iter()
            .zip(&eq)
            .map(|(s, e)| format!("(and true {} {})", s.pc[n.min(s.pc.len())..].join(" "), e.join(" ")))
            .collect();
        out.pc.push(format!("(or {})", alts.join(" ")));
        Some(out)
    }
    fn join_v(&mut self, ends: &[St], vs: &[V], eq: &mut [Vec<String>]) -> V {
        let merge = |cx: &mut Self, ts: Vec<&String>, sort: &str, eq: &mut [Vec<String>]| {
            if ts.iter().all(|t| *t == ts[0]) {
                return ts[0].clone();
            }
            let x = cx.var(sort);
            for (e, t) in eq.iter_mut().zip(&ts) {
                e.push(format!("(= {x} {t})"));
            }
            x
        };
        match &vs[0] {
            V::Int(..) => {
                let mut base = "lit".to_string();
                let ts = vs
                    .iter()
                    .map(|v| {
                        let V::Int(t, b) = v else { panic!("join") };
                        if b != "lit" {
                            base = b.clone();
                        }
                        t
                    })
                    .collect();
                V::Int(merge(self, ts, "Int", eq), base)
            }
            V::Bool(_) => {
                let ts = vs.iter().map(|v| if let V::Bool(t) = v { t } else { panic!("join") }).collect();
                V::Bool(merge(self, ts, "Bool", eq))
            }
            V::Tup(a) => V::Tup(
                (0..a.len())
                    .map(|i| {
                        let c: Vec<V> = vs.iter().map(|v| if let V::Tup(x) = v { x[i].clone() } else { panic!() }).collect();
                        self.join_v(ends, &c, eq)
                    })
                    .collect(),
            ),
            V::Arr(_, sh) => {
                let ts = vs.iter().map(|v| if let V::Arr(t, _) = v { t } else { panic!() }).collect();
                let n = merge(self, ts, "Int", eq);
                let mut sh = sh.clone();
                for (v, s) in vs.iter().zip(ends).skip(1) {
                    let V::Arr(_, b) = v else { panic!() };
                    self.join_sh(s, &mut sh, b);
                }
                V::Arr(n, sh)
            }
            V::Unit => V::Unit,
        }
    }

    fn call(&mut self, st: &mut St, f: &str, args: &[Expr], line: usize) -> V {
        if f == "min" || f == "max" {
            let (V::Int(a, p), V::Int(b, q)) = (self.eval(st, &args[0]), self.eval(st, &args[1])) else { panic!() };
            let op = if f == "min" { "<=" } else { ">=" };
            return V::Int(format!("(ite ({op} {a} {b}) {a} {b})"), if p == "lit" { q } else { p });
        }
        if f == "print" {
            args.iter().for_each(|a| drop(self.eval(st, a)));
            return V::Unit;
        }
        let fun = self.fns[f].clone();
        let vs: Vec<V> = args.iter().map(|a| self.eval(st, a)).collect();
        // 呼び出し側で成り立たない候補を消す
        let mut names = HashMap::new();
        for ((n, _, _), v) in fun.params.iter().zip(&vs) {
            bind_names(&mut names, n, v);
        }
        let mut sp = self.spec.get(f).cloned().unwrap_or_default();
        sp.called = true;
        let pre: Vec<String> = sp.pre.iter().cloned().collect();
        let ok = self.prove_each(st, pre.iter().map(|p| subst(p, &names)).collect());
        sp.pre = pre.into_iter().zip(ok).filter(|x| x.1).map(|x| x.0).collect();
        for ((n, _, _), v) in fun.params.iter().zip(&vs) {
            if let V::Arr(_, sh) = v {
                let mut s2 = st.clone();
                let leaf = leaves(sh);
                for (k, l) in leaf.iter().enumerate() {
                    if let Sh::Int { bot: true, .. } = l {
                        continue;
                    }
                    let V::Int(x, _) = self.of_sh(&mut s2, l) else { continue };
                    let cs: Vec<_> = sp.el.iter().filter(|c| c.0 == *n && c.1 == k).cloned().collect();
                    let g = cs.iter().map(|c| format!("({} {x} {})", if c.2 { "<=" } else { ">=" }, subst(&c.3, &names))).collect();
                    for (c, ok) in cs.iter().zip(self.prove_each(&s2, g)) {
                        if !ok {
                            sp.el.remove(c);
                        }
                    }
                }
            }
        }
        self.spec.insert(f.into(), sp.clone());
        // &mut の配列は、要素の条件だけ残して忘れる
        for (((n, t, m), a), v) in fun.params.iter().zip(args).zip(&vs) {
            if let (Ty::Int(_, Some(r)), V::Int(x, _), false) = (t, v, self.plain) {
                let (lo, hi) = (&r.0, &r.1);
                let mut s2 = st.clone();
                for ((n, _, _), v) in fun.params.iter().zip(&vs) {
                    s2.env.insert(n.clone(), v.clone());
                }
                let (lo, hi) = (self.int(&mut s2, lo), self.int(&mut s2, hi));
                self.check(st, line, "引数", format!("{f}: {n}"), format!("(<= {lo} {x} {hi})"));
            }
            if *m {
                if let (V::Arr(len, sh), E::Var(name)) = (v, &a.k) {
                    let mut sh = sh.clone();
                    let mut k = 0;
                    forget(&mut sh, &mut k, &|k, le, t| sp.el.iter().any(|c| c.0 == *n && c.1 == k && c.2 == le && subst(&c.3, &names) == t));
                    let grows = mutates_len(&fun.body, n);
                    let len = if grows { self.fresh_len(st) } else { len.clone() };
                    st.env.insert(name.clone(), V::Arr(len, sh));
                }
            }
        }
        match &fun.ret {
            None => V::Unit,
            Some(t) => {
                let mut s2 = st.clone();
                for ((n, _, _), v) in fun.params.iter().zip(&vs) {
                    s2.env.insert(n.clone(), v.clone());
                }
                let sh = self.sh_of_ty(&mut s2, t, false);
                let v = self.of_sh(st, &sh);
                if let V::Int(x, _) = &v {
                    names.insert("ret".into(), x.clone());
                    for p in &sp.post {
                        st.pc.push(subst(p, &names));
                    }
                }
                v
            }
        }
    }

    fn method(&mut self, st: &mut St, a: &Expr, m: &str, args: &[Expr], line: usize) -> V {
        match m {
            "push" | "push_back" => {
                let v = self.eval(st, &args[0]);
                self.modify(st, a, &mut |cx, st, arr| {
                    let V::Arr(n, sh) = arr else { panic!("line {line}: push") };
                    cx.store(st, sh, &v);
                    *n = format!("(+ {n} 1)");
                });
                V::Unit
            }
            "swap" => {
                self.index(st, a, &args[0], line);
                self.index(st, a, &args[1], line);
                V::Unit
            }
            "drop_last" => {
                let V::Arr(n, _) = self.eval(st, a) else { panic!() };
                self.check(st, line, "添字", show(a) + ".pop", format!("(> {n} 0)"));
                self.modify(st, a, &mut |_, _, arr| {
                    let V::Arr(n, _) = arr else { panic!() };
                    *n = format!("(- {n} 1)");
                });
                V::Unit
            }
            "sort" | "reverse" => V::Unit,
            "contains" => {
                self.eval(st, a);
                self.eval(st, &args[0]);
                V::Bool(self.var("Bool"))
            }
            // `find(x) else { return }` の後の値。見つかった添字なので len 未満
            "find" => {
                let V::Arr(n, _) = self.eval(st, a) else { panic!() };
                let i = self.fresh_int(st, "usize");
                st.pc.push(format!("(< {i} {n})"));
                V::Int(i, "usize".into())
            }
            _ => panic!("line {line}: method {m}"),
        }
    }

    /// `x`、`x[i]`、`x.0` などの場所を書き換える。
    fn modify(&mut self, st: &mut St, place: &Expr, f: &mut dyn FnMut(&mut Self, &St, &mut V)) {
        match &place.k {
            E::Var(x) => {
                let mut v = st.env.get(x).cloned().unwrap_or_else(|| panic!("line {}: unknown {x}", place.line));
                f(self, st, &mut v);
                st.env.insert(x.clone(), v);
            }
            E::Index(a, i) => {
                let sh = self.index(st, a, i, place.line);
                let mut v = self.of_sh(st, &sh);
                f(self, st, &mut v);
                self.modify(st, &strip_checks(a), &mut |cx, st, arr| {
                    let V::Arr(_, sh) = arr else { panic!() };
                    cx.store(st, sh, &v);
                });
            }
            E::Field(a, k) => {
                let k = *k;
                self.modify(st, a, &mut |cx, st, t| {
                    let V::Tup(v) = t else { panic!() };
                    f(cx, st, &mut v[k]);
                });
            }
            _ => panic!("line {}: not a place", place.line),
        }
    }

    fn fit(&mut self, st: &mut St, base: &str, t: &str, line: usize, what: String) {
        if t.parse::<u128>().is_ok() {
            return;
        }
        let (lo, hi) = range(base);
        self.check(st, line, "あふれ", what, format!("(<= {} {t} {hi})", num(lo)));
    }

    fn bind(&mut self, st: &mut St, p: &Pat, v: V) {
        match (p, v) {
            (Pat::Var(x), v) => drop(st.env.insert(x.clone(), v)),
            (Pat::Tup(ps), V::Tup(vs)) => ps.iter().zip(vs).for_each(|(p, v)| self.bind(st, p, v)),
            (p, v) => panic!("pattern {p:?} {v:?}"),
        }
    }

    // ---- 文 ----
    fn block(&mut self, mut st: St, b: &[Stmt]) -> Option<(St, V)> {
        let mut last = V::Unit;
        for s in b {
            last = V::Unit;
            match &s.k {
                S::Read(vs) => {
                    for (n, t) in vs {
                        let plain = self.plain;
                        let sh = self.sh_of_ty(&mut st, t, plain);
                        if let Ty::Arr(_, Some(_)) = t {
                            if let Sh::Arr { len: Some(l), .. } = &sh {
                                self.check(&mut st, s.line, "長さ", n.clone(), format!("(<= 0 {l})"));
                            }
                        }
                        let v = self.of_sh(&mut st, &sh);
                        st.env.insert(n.clone(), v);
                    }
                }
                S::Let(p, t, e) => {
                    let mut v = self.eval(&mut st, e);
                    if let (V::Int(x, b), Pat::Var(n)) = (&mut v, p) {
                        if let Some(Ty::Int(tb, r)) = t {
                            *b = tb.clone();
                            if let Some(r) = r {
                                let (lo, hi) = (&r.0, &r.1);
                                let (lo, hi) = (self.int(&mut st, lo), self.int(&mut st, hi));
                                self.check(&mut st, s.line, "あふれ", n.clone(), format!("(<= {lo} {x} {hi})"));
                            }
                        }
                        if matches!(e.k, E::Bin(..) | E::Neg(_)) {
                            let b = b.clone();
                            let x = x.clone();
                            self.fit(&mut st, &b, &x, s.line, format!("{n} = {}", show(e)));
                        }
                    }
                    self.bind(&mut st, p, v);
                }
                S::Assign(l, op, r) => {
                    let mut v = self.eval(&mut st, r);
                    let what = format!("{} {}= {}", show(l), op.unwrap_or(""), show(r));
                    if let Some(op) = op {
                        let old = self.eval(&mut st, l);
                        v = self.bin(&mut st, op, old, v, s.line, what.clone());
                    }
                    let old = self.report;
                    self.report &= op.is_none(); // 左辺の添字は上で調べた
                    if let V::Int(x, _) = &v {
                        let x = x.clone();
                        let mut base = String::new();
                        self.modify(&mut st, l, &mut |_, _, p| {
                            if let V::Int(_, b) = p {
                                base = b.clone();
                            }
                        });
                        self.report = old;
                        if op.is_some() || matches!(r.k, E::Bin(..) | E::Call(..)) {
                            self.fit(&mut st, &base, &x, s.line, what);
                        }
                        self.report = false;
                        let nv = V::Int(x, base);
                        self.modify(&mut st, l, &mut |_, _, p| *p = nv.clone());
                    } else {
                        self.modify(&mut st, l, &mut |_, _, p| *p = v.clone());
                    }
                    self.report = old;
                }
                S::Expr(e, semi) => {
                    let v = self.eval(&mut st, e);
                    if !semi {
                        last = v;
                    }
                    if st.pc.last().is_some_and(|p| p == "false") {
                        return None;
                    }
                }
                S::Assert(e) => {
                    let c = self.boolean(&mut st, e);
                    st.pc.push(c);
                }
                S::Break => {
                    self.loops.last_mut().unwrap().brk.push(st);
                    return None;
                }
                S::Continue => {
                    self.loops.last_mut().unwrap().cont.push(st);
                    return None;
                }
                S::Return(e) => {
                    let v = e.as_ref().map_or(V::Unit, |e| self.eval(&mut st, e));
                    self.ret(st, v, s.line);
                    return None;
                }
                S::While(..) | S::For(..) => st = self.run_loop(st, s)?,
            }
        }
        Some((st, last))
    }
    fn ret(&mut self, mut st: St, v: V, line: usize) {
        if let (Some(Ty::Int(b, r)), V::Int(x, _)) = (self.cur_ret.clone(), &v) {
            match r {
                Some(r) => {
                    let (lo, hi) = (self.int(&mut st, &r.0), self.int(&mut st, &r.1));
                    self.check(&mut st, line, "戻り値", x_short(x), format!("(<= {lo} {x} {hi})"));
                }
                None => self.fit(&mut st, &b, x, line, "return".into()),
            }
        }
        if let (V::Int(x, _), Some(sp)) = (&v, self.spec.get(&self.cur_fn).cloned()) {
            let mut nm = self.cur_names.clone();
            nm.insert("ret".into(), x.clone());
            let c: Vec<String> = sp.post.iter().cloned().collect();
            let ok = self.prove_each(&st, c.iter().map(|p| subst(p, &nm)).collect());
            self.spec.get_mut(&self.cur_fn).unwrap().post = c.into_iter().zip(ok).filter(|x| x.1).map(|x| x.0).collect();
        }
        self.rets.push((st, v));
    }

    // ---- ループ ----
    fn run_loop(&mut self, entry: St, s: &Stmt) -> Option<St> {
        let mut entry = entry;
        let (body, iters) = match &s.k {
            S::While(_, _, b) => (b, None),
            S::For(es, _, b) => {
                let mut its = vec![];
                for e in es {
                    its.push(self.iter(&mut entry, e));
                }
                (b, Some(its))
            }
            _ => unreachable!(),
        };
        let mut m = Mods::default();
        mods(body, &mut m, &self.fns);
        if let S::While(c, _, _) = &s.k {
            mods_e(c, &mut m, &self.fns);
        }
        let skip: BTreeSet<String> = m.vars.iter().cloned().chain(m.lens.iter().map(|x| format!("{x}.len"))).collect();
        entry.env.insert("$k".into(), V::Int("0".into(), "usize".into()));
        m.vars.insert("$k".into());

        // 候補を並べる
        let terms = self.terms(&entry, &{
            let mut s = skip.clone();
            s.insert("$k".into());
            s
        });
        let facts: Vec<(bool, String)> = terms.iter().flat_map(|t| [(true, t.clone()), (false, t.clone())]).collect();
        let mut cells: Vec<(String, String)> = vec![]; // (名前, 入口での値)
        for (n, v) in &entry.env {
            match v {
                V::Int(x, _) if m.vars.contains(n) => cells.push((n.clone(), x.clone())),
                V::Arr(x, _) if m.lens.contains(n) || m.vars.contains(n) => cells.push((format!("{n}.len"), x.clone())),
                _ => {}
            }
        }
        let mut cands: Vec<String> = vec![];
        for (n, x0) in &cells {
            for (le, t) in &facts {
                cands.push(format!("({} {{{n}}} {t})", if *le { "<=" } else { ">=" }));
            }
            cands.push(format!("(<= {{{n}}} {x0})"));
            cands.push(format!("(>= {{{n}}} {x0})"));
            if n != "$k" {
                // 1周ごとに決まった量までしか増えない・減らない
                for c in self.consts.iter().filter(|c| **c > 0) {
                    cands.push(format!("(<= {{{n}}} (+ {x0} (* {c} {{$k}})))"));
                    cands.push(format!("(>= {{{n}}} (- {x0} (* {c} {{$k}})))"));
                }
            }
            for (o, y0) in &cells {
                if n < o {
                    cands.push(format!("(= (- {{{n}}} {{{o}}}) (- {x0} {y0}))"));
                }
                if n != o {
                    cands.push(format!("(<= {{{n}}} {{{o}}})"));
                    cands.push(format!("(<= {{{n}}} (+ {{{o}}} 1))"));
                    cands.push(format!("(<= (- {{{n}}} {{{o}}}) (- {x0} {y0}))"));
                }
            }
        }
        let n0: HashMap<String, String> = cells.iter().cloned().collect();
        self.visits += 1;
        let mut names0 = HashMap::new();
        for (n, v) in &entry.env {
            bind_names(&mut names0, n, v);
        }
        let mut pairs: Vec<_> = names0.into_iter().collect();
        pairs.sort();
        let rev: HashMap<String, String> = pairs.into_iter().rev().map(|(n, t)| (t, n)).collect();
        let key = format!("{}:{}", self.cur_fn, s.line);
        let old = self.seen.get(&key).cloned();
        if let Some(o) = &old {
            cands.retain(|c| o.contains(&by_name(c, &rev)));
        }
        let ok = self.prove_each(&entry, cands.iter().map(|c| subst(c, &n0)).collect());
        let mut inv: Vec<String> = cands.into_iter().zip(ok).filter(|x| x.1).map(|x| x.0).collect();
        let mut shapes: BTreeMap<String, Sh> = BTreeMap::new();
        for (n, v) in &entry.env.clone() {
            if let (V::Arr(_, sh), true) = (v, m.els.contains(n) || m.vars.contains(n)) {
                let mut sh = sh.clone();
                let facts: Vec<_> = match &old {
                    Some(o) => facts.iter().filter(|(le, t)| o.contains(&by_name(&format!("{n}[]{le}{t}"), &rev))).cloned().collect(),
                    None => facts.clone(),
                };
                self.strengthen(&entry, &mut sh, &facts);
                self.widen_bot(&entry, &mut sh, &facts);
                shapes.insert(n.clone(), sh);
            }
        }

        let report = std::mem::replace(&mut self.report, false);
        let nrets = self.rets.len();
        loop {
            let (head, names) = self.head(&entry, &m, &inv, &shapes);
            let (backs, _) = self.once(&head, s, &iters);
            let mut changed = false;
            for b in &backs {
                let mut nb = names.clone();
                for (n, v) in &b.env {
                    bind_names(&mut nb, n, v);
                }
                let ok = self.prove_each(b, inv.iter().map(|c| subst(c, &nb)).collect());
                let k = inv.len();
                inv = std::mem::take(&mut inv).into_iter().zip(ok).filter(|x| x.1).map(|x| x.0).collect();
                changed |= inv.len() != k;
                for (n, sh) in shapes.iter_mut() {
                    let Some(V::Arr(_, e)) = b.env.get(n) else { continue };
                    let old = sh.clone();
                    self.join_sh(b, sh, e);
                    changed |= old != *sh;
                }
            }
            self.rets.truncate(nrets);
            if !changed {
                break;
            }
        }
        let mut keep: BTreeSet<String> = inv.iter().map(|c| by_name(c, &rev)).collect();
        for (n, sh) in &shapes {
            for l in leaves(sh) {
                if let Sh::Int { facts, .. } = l {
                    keep.extend(facts.iter().map(|(le, t)| by_name(&format!("{n}[]{le}{t}"), &rev)));
                }
            }
        }
        self.seen.insert(key, keep);
        self.report = report;
        let (head, _) = self.head(&entry, &m, &inv, &shapes);
        let (_, exits) = self.once(&head, s, &iters);
        let mut base = head.clone();
        base.env.retain(|k, _| entry.env.contains_key(k));
        let mut out = self.join(&base, exits)?;
        out.env.remove("$k");
        // 外側のループの回数を戻す
        Some(out)
    }
    /// 変わりうる変数を忘れ、候補だけを仮定した状態。
    fn head(&mut self, entry: &St, m: &Mods, inv: &[String], shapes: &BTreeMap<String, Sh>) -> (St, HashMap<String, String>) {
        let mut st = entry.clone();
        for (n, v) in entry.env.clone() {
            let nv = match v {
                V::Arr(len, sh) => {
                    let len = if m.lens.contains(&n) || m.vars.contains(&n) { self.fresh_len(&mut st) } else { len };
                    V::Arr(len, shapes.get(&n).cloned().unwrap_or(sh))
                }
                v if m.vars.contains(&n) => self.havoc(&mut st, &v),
                v => v,
            };
            st.env.insert(n, nv);
        }
        let mut names = HashMap::new();
        for (n, v) in &st.env {
            bind_names(&mut names, n, v);
        }
        for c in inv {
            let p = subst(c, &names);
            st.pc.push(p);
        }
        (st, names)
    }
    fn havoc(&mut self, st: &mut St, v: &V) -> V {
        match v {
            V::Int(_, b) => V::Int(self.fresh_int(st, b), b.clone()),
            V::Bool(_) => V::Bool(self.var("Bool")),
            V::Tup(v) => V::Tup(v.iter().map(|v| self.havoc(st, v)).collect()),
            v => v.clone(),
        }
    }
    /// 1周ぶん実行し、(先頭に戻る状態, 抜ける状態) を返す。
    fn once(&mut self, head: &St, s: &Stmt, iters: &Option<Vec<Iter>>) -> (Vec<St>, Vec<St>) {
        self.loops.push(Loop::default());
        let mut exits = vec![];
        let V::Int(k, _) = head.env["$k"].clone() else { panic!() };
        let (body, start) = match &s.k {
            S::While(c, p, b) => {
                let mut st = head.clone();
                match (&c.k, p) {
                    (E::Method(q, m, _), Some(p)) if m.starts_with("pop") => {
                        let V::Arr(n, sh) = self.eval(&mut st, q) else { panic!() };
                        let mut out = st.clone();
                        out.pc.push(format!("(= {n} 0)"));
                        exits.push(out);
                        st.pc.push(format!("(> {n} 0)"));
                        self.modify(&mut st, q, &mut |_, _, a| *a = V::Arr(format!("(- {n} 1)"), sh.clone()));
                        let v = self.of_sh(&mut st, &sh);
                        self.bind(&mut st, p, v);
                    }
                    _ => {
                        let c = self.boolean(&mut st, c);
                        let mut out = st.clone();
                        out.pc.push(if c == "true" { "false".into() } else { format!("(not {c})") });
                        exits.push(out);
                        st.pc.push(c);
                    }
                }
                (b, st)
            }
            S::For(_, p, b) => {
                let its = iters.as_ref().unwrap();
                let (mut st, mut out) = (head.clone(), head.clone());
                // 一番短いもので止まる
                let more: Vec<String> = its.iter().filter_map(|i| i.n.as_ref().map(|n| format!("(< {k} {n})"))).collect();
                let more = format!("(and true {})", more.join(" "));
                out.pc.push(format!("(not {more})"));
                out.pc.push(format!("(or (= {k} 0) (and true {}))", its.iter().filter_map(|i| i.n.as_ref().map(|n| format!("(<= {k} {n})"))).collect::<Vec<_>>().join(" ")));
                exits.push(out);
                st.pc.push(more);
                let mut vs = vec![];
                for i in its {
                    vs.push(match &i.v {
                        It::Up(lo, b) => V::Int(format!("(+ {lo} {k})"), b.clone()),
                        It::Down(hi, b) => V::Int(format!("(- {hi} {k})"), b.clone()),
                        It::El(sh) => self.of_sh(&mut st, sh),
                    });
                }
                let v = if vs.len() == 1 { vs.pop().unwrap() } else { V::Tup(vs) };
                self.bind(&mut st, p, v);
                (b, st)
            }
            _ => unreachable!(),
        };
        let end = self.block(start, body);
        let l = self.loops.pop().unwrap();
        let mut backs = l.cont;
        backs.extend(end.map(|e| e.0));
        for b in &mut backs {
            b.env.insert("$k".into(), V::Int(format!("(+ {k} 1)"), "usize".into()));
        }
        exits.extend(l.brk);
        (backs, exits)
    }
    fn iter(&mut self, st: &mut St, e: &Expr) -> Iter {
        match &e.k {
            E::Range(a, b, incl) => {
                let V::Int(lo, p) = self.eval(st, a) else { panic!() };
                match b {
                    None => Iter { n: None, v: It::Up(lo, if p == "lit" { "usize".into() } else { p }) },
                    Some(b) => {
                        let V::Int(hi, q) = self.eval(st, b) else { panic!() };
                        let base = if p == "lit" { q } else { p };
                        let base = if base == "lit" { "usize".into() } else { base };
                        let n = if *incl { format!("(+ (- {hi} {lo}) 1)") } else { format!("(- {hi} {lo})") };
                        Iter { n: Some(n), v: It::Up(lo, base) }
                    }
                }
            }
            E::Method(a, m, _) if m == "rev" => {
                let i = self.iter(st, a);
                let It::Up(lo, b) = i.v else { panic!("rev") };
                let n = i.n.unwrap();
                Iter { v: It::Down(format!("(+ {lo} (- {n} 1))"), b), n: Some(n) }
            }
            _ => {
                let V::Arr(n, sh) = self.eval(st, e) else { panic!("line {}: for", e.line) };
                Iter { n: Some(n), v: It::El(sh) }
            }
        }
    }

    // ---- 関数 ----
    fn func(&mut self, f: &Func) {
        self.cur_ret = f.ret.clone();
        let mut st = St { env: BTreeMap::new(), pc: vec![] };
        for (n, t, _) in &f.params {
            let mut sh = self.sh_of_ty(&mut st, t, self.plain);
            if let Ty::Arr(..) | Ty::Vec(_) = t {
                let sp = self.spec.get(&f.name).cloned().unwrap_or_default();
                let _ = sp;
                if let Sh::Arr { len, .. } = &mut sh {
                    if len.is_none() {
                        *len = Some(self.fresh_len(&mut st));
                    }
                }
            }
            let v = self.of_sh(&mut st, &sh);
            st.env.insert(n.clone(), v);
        }
        let mut names = HashMap::new();
        for (n, v) in &st.env {
            bind_names(&mut names, n, v);
        }
        self.cur_fn = f.name.clone();
        self.cur_names = names.clone();
        let sp = self.spec.get(&f.name).cloned().unwrap_or_default();
        for p in &sp.pre {
            st.pc.push(subst(p, &names));
        }
        for (n, _, _) in &f.params {
            if let Some(V::Arr(len, mut sh)) = st.env.get(n).cloned() {
                let mut k = 0;
                add_el(&mut sh, &mut k, &|k| {
                    sp.el.iter().filter(|c| c.0 == *n && c.1 == k).map(|c| (c.2, subst(&c.3, &names))).collect()
                });
                st.env.insert(n.clone(), V::Arr(len, sh));
            }
        }
        if let Some((st, v)) = self.block(st, &f.body) {
            let line = f.body.last().map_or(0, |s| s.line);
            self.ret(st, v, line);
        }
        self.rets.clear();
    }
    /// 引数の条件の候補を全部並べる。
    fn guess_spec(&mut self, f: &Func) -> FnSpec {
        let mut cells = vec![];
        let mut arrs = vec![];
        for (n, t, _) in &f.params {
            match t {
                Ty::Int(..) => cells.push(n.clone()),
                Ty::Arr(el, _) | Ty::Vec(el) => {
                    cells.push(format!("{n}.len"));
                    arrs.push((n.clone(), leaves(&Self::bottom(el)).len()));
                }
                _ => {}
            }
        }
        let mut sp = FnSpec::default();
        let mut ts: Vec<String> = cells.iter().map(|c| format!("{{{c}}}")).collect();
        ts.extend(self.consts.iter().map(|c| num(*c)));
        let ts: Vec<String> = ts.iter().flat_map(|t| [t.clone(), format!("(- {t} 1)")]).collect();
        for c in &cells {
            for t in ts.iter().filter(|t| !t.contains(&format!("{{{c}}}"))) {
                sp.pre.insert(format!("(<= {{{c}}} {t})"));
                sp.pre.insert(format!("(>= {{{c}}} {t})"));
            }
        }
        if let Some(Ty::Int(..)) = f.ret {
            for t in &ts {
                sp.post.insert(format!("(<= {{ret}} {t})"));
                sp.post.insert(format!("(>= {{ret}} {t})"));
            }
        }
        for (n, k) in arrs {
            for i in 0..k {
                for t in &ts {
                    sp.el.insert((n.clone(), i, true, t.clone()));
                    sp.el.insert((n.clone(), i, false, t.clone()));
                }
            }
        }
        sp
    }
}

#[derive(Clone)]
struct Iter {
    n: Option<String>,
    v: It,
}
#[derive(Clone)]
enum It {
    Up(String, String),
    Down(String, String),
    El(Sh),
}

fn leaves(sh: &Sh) -> Vec<Sh> {
    match sh {
        Sh::Tup(v) => v.iter().flat_map(leaves).collect(),
        Sh::Arr { el, .. } => leaves(el),
        s => vec![s.clone()],
    }
}
fn forget(sh: &mut Sh, k: &mut usize, keep: &dyn Fn(usize, bool, &str) -> bool) {
    match sh {
        Sh::Int { facts, bot, .. } => {
            facts.retain(|(le, t)| keep(*k, *le, t));
            *bot = false;
            *k += 1;
        }
        Sh::Bool => *k += 1,
        Sh::Tup(v) => v.iter_mut().for_each(|s| forget(s, k, keep)),
        Sh::Arr { el, .. } => forget(el, k, keep),
    }
}
fn add_el(sh: &mut Sh, k: &mut usize, get: &dyn Fn(usize) -> Vec<(bool, String)>) {
    match sh {
        Sh::Int { facts, .. } => {
            facts.extend(get(*k));
            *k += 1;
        }
        Sh::Bool => *k += 1,
        Sh::Tup(v) => v.iter_mut().for_each(|s| add_el(s, k, get)),
        Sh::Arr { el, .. } => add_el(el, k, get),
    }
}
fn bind_names(m: &mut HashMap<String, String>, n: &str, v: &V) {
    match v {
        V::Int(t, _) => drop(m.insert(n.into(), t.clone())),
        V::Arr(t, _) => drop(m.insert(format!("{n}.len"), t.clone())),
        _ => {}
    }
}
fn subst(s: &str, m: &HashMap<String, String>) -> String {
    let mut out = String::new();
    let mut it = s.split('{');
    out += it.next().unwrap();
    for p in it {
        let (n, r) = p.split_once('}').unwrap();
        out += m.get(n).unwrap_or_else(|| panic!("no {n} in {s}"));
        out += r;
    }
    out
}

/// `v12` のような内部の名前を、変数名に置き換える。
fn by_name(s: &str, rev: &HashMap<String, String>) -> String {
    let (mut out, mut it) = (String::new(), s.chars().peekable());
    while let Some(c) = it.next() {
        if c == 'v' && it.peek().is_some_and(|d| d.is_ascii_digit()) {
            let mut t = String::from("v");
            while let Some(d) = it.next_if(|d| d.is_ascii_digit()) {
                t.push(d);
            }
            out += rev.get(&t).map_or("?", |x| x);
        } else {
            out.push(c);
        }
    }
    out
}

/// ループの中で変わりうるもの。
#[derive(Default, Debug)]
struct Mods {
    vars: BTreeSet<String>,
    lens: BTreeSet<String>,
    els: BTreeSet<String>,
}
fn root(e: &Expr) -> (String, bool) {
    match &e.k {
        E::Var(x) => (x.clone(), false),
        E::Index(a, _) => (root(a).0, true),
        E::Field(a, _) => root(a),
        _ => panic!("line {}: place", e.line),
    }
}
fn mods(b: &[Stmt], m: &mut Mods, fns: &HashMap<String, Func>) {
    for s in b {
        match &s.k {
            S::Assign(l, _, r) => {
                let (x, el) = root(l);
                if el { m.els.insert(x) } else { m.vars.insert(x) };
                mods_e(l, m, fns);
                mods_e(r, m, fns);
            }
            S::Let(_, _, e) | S::Expr(e, _) | S::Return(Some(e)) | S::Assert(e) => mods_e(e, m, fns),
            S::While(c, _, b) => {
                mods_e(c, m, fns);
                mods(b, m, fns);
            }
            S::For(_, _, b) => mods(b, m, fns),
            _ => {}
        }
    }
}
fn mods_e(e: &Expr, m: &mut Mods, fns: &HashMap<String, Func>) {
    match &e.k {
        E::Method(a, n, args) => {
            if ["push", "push_back", "pop", "pop_front", "swap", "drop_last"].contains(&n.as_str()) {
                let (x, el) = root(a);
                if !el && n != "swap" {
                    m.lens.insert(x.clone());
                }
                m.els.insert(x);
            }
            args.iter().for_each(|a| mods_e(a, m, fns));
        }
        E::Call(f, args) => {
            if let Some(f) = fns.get(f) {
                for ((n, _, mu), a) in f.params.iter().zip(args) {
                    if *mu {
                        let x = root(a).0;
                        if mutates_len(&f.body, n) {
                            m.lens.insert(x.clone());
                        }
                        m.els.insert(x);
                    }
                }
            }
            args.iter().for_each(|a| mods_e(a, m, fns));
        }
        E::If(c, t, f) => {
            mods_e(c, m, fns);
            mods(t, m, fns);
            mods(f, m, fns);
        }
        E::Bin(_, a, b) | E::Index(a, b) | E::Fill(a, b) => {
            mods_e(a, m, fns);
            mods_e(b, m, fns);
        }
        E::Not(a) | E::Neg(a) | E::Field(a, _) | E::Len(a) => mods_e(a, m, fns),
        E::Tup(v) => v.iter().for_each(|a| mods_e(a, m, fns)),
        _ => {}
    }
}
fn mutates_len(b: &[Stmt], n: &str) -> bool {
    let mut m = Mods::default();
    mods(b, &mut m, &HashMap::new());
    m.lens.contains(n) || m.vars.contains(n)
}
fn strip_checks(e: &Expr) -> Expr {
    e.clone()
}
fn x_short(_: &str) -> String {
    "return".into()
}

fn show(e: &Expr) -> String {
    match &e.k {
        E::Num(n, _) => n.to_string(),
        E::Bool(b) => b.to_string(),
        E::Var(x) => x.clone(),
        E::Bin(o, a, b) => format!("{} {o} {}", show(a), show(b)),
        E::Not(a) => format!("!{}", show(a)),
        E::Neg(a) => format!("-{}", show(a)),
        E::Index(a, i) => format!("{}[{}]", show(a), show(i)),
        E::Field(a, i) => format!("{}.{i}", show(a)),
        E::Len(a) => format!("{}.len", show(a)),
        E::Tup(v) => format!("({})", v.iter().map(show).collect::<Vec<_>>().join(", ")),
        E::Fill(a, b) => format!("[{}; {}]", show(a), show(b)),
        E::Call(f, v) => format!("{f}({})", v.iter().map(show).collect::<Vec<_>>().join(", ")),
        E::Method(a, f, v) => format!("{}.{f}({})", show(a), v.iter().map(show).collect::<Vec<_>>().join(", ")),
        _ => "..".into(),
    }
}

fn run(src: &str, plain: bool) -> (BTreeMap<(usize, &'static str, String), bool>, usize, usize, usize) {
    let fs = Parser::new(src).program();
    let mut consts: BTreeSet<i128> = [0, 1].into();
    for (t, _) in lex(src) {
        if let Tok::Num(n, _) = t {
            if !plain || n <= 1000 {
                consts.insert(n);
            }
        }
    }
    let mut cx = Cx {
        z: Z3::new(),
        fresh: 0,
        fns: fs.iter().map(|f| (f.name.clone(), f.clone())).collect(),
        spec: HashMap::new(),
        loops: vec![],
        rets: vec![],
        report: false,
        plain,
        consts,
        res: BTreeMap::new(),
        cur_ret: None,
        cur_fn: String::new(),
        cur_names: HashMap::new(),
        seen: HashMap::new(),
        visits: 0,
    };
    for f in fs.iter().filter(|f| f.name != "main") {
        let s = cx.guess_spec(f);
        cx.spec.insert(f.name.clone(), s);
    }
    if fs.len() > 1 {
        loop {
            let size = |cx: &Cx| cx.spec.values().map(|s| s.pre.len() + s.el.len() + s.post.len()).sum::<usize>();
            let n = size(&cx);
            for f in &fs {
                cx.func(f);
            }
            if size(&cx) == n {
                break;
            }
        }
    }
    cx.report = true;
    for f in &fs {
        cx.func(f);
    }
    (cx.res, cx.z.n, cx.z.unknown, cx.visits)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let verbose = args.iter().any(|a| a == "-v");
    let mut tot: BTreeMap<(bool, &str), (usize, usize)> = BTreeMap::new();
    println!("{:<26}{:>16}{:>16}{:>16}{:>16}{:>9}", "", "添字(素)", "添字(範囲)", "あふれ(素)", "あふれ(範囲)", "秒");
    for p in args.iter().filter(|a| !a.starts_with('-')) {
        let src = std::fs::read_to_string(p).unwrap();
        let t = std::time::Instant::now();
        let mut row = vec![];
        let mut fails = String::new();
        for plain in [true, false] {
            let (res, nq, unk, vis) = run(&src, plain);
            for kind in ["添字", "あふれ"] {
                let g = |k: &str| if k == "添字" { "添字" } else { "あふれ" };
                let (mut ok, mut n) = (0, 0);
                for (_, v) in res.iter().filter(|((_, k, _), _)| g(k) == kind) {
                    n += 1;
                    ok += *v as usize;
                }
                row.push((plain, kind, ok, n));
                let e = tot.entry((plain, kind)).or_default();
                e.0 += ok;
                e.1 += n;
            }
            for ((l, k, w), _) in res.iter().filter(|x| !x.1) {
                fails += &format!("    {} {l}行 {k}: {w}\n", if plain { "素  " } else { "範囲" });
            }
            if std::env::var("PROF").is_ok() {
                fails += &format!("    PROF {nq} {vis}\n");
            }
            if unk > 0 {
                fails += &format!("    (判定できず打ち切り {unk}回)\n");
            }
        }
        let cell = |p, k| row.iter().find(|r| r.0 == p && r.1 == k).map(|r| format!("{}/{}", r.2, r.3)).unwrap();
        let name = p.rsplit('/').next().unwrap();
        println!(
            "{name:<26}{:>16}{:>16}{:>16}{:>16}{:>9.2}",
            cell(true, "添字"),
            cell(false, "添字"),
            cell(true, "あふれ"),
            cell(false, "あふれ"),
            t.elapsed().as_secs_f64()
        );
        if verbose {
            print!("{fails}");
        }
    }
    println!("合計");
    for ((p, k), (ok, n)) in tot {
        println!("  {k} {}: {ok}/{n} ({:.0}%)", if p { "範囲なし" } else { "範囲あり" }, 100.0 * ok as f64 / n.max(1) as f64);
    }
}
