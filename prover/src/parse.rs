//! 試作用の小さな構文解析器。言語全体ではなく、検査に要る範囲だけを読む。

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Id(String),
    Num(i128, Option<String>),
    P(&'static str),
    Eof,
}

const PUNCT: &[&str] = &[
    "..=", "+|=", "..", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=", "/=", "%=", "+|", "::", "(",
    ")", "{", "}", "[", "]", "<", ">", "+", "-", "*", "/", "%", "=", "!", "|", "&", ",", ";", ":", ".", "@",
];

pub fn lex(src: &str) -> Vec<(Tok, usize)> {
    let c: Vec<char> = src.chars().collect();
    let (mut i, mut line, mut out) = (0, 1, vec![]);
    while i < c.len() {
        if c[i] == '\n' {
            line += 1;
            i += 1;
        } else if c[i].is_whitespace() {
            i += 1;
        } else if c[i] == '/' && c.get(i + 1) == Some(&'/') {
            while i < c.len() && c[i] != '\n' {
                i += 1;
            }
        } else if c[i].is_ascii_digit() {
            let mut n = 0i128;
            while i < c.len() && (c[i].is_ascii_digit() || c[i] == '_') {
                if c[i] != '_' {
                    n = n * 10 + c[i].to_digit(10).unwrap() as i128;
                }
                i += 1;
            }
            let mut suf = String::new();
            while i < c.len() && c[i].is_alphanumeric() {
                suf.push(c[i]);
                i += 1;
            }
            out.push((Tok::Num(n, (!suf.is_empty()).then_some(suf)), line));
        } else if c[i].is_alphabetic() || c[i] == '_' {
            let mut s = String::new();
            while i < c.len() && (c[i].is_alphanumeric() || c[i] == '_') {
                s.push(c[i]);
                i += 1;
            }
            out.push((Tok::Id(s), line));
        } else {
            let rest: String = c[i..(i + 3).min(c.len())].iter().collect();
            let p = PUNCT.iter().find(|p| rest.starts_with(**p)).unwrap_or_else(|| panic!("line {line}: '{}'", c[i]));
            out.push((Tok::P(p), line));
            i += p.len();
        }
    }
    out.push((Tok::Eof, line));
    out
}

#[derive(Clone, Debug)]
pub enum Ty {
    /// 基本の型と、`<lo..hi>` の範囲(両端を含む形に直したもの)
    Int(String, Option<Box<(Expr, Expr)>>),
    Bool,
    Tup(Vec<Ty>),
    Arr(Box<Ty>, Option<Box<Expr>>),
    Vec(Box<Ty>),
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub k: E,
    pub line: usize,
}

#[derive(Clone, Debug)]
pub enum E {
    Num(i128, Option<String>),
    Bool(bool),
    Var(String),
    Bin(&'static str, Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    Field(Box<Expr>, usize),
    Len(Box<Expr>),
    Tup(Vec<Expr>),
    Fill(Box<Expr>, Box<Expr>),
    New(Ty),
    Call(String, Vec<Expr>),
    Method(Box<Expr>, String, Vec<Expr>),
    If(Box<Expr>, Vec<Stmt>, Vec<Stmt>),
    Range(Box<Expr>, Option<Box<Expr>>, bool),
}

#[derive(Clone, Debug)]
pub enum Pat {
    Var(String),
    Tup(Vec<Pat>),
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub k: S,
    pub line: usize,
}

#[derive(Clone, Debug)]
pub enum S {
    Read(Vec<(String, Ty)>),
    Let(Pat, Option<Ty>, Expr),
    Assign(Expr, Option<&'static str>, Expr),
    Expr(Expr, bool),
    While(Expr, Option<Pat>, Vec<Stmt>),
    For(Vec<Expr>, Pat, Vec<Stmt>),
    Break,
    Continue,
    Return(Option<Expr>),
    Assert(Expr),
}

#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    pub params: Vec<(String, Ty, bool)>,
    pub ret: Option<Ty>,
    pub body: Vec<Stmt>,
}

pub struct Parser {
    t: Vec<(Tok, usize)>,
    i: usize,
}

impl Parser {
    pub fn new(src: &str) -> Self {
        Self { t: lex(src), i: 0 }
    }
    fn peek(&self) -> &Tok {
        &self.t[self.i].0
    }
    fn line(&self) -> usize {
        self.t[self.i].1
    }
    fn next(&mut self) -> Tok {
        self.i += 1;
        self.t[self.i - 1].0.clone()
    }
    fn is(&self, p: &str) -> bool {
        matches!(self.peek(), Tok::P(q) if *q == p)
    }
    fn is_id(&self, s: &str) -> bool {
        matches!(self.peek(), Tok::Id(q) if q == s)
    }
    fn eat(&mut self, p: &str) -> bool {
        let r = self.is(p) || self.is_id(p);
        self.i += r as usize;
        r
    }
    fn want(&mut self, p: &str) {
        assert!(self.eat(p), "line {}: expected {p}, got {:?}", self.line(), self.peek());
    }
    fn id(&mut self) -> String {
        match self.next() {
            Tok::Id(s) => s,
            t => panic!("line {}: expected name, got {t:?}", self.line()),
        }
    }

    pub fn program(&mut self) -> Vec<Func> {
        let mut fs = vec![];
        while *self.peek() != Tok::Eof {
            if self.eat("@") {
                while !self.eat(";") {
                    self.i += 1;
                }
                continue;
            }
            self.want("fn");
            let name = self.id();
            self.want("(");
            let mut params = vec![];
            while !self.eat(")") {
                let n = self.id();
                self.want(":");
                let m = self.eat("&") && self.eat("mut");
                params.push((n, self.ty(), m));
                self.eat(",");
            }
            let ret = self.eat("->").then(|| self.ty());
            let body = self.block();
            fs.push(Func { name, params, ret, body });
        }
        fs
    }

    fn ty(&mut self) -> Ty {
        self.eat("&");
        self.eat("mut");
        if self.eat("(") {
            let mut v = vec![];
            while !self.eat(")") {
                v.push(self.ty());
                self.eat(",");
            }
            return Ty::Tup(v);
        }
        if self.eat("[") {
            let t = self.ty();
            let n = self.eat(";").then(|| Box::new(self.expr()));
            self.want("]");
            return Ty::Arr(Box::new(t), n);
        }
        let n = self.id();
        match n.as_str() {
            "bool" => Ty::Bool,
            "Vec" => {
                self.want("<");
                let t = self.ty();
                self.want(">");
                Ty::Vec(Box::new(t))
            }
            _ => {
                let mut r = None;
                if self.eat("<") {
                    let lo = self.add();
                    let incl = self.eat("..=");
                    if !incl {
                        self.want("..");
                    }
                    let hi = self.add();
                    self.want(">");
                    let line = lo.line;
                    let hi = if incl {
                        hi
                    } else {
                        Expr { k: E::Bin("-", Box::new(hi), Box::new(Expr { k: E::Num(1, None), line })), line }
                    };
                    r = Some(Box::new((lo, hi)));
                }
                Ty::Int(n, r)
            }
        }
    }

    pub fn block(&mut self) -> Vec<Stmt> {
        self.want("{");
        let mut v = vec![];
        while !self.eat("}") {
            v.push(self.stmt());
        }
        v
    }

    fn pat(&mut self) -> Pat {
        if self.eat("(") {
            let mut v = vec![];
            while !self.eat(")") {
                v.push(self.pat());
                self.eat(",");
            }
            Pat::Tup(v)
        } else {
            self.eat("mut");
            Pat::Var(self.id())
        }
    }
    fn capture(&mut self) -> Pat {
        self.want("|");
        let mut v = vec![self.pat()];
        while self.eat(",") {
            v.push(self.pat());
        }
        self.want("|");
        if v.len() == 1 { v.pop().unwrap() } else { Pat::Tup(v) }
    }

    fn stmt(&mut self) -> Stmt {
        let line = self.line();
        let k = if self.eat("read") {
            self.want("{");
            let mut v = vec![];
            while !self.eat("}") {
                let n = self.id();
                self.want(":");
                v.push((n, self.ty()));
                self.eat(",");
            }
            self.want(";");
            S::Read(v)
        } else if self.eat("let") {
            let p = self.pat();
            let t = self.eat(":").then(|| self.ty());
            self.want("=");
            let e = self.expr();
            self.want(";");
            S::Let(p, t, e)
        } else if self.eat("while") {
            let c = self.expr();
            let p = self.is("|").then(|| self.capture());
            S::While(c, p, self.block())
        } else if self.eat("for") {
            let es = if self.is("(") {
                // (a, b, 0..) か、(0..n).rev()
                let save = self.i;
                self.i += 1;
                let mut v = vec![self.expr()];
                while self.eat(",") {
                    v.push(self.expr());
                }
                self.want(")");
                if self.is("|") {
                    v
                } else {
                    self.i = save;
                    vec![self.expr()]
                }
            } else {
                vec![self.expr()]
            };
            let p = self.capture();
            S::For(es, p, self.block())
        } else if self.eat("break") {
            self.want(";");
            S::Break
        } else if self.eat("continue") {
            self.want(";");
            S::Continue
        } else if self.eat("return") {
            let e = (!self.is(";")).then(|| self.expr());
            self.want(";");
            S::Return(e)
        } else if self.eat("assert") {
            let e = self.expr();
            self.want(";");
            S::Assert(e)
        } else {
            let e = self.expr();
            let ops = ["=", "+=", "-=", "*=", "/=", "%=", "+|="];
            if let Some(op) = ops.iter().find(|o| self.is(o)) {
                self.i += 1;
                let r = self.expr();
                self.want(";");
                let op = match *op {
                    "=" => None,
                    "+=" => Some("+"),
                    "-=" => Some("-"),
                    "*=" => Some("*"),
                    "/=" => Some("/"),
                    "%=" => Some("%"),
                    _ => Some("+|"),
                };
                S::Assign(e, op, r)
            } else {
                let semi = self.eat(";");
                S::Expr(e, semi)
            }
        };
        Stmt { k, line }
    }

    pub fn expr(&mut self) -> Expr {
        let a = self.or();
        if self.is("..") || self.is("..=") {
            let incl = self.next() == Tok::P("..=");
            let line = a.line;
            let open = self.is(")") || self.is("|") || self.is(",");
            let b = (!open).then(|| Box::new(self.add()));
            return Expr { k: E::Range(Box::new(a), b, incl), line };
        }
        a
    }
    fn bin(&mut self, ops: &[&'static str], sub: fn(&mut Self) -> Expr) -> Expr {
        let mut a = sub(self);
        while let Some(op) = ops.iter().find(|o| self.is(o)) {
            self.i += 1;
            let b = sub(self);
            let line = a.line;
            a = Expr { k: E::Bin(op, Box::new(a), Box::new(b)), line };
        }
        a
    }
    fn or(&mut self) -> Expr {
        self.bin(&["||"], Self::and)
    }
    fn and(&mut self) -> Expr {
        self.bin(&["&&"], Self::cmp)
    }
    fn cmp(&mut self) -> Expr {
        self.bin(&["==", "!=", "<=", ">=", "<", ">"], Self::add)
    }
    fn add(&mut self) -> Expr {
        self.bin(&["+", "-", "+|"], Self::mul)
    }
    fn mul(&mut self) -> Expr {
        self.bin(&["*", "/", "%"], Self::unary)
    }
    fn unary(&mut self) -> Expr {
        let line = self.line();
        if self.eat("!") {
            return Expr { k: E::Not(Box::new(self.unary())), line };
        }
        if self.eat("-") {
            return Expr { k: E::Neg(Box::new(self.unary())), line };
        }
        if self.eat("&") {
            self.eat("mut");
            return self.unary();
        }
        self.postfix()
    }
    fn postfix(&mut self) -> Expr {
        let mut a = self.atom();
        loop {
            let line = self.line();
            if self.eat("[") {
                let i = self.expr();
                self.want("]");
                a = Expr { k: E::Index(Box::new(a), Box::new(i)), line };
            } else if self.eat(".") {
                if let Tok::Num(n, _) = self.peek().clone() {
                    self.i += 1;
                    a = Expr { k: E::Field(Box::new(a), n as usize), line };
                    continue;
                }
                let m = self.id();
                if m == "len" && !self.is("(") {
                    a = Expr { k: E::Len(Box::new(a)), line };
                    continue;
                }
                self.want("(");
                let args = self.args();
                a = Expr { k: E::Method(Box::new(a), m, args), line };
            } else {
                return a;
            }
        }
    }
    fn args(&mut self) -> Vec<Expr> {
        let mut v = vec![];
        while !self.eat(")") {
            v.push(self.expr());
            self.eat(",");
        }
        v
    }
    fn atom(&mut self) -> Expr {
        let line = self.line();
        let k = match self.next() {
            Tok::Num(n, s) => E::Num(n, s),
            Tok::P("(") => {
                let mut v = vec![self.expr()];
                let mut tup = false;
                while self.eat(",") {
                    tup = true;
                    if !self.is(")") {
                        v.push(self.expr());
                    }
                }
                self.want(")");
                if !tup {
                    return v.pop().unwrap();
                }
                E::Tup(v)
            }
            Tok::P("[") => {
                let v = self.expr();
                self.want(";");
                let n = self.expr();
                self.want("]");
                E::Fill(Box::new(v), Box::new(n))
            }
            Tok::Id(s) => match s.as_str() {
                "true" => E::Bool(true),
                "false" => E::Bool(false),
                "if" => {
                    let c = self.expr();
                    let t = self.block();
                    let e = if self.eat("else") {
                        if self.is_id("if") {
                            let line = self.line();
                            let e = self.atom();
                            vec![Stmt { k: S::Expr(e, false), line }]
                        } else {
                            self.block()
                        }
                    } else {
                        vec![]
                    };
                    E::If(Box::new(c), t, e)
                }
                "Vec" => {
                    self.want("::");
                    self.want("new");
                    self.want("<");
                    let t = self.ty();
                    self.want(">");
                    self.want("(");
                    self.want(")");
                    E::New(t)
                }
                _ if self.eat("(") => E::Call(s, self.args()),
                _ => E::Var(s),
            },
            t => panic!("line {line}: unexpected {t:?}"),
        };
        Expr { k, line }
    }
}
