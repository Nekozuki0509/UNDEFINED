//! UNDEFINED 言語。段階4の途中まで。失敗しないことを示してから、木のまま実行する。
//!
//! 読む順番: `lex` → `ast` → `parse` → `types` → `hir` → `check` (と `check/adt`) → `run`。`prove` は、実行せずに失敗しないことを示し、`lint` は警告を集める(どちらも `hir` を読む)

pub mod ast;
pub mod builtin;
pub mod check;
pub mod diag;
pub mod expand;
pub mod hir;
pub mod lex;
pub mod lint;
pub mod parse;
pub mod prove;
pub mod run;
pub mod types;

use std::io::Write;

/// 構文と型を調べる。失敗しないことの証明はしない。
pub fn load(src: &str) -> diag::Res<hir::Program> {
    let x = expand::expand(src)?;
    check::check(&parse::parse(&x.text).map_err(|e| Box::new(x.fix(*e)))?, true).map_err(|e| Box::new(x.fix(*e)))
}
/// 全部の検査をする。示せない所は、1つずつのエラーになる。うまくいけば、警告を返す
pub fn compile(src: &str) -> Result<Vec<lint::Warning>, Vec<diag::Error>> {
    let x = expand::expand(src).map_err(|e| vec![*e])?;
    let p = load(&x.text).map_err(|e| vec![x.fix(*e)])?;
    let r = prove::prove(&p);
    let errors = prove::errors(&p, &r);
    if errors.is_empty() { Ok(expand::warnings(&x, lint::warnings(&x.text, &p, &r))) } else { Err(errors.into_iter().map(|e| x.fix(e)).collect()) }
}

/// 実行する。証明はしないので、先に `compile` で調べておく。深い再帰に備えて、`stack` バイトのスタックを用意する。
pub fn exec(src: &str, input: &str, out: &mut (dyn Write + Send), stack: usize) -> Result<(), Box<diag::Error>> {
    exec_with(src, None, input, out, stack)
}
/// 警告に書いたことが本当かも確かめながら、実行する。照合用
pub fn exec_with(src: &str, claims: Option<hir::Claims>, input: &str, out: &mut (dyn Write + Send), stack: usize) -> Result<(), Box<diag::Error>> {
    let x = expand::expand(src)?;
    let text = &x.text;
    std::thread::scope(|s| {
        let go = move || {
            let mut p = check::check(&parse::parse(text)?, claims.is_some())?;
            p.claims = claims.unwrap_or_default();
            run::run(&p, input, out, stack - stack / 8)
        };
        std::thread::Builder::new().stack_size(stack).spawn_scoped(s, go).expect("スレッドを作れません").join().expect("内部エラー")
    })
    .map_err(|e: Box<diag::Error>| Box::new(x.fix(*e)))
}
