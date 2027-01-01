//! UNDEFINED 言語。段階3まで。失敗しないことを示してから、木のまま実行する。
//!
//! 読む順番: `lex` → `ast` → `parse` → `types` → `hir` → `check` (と `check/adt`) → `run`。`prove` は、実行せずに失敗しないことを示す(`hir` を読む)

pub mod ast;
pub mod check;
pub mod diag;
pub mod hir;
pub mod lex;
pub mod parse;
pub mod prove;
pub mod run;
pub mod types;

use std::io::Write;

/// 構文と型を調べる。失敗しないことの証明はしない。
pub fn load(src: &str) -> diag::Res<hir::Program> {
    check::check(&parse::parse(src)?)
}
/// 全部の検査をする。示せない所は、1つずつのエラーになる。うまくいけば、警告を返す
pub fn compile(src: &str) -> Result<Vec<diag::Error>, Vec<diag::Error>> {
    let p = load(src).map_err(|e| vec![*e])?;
    let r = prove::prove(&p);
    let errors = prove::errors(src, &p, &r);
    if errors.is_empty() { Ok(r.warnings()) } else { Err(errors) }
}

/// 実行する。証明はしないので、先に `compile` で調べておく。深い再帰に備えて、`stack` バイトのスタックを用意する。
pub fn exec(src: &str, input: &str, out: &mut (dyn Write + Send), stack: usize) -> Result<(), Box<diag::Error>> {
    std::thread::scope(|s| {
        let go = move || {
            let p = load(src)?;
            run::run(&p, input, out, stack - stack / 8)
        };
        std::thread::Builder::new().stack_size(stack).spawn_scoped(s, go).expect("スレッドを作れません").join().expect("内部エラー")
    })
}
