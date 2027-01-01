//! UNDEFINED 言語。段階2までの、関数・配列・struct・enum・継承・trait を、木のまま実行する。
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

/// ソースを検査まで済ませる。
pub fn compile(src: &str) -> diag::Res<hir::Program> {
    check::check(&parse::parse(src)?)
}

/// 検査して実行する。深い再帰に備えて、`stack` バイトのスタックを用意する。
pub fn exec(src: &str, input: &str, out: &mut (dyn Write + Send), stack: usize) -> Result<(), Box<diag::Error>> {
    std::thread::scope(|s| {
        let go = move || {
            let p = compile(src)?;
            run::run(&p, input, out, stack - stack / 8)
        };
        std::thread::Builder::new().stack_size(stack).spawn_scoped(s, go).expect("スレッドを作れません").join().expect("内部エラー")
    })
}
