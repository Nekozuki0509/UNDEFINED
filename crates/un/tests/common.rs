#![allow(unreachable_code)]
use std::path::{Path, PathBuf};

/// ソースを実行し、出力と、止まった理由を返す。
pub fn run(src: &str, input: &str) -> (String, Option<String>) {
    let mut out = vec![];
    let e = un::exec(src, input, &mut out, 512 << 20).err();
    (String::from_utf8(out).unwrap(), e.map(|e| e.render("test.un", src)))
}

pub fn files(dir: &str, ext: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join(dir);
    let mut v: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == ext)).collect();
    v.sort();
    v
}
