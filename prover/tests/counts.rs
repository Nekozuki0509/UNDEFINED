//! 証明できた数が、記録 (`expected/*.txt`) から変わっていないかを調べる。
//! わざと変えたときは `UPDATE=1 cargo test --release` で書き直す。
//! Z3 の待ち時間に上限があるので、とても遅い機械では数が減ることがある。

use std::process::{Command, Stdio};

fn run(dir: &str) {
    let root = env!("CARGO_MANIFEST_DIR");
    let mut files: Vec<_> = std::fs::read_dir(format!("{root}/{dir}")).unwrap().map(|e| e.unwrap().path()).collect();
    files.sort();
    let out = Command::new(env!("CARGO_BIN_EXE_prover")).args(&files).stdin(Stdio::null()).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    // 行の最後の秒数は、毎回変わるので外す
    let got: String = String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|l| {
            let w: Vec<_> = l.split_whitespace().collect();
            let n = if w[0].ends_with(".un") { w.len() - 1 } else { w.len() };
            w[..n].join(" ") + "\n"
        })
        .collect();
    let path = format!("{root}/expected/{dir}.txt");
    if std::env::var("UPDATE").is_ok() {
        std::fs::write(&path, &got).unwrap();
    }
    assert_eq!(got, std::fs::read_to_string(path).unwrap());
}

#[test]
fn ported() {
    run("t");
}
#[test]
fn classics() {
    run("t2");
}
#[test]
fn broken() {
    run("bad");
}
