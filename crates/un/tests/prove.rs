//! 実行せずに示せるかの検査を確かめる。
//! - `prove/trap.txt`: 実行すると失敗するもの。失敗する所を「示せた」と言ってはいけない
//! - `prove/ng`: わざと間違えたもの。必ず、示せない所がある
//! - `prove/ok`: 正しいもの。いくつ示せたかを `prove/rate.txt` に記録してある
//!   示せる数が増えたときは `UPDATE=1 cargo test` で書き直す

#[path = "common/audit.rs"]
mod audit;
mod common;

use un::prove::{Site, prove};

fn sites(src: &str) -> Vec<Site> {
    prove(&un::load(src).unwrap_or_else(|e| panic!("{}", e.render("test.un", src)))).sites
}
/// 実行して、失敗したら、そこが示せなかった所かを返す。
fn check(src: &str) -> String {
    // 位置を比べるので、展開した後のソースで調べる
    let src = &un::expand::expand(src).unwrap_or_else(|e| panic!("{}", e.render("test.un", src))).text;
    let s = sites(src);
    match un::exec(src, "", &mut std::io::sink(), 64 << 20) {
        Ok(()) => "ok".into(),
        Err(e) => audit::audit(src, &s, &e),
    }
}
fn lines(file: &str) -> Vec<String> {
    let path = format!("{}/tests/{file}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.starts_with("//")).map(String::from).collect()
}

#[test]
fn traps() {
    for src in lines("prove/trap.txt") {
        let r = check(&src);
        assert!(r.starts_with("hit"), "{r}\n{src}");
    }
}

#[test]
fn no_false_proof() {
    for l in lines("ng/run.txt") {
        let code = l.split("  //! ").next().unwrap();
        let src = if code.contains("fn main()") { code.to_string() } else { format!("fn main() {{\n{code}\n}}\n") };
        let r = check(&src);
        assert!(!r.starts_with("BUG"), "{r}\n{src}");
    }
}

#[test]
fn bad_programs() {
    for f in common::files("prove/ng", "un") {
        let src = std::fs::read_to_string(&f).unwrap();
        assert!(sites(&src).iter().any(|s| !s.ok), "{}", f.display());
    }
}

#[test]
fn rate() {
    let mut got = String::new();
    for dir in ["prove/ok", "atcoder"] {
        for f in common::files(dir, "un") {
            let s = sites(&std::fs::read_to_string(&f).unwrap());
            let mut kinds: Vec<_> = s.iter().map(|s| s.kind).collect();
            kinds.sort();
            kinds.dedup();
            got += &format!("{dir}/{}", f.file_stem().unwrap().display());
            for k in kinds {
                let n = |ok: bool| s.iter().filter(|s| s.kind == k && (s.ok || !ok)).count();
                got += &format!(" {} {}/{}", k.name(), n(true), n(false));
            }
            got.push('\n');
        }
    }
    let path = format!("{}/tests/prove/rate.txt", env!("CARGO_MANIFEST_DIR"));
    if std::env::var("UPDATE").is_ok() {
        std::fs::write(&path, &got).unwrap();
    }
    assert_eq!(got, std::fs::read_to_string(&path).unwrap(), "示せた数が変わりました。正しければ UPDATE=1 cargo test で書き直します");
}
