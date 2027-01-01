//! 言語の動きを、小さな例で確かめる。
//! - `ok/*.un`: `//> ` の行が期待する出力、`//< ` の行が入力
//! - `ng/*.txt`: 1行が1つの例。`//! ` の後が、出るはずのエラー

mod common;

#[test]
fn ok() {
    for f in common::files("ok", "un") {
        let src = std::fs::read_to_string(&f).unwrap();
        let pick = |mark: &str| src.lines().filter_map(|l| l.split_once(mark).map(|x| x.1)).collect::<Vec<_>>().join("\n");
        let (got, e) = common::run(&src, &pick("//< "));
        assert!(e.is_none(), "{}\n{}", f.display(), e.unwrap());
        // このファイルの説明に出てくる印は、行の先頭の `// ` で始まる
        let want = src.lines().filter(|l| !l.starts_with("// ")).filter_map(|l| l.split_once("//> ").map(|x| x.1)).collect::<Vec<_>>().join("\n");
        assert_eq!(got.trim_end(), want, "{}", f.display());
    }
}

fn ng(file: &str, at_check: bool) {
    let path = format!("{}/tests/ng/{file}", env!("CARGO_MANIFEST_DIR"));
    let mut bad = vec![];
    for l in std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.starts_with("//")) {
        let (code, want) = l.split_once("  //! ").expect("`//! ` がありません");
        // main を書いていない例は、main の中身だけを書いたもの
        let src = if code.contains("fn main()") { code.to_string() } else { format!("fn main() {{\n{code}\n}}\n") };
        let checked = un::compile(&src).is_err();
        let e = common::run(&src, "").1.unwrap_or_default();
        if checked != at_check || !e.contains(want) {
            bad.push(format!("{code}\n期待: {want}\n結果: {e}"));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n\n"));
}

#[test]
fn ng_check() {
    ng("check.txt", true);
    ng("types.txt", true);
}

#[test]
fn ng_run() {
    ng("run.txt", false);
}

#[test]
fn deep_recursion() {
    let src = |n: u64| format!("fn r(n: u64) -> u64 {{ if n == 0 {{ 0 }} else {{ 1 + r(n - 1) }} }} fn main() {{ print(r({n})); }}");
    assert_eq!(common::run(&src(50_000), "").0, "50000\n");
    // 深すぎるときは、突然落ちずにエラーになる
    assert!(common::run(&src(100_000_000), "").1.unwrap().contains("呼び出しが深すぎます"));
}

#[test]
fn error_at_japanese() {
    // 日本語で終わる途中のソースでも、エラーを表示できる
    for src in ["fn main() { print(\"猫", "fn main() { } 猫", "fn main() { let s = \"\"\"\n目", "猫"] {
        assert!(common::run(src, "").1.unwrap().starts_with("エラー: "));
    }
}
