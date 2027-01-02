//! 言語の動きを、小さな例で確かめる。
//! - `ok/*.un`: `//> ` の行が期待する出力、`//< ` の行が入力
//! - `ng/*.txt`: 1行が1つの例。`//! ` の後が、出るはずのエラー

mod common;

#[test]
fn ok() {
    examples_in("ok");
}
/// Exercism の共通問題。`// ----` の行から下は `tools/exercism.py` が作る
#[test]
fn exercism() {
    examples_in("exercism");
}
/// 実行して、`//> ` に書いた出力と比べる
fn examples_in(dir: &str) {
    for f in common::files(dir, "un") {
        let src = std::fs::read_to_string(&f).unwrap();
        let pick = |mark: &str| src.lines().filter_map(|l| l.split_once(mark).map(|x| x.1)).collect::<Vec<_>>().join("\n");
        if let Err(e) = un::compile(&src) {
            panic!("{}", e[0].render(&f.display().to_string(), &src));
        }
        let (got, e) = common::run(&src, &pick("//< "));
        assert!(e.is_none(), "{}\n{}", f.display(), e.unwrap());
        // このファイルの説明に出てくる印は、行の先頭の `// ` で始まる
        let want = src.lines().filter(|l| !l.starts_with("// ")).filter_map(|l| l.split_once("//> ").map(|x| x.1)).collect::<Vec<_>>().join("\n");
        assert_eq!(got.trim_end(), want.trim_end(), "{}", f.display());
        // 展開した後のソースを渡しても、同じように動く
        let x = un::expand::expand(&src).unwrap().text;
        assert!(un::compile(&x).is_ok() && common::run(&x, &pick("//< ")).0 == got, "{}", f.display());
    }
}

/// 1行に1つの例。ソースと、出るはずの文
fn examples(file: &str) -> Vec<(String, String)> {
    let path = format!("{}/tests/ng/{file}", env!("CARGO_MANIFEST_DIR"));
    let one = |l: &str| {
        let (code, want) = l.split_once("  //!").expect("`//!` がありません");
        // main を書いていない例は、main の中身だけを書いたもの
        let src = if code.contains("fn main()") { code.to_string() } else { format!("fn main() {{\n{code}\n}}\n") };
        (src, want.trim_start().to_string())
    };
    std::fs::read_to_string(path).unwrap().lines().filter(|l| !l.starts_with("//")).map(one).collect()
}
fn ng(file: &str, at_check: bool) {
    let mut bad = vec![];
    for (src, want) in examples(file) {
        let checked = un::load(&src).is_err();
        let e = common::run(&src, "").1.unwrap_or_default();
        if checked != at_check || !e.contains(&want) {
            bad.push(format!("{src}\n期待: {want}\n結果: {e}"));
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

/// 型は合っているが、失敗しないと示せないもの
#[test]
fn ng_prove() {
    let mut bad = vec![];
    for (src, want) in examples("prove.txt") {
        let got = un::compile(&src).err().unwrap_or_default();
        let got: Vec<String> = got.iter().map(|e| e.render("test.un", &src)).collect();
        if !got.iter().any(|e| e.contains(&want)) || un::load(&src).is_err() {
            bad.push(format!("{src}\n期待: {want}\n結果: {}", got.join("\n")));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n\n"));
}

#[test]
fn warnings() {
    let mut bad = vec![];
    for (src, want) in examples("warn.txt") {
        let got = match un::compile(&src) {
            Ok(w) => w,
            Err(e) => {
                bad.push(e[0].render("test.un", &src));
                continue;
            }
        };
        let got: Vec<String> = got.iter().map(|e| e.render("test.un", &src)).collect();
        // 何も書いていなければ、警告は出ない
        if if want.is_empty() { !got.is_empty() } else { !got.iter().any(|e| e.contains(&want)) } {
            bad.push(format!("{src}\n期待: {want}\n結果: {}", got.join("\n")));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n\n"));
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
