//! AtCoder の問題を、公式の入力例で答え合わせする。
//! 入力例は cargo-compete が保存した形 (`*.yml`) のまま使う。

#[path = "common/audit.rs"]
#[allow(unreachable_code)]
mod audit;
mod common;

/// `in: |` と `out: |` の続きを取り出す。
fn cases(yml: &str) -> Vec<(String, String)> {
    let (mut out, mut cur): (Vec<(String, String)>, Option<bool>) = (vec![], None);
    for l in yml.lines() {
        match l {
            "    in: |" => {
                out.push(Default::default());
                cur = Some(true);
            }
            "    out: |" => cur = Some(false),
            _ => match (cur, l.strip_prefix("      ")) {
                (Some(i), Some(s)) => {
                    let c = out.last_mut().unwrap();
                    let t = if i { &mut c.0 } else { &mut c.1 };
                    *t += s;
                    t.push('\n');
                }
                _ if l.is_empty() => {}
                _ => cur = None,
            },
        }
    }
    out
}

#[test]
fn samples() {
    let (mut n, mut bad) = (0, vec![]);
    for f in common::files("atcoder", "un") {
        let src = std::fs::read_to_string(&f).unwrap();
        let cs = cases(&std::fs::read_to_string(f.with_extension("yml")).unwrap());
        let name = f.file_stem().unwrap().to_string_lossy().into_owned();
        assert!(!cs.is_empty(), "{name} に入力例がありません");
        match un::compile(&src) {
            Ok(w) => bad.extend(w.iter().map(|w| w.render(&name, &src))),
            Err(e) => bad.push(e[0].render(&name, &src)),
        }
        for (i, (input, want)) in cs.iter().enumerate() {
            n += 1;
            bad.extend(audit::lint(&src, input));
            let (got, e) = common::run(&src, input);
            if name == "abc404-a" {
                // 答えが何通りもある問題。S に無い小文字なら、どれでも正しい
                let g = got.trim_end();
                if g.len() != 1 || !g.as_bytes()[0].is_ascii_lowercase() || input.contains(g) {
                    bad.push(format!("{name}: {got}"));
                }
                continue;
            }
            if e.is_some() || got.trim_end() != want.trim_end() {
                bad.push(format!("{name} の例{}\n期待: {want}\n結果: {got}\n{}", i + 1, e.unwrap_or_default()));
            }
        }
    }
    assert!(bad.is_empty(), "{} 件中 {} 件が違います\n\n{}", n, bad.len(), bad.join("\n\n"));
    println!("{n} 件");
}
