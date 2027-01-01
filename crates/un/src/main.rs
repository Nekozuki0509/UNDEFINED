use std::io::{BufWriter, Read, Write};
use std::process::ExitCode;

const USAGE: &str = "使い方:
  un run <ファイル>     実行する
  un check <ファイル>   実行せずに、型などを検査する
  un prove <ファイル>   範囲外や桁あふれが起きないことを、どこまで示せるか調べる(試験中)";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [cmd, file] = &args[..] else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    if !["run", "check", "prove"].contains(&cmd.as_str()) {
        eprintln!("{cmd} というコマンドはありません\n{USAGE}");
        return ExitCode::from(2);
    }
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{file} を読めません: {e}");
            return ExitCode::from(2);
        }
    };
    let p = match un::compile(&src) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{}", e.render(file, &src));
            return ExitCode::FAILURE;
        }
    };
    if cmd == "prove" {
        report(file, &src, &un::prove::prove(&p));
        return ExitCode::SUCCESS;
    }
    if cmd == "check" {
        println!("問題は見つかりませんでした");
        return ExitCode::SUCCESS;
    }
    let mut input = String::new();
    if let Err(e) = std::io::stdin().read_to_string(&mut input) {
        eprintln!("入力を読めません: {e}");
        return ExitCode::from(2);
    }
    let mut out = BufWriter::new(std::io::stdout());
    let r = un::exec(&src, &input, &mut out, 4 << 30);
    let _ = out.flush();
    match r {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{}", e.render(file, &src));
            ExitCode::from(101)
        }
    }
}

/// 示せなかった所と、種類ごとの数を表示する。
fn report(file: &str, src: &str, sites: &[un::prove::Site]) {
    for s in sites.iter().filter(|s| !s.ok) {
        let help = s.need.as_ref().map(|n| format!("足りないこと: {n}"));
        let e = un::diag::Error { span: s.span, msg: format!("示せない ({})", s.kind.name()), help };
        println!("{}\n", e.render(file, src).replacen("エラー: ", "", 1));
    }
    let mut kinds: Vec<_> = sites.iter().map(|s| s.kind).collect();
    kinds.sort();
    kinds.dedup();
    for k in kinds {
        let (ok, all) = (sites.iter().filter(|s| s.kind == k && s.ok).count(), sites.iter().filter(|s| s.kind == k).count());
        println!("{}: {all} か所のうち {ok} か所を示せた", k.name());
    }
}
