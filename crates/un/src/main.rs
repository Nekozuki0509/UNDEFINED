use std::io::{BufWriter, Read, Write};
use std::process::ExitCode;

const USAGE: &str = "使い方:
  un run <ファイル> [引数]  実行する。引数は args() で受け取れる
  un check <ファイル>   実行せずに、型などを検査する
  un prove <ファイル>   範囲外や桁あふれが起きないことを、どこまで示せるか調べる
  un expand <ファイル>  @read などを展開した後のソースを見る";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [cmd, file, rest @ ..] = &args[..] else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    if !["run", "check", "prove", "expand"].contains(&cmd.as_str()) {
        eprintln!("{cmd} というコマンドはありません\n{USAGE}");
        return ExitCode::from(2);
    }
    if cmd != "run" && !rest.is_empty() {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    }
    un::builtin::ARGS.get_or_init(|| rest.to_vec());
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{file} を読めません: {e}");
            return ExitCode::from(2);
        }
    };
    if cmd == "prove" || cmd == "expand" {
        let x = match un::expand::expand(&src) {
            Ok(x) => x,
            Err(e) => return fail(file, &src, &[*e]),
        };
        if cmd == "expand" {
            print!("{}", &x.text[..x.std_at as usize]);
            return ExitCode::SUCCESS;
        }
        return match un::load(&x.text) {
            Ok(p) => {
                report(file, &src, &x, p.steps, &un::prove::prove(&p).sites);
                ExitCode::SUCCESS
            }
            Err(e) => fail(file, &src, &[x.fix(*e)]),
        };
    }
    match un::compile(&src) {
        Ok(w) => w.iter().for_each(|w| eprintln!("{}\n", w.render(file, &src))),
        Err(e) => return fail(file, &src, &e),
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

/// エラーを並べる。多すぎるときは、初めの10個まで
fn fail(file: &str, src: &str, e: &[un::diag::Error]) -> ExitCode {
    let all: Vec<String> = e.iter().take(10).map(|e| e.render(file, src)).collect();
    eprintln!("{}", all.join("\n\n"));
    if e.len() > 10 {
        eprintln!("\nほかに {} 個のエラーがあります", e.len() - 10);
    }
    ExitCode::FAILURE
}

/// 示せなかった所と、種類ごとの数を表示する。
fn report(file: &str, src: &str, x: &un::expand::Expanded, steps: usize, sites: &[un::prove::Site]) {
    for s in sites.iter().filter(|s| !s.ok) {
        println!("{}\n", x.fix(s.error(steps)).render(file, src).replacen("エラー: ", "", 1));
    }
    let mut kinds: Vec<_> = sites.iter().map(|s| s.kind).collect();
    kinds.sort();
    kinds.dedup();
    for k in kinds {
        let n = |ok: bool| sites.iter().filter(|s| s.kind == k && (s.ok || !ok)).count();
        println!("{}: {} か所のうち {} か所を示せた", k.name(), n(false), n(true));
    }
}
