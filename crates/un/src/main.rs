use std::io::{BufWriter, Read, Write};
use std::process::ExitCode;

const USAGE: &str = "使い方:
  un run <ファイル>     実行する
  un check <ファイル>   実行せずに、型などを検査する";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [cmd, file] = &args[..] else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    if cmd != "run" && cmd != "check" {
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
    if let Err(e) = un::compile(&src) {
        eprintln!("{}", e.render(file, &src));
        return ExitCode::FAILURE;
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
