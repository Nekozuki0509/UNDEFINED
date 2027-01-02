//! 「示せた」と言った所で、実行時に失敗しないかを確かめる。
//! 使い方: `audit <ファイル> < 入力`。食い違いがあれば `BUG` と表示する
use std::io::Read;

#[path = "../tests/common/audit.rs"]
mod audit;

fn main() {
    let src = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input).unwrap();
    // 位置を比べるので、展開した後のソースだけで調べる
    let Ok(x) = un::expand::expand(&src) else { return println!("compile") };
    let src = x.text;
    let Ok(p) = un::load(&src) else { return println!("compile") };
    if let Some(e) = audit::lint(&src, &input) {
        return println!("{e}");
    }
    let sites = un::prove::prove(&p).sites;
    let Err(e) = un::exec(&src, &input, &mut std::io::sink(), 256 << 20) else { return println!("ok") };
    println!("{}", audit::audit(&src, &sites, &e));
}
