# UNDEFINED

作りかけのプログラミング言語。決めたことは [Issue](https://github.com/Nekozuki0509/undefined/issues) にあります。

## 動かす

```sh
cargo build --release
echo "3 1 2 3" | ./target/release/un run crates/un/tests/atcoder/tessoku-book-a24.un
./target/release/un check crates/un/tests/ok/flow.un   # 実行せずに型だけ調べる
cargo test --release
```

## 今できること (段階2まで)

- 整数・小数・文字列・組・配列・`Option`、`if` / `match` / `for` / `while`、関数、`read` / `print`
- `struct`、`enum`、`union`、継承、`@sealed`、`dyn`、`trait`、`impl`、`const`
- `filter` / `map` / `any` / `all` / `position` に渡す `|x| ..`

書き方の例は [`crates/un/tests/ok`](crates/un/tests/ok)、問題を解いた例は [`crates/un/tests/atcoder`](crates/un/tests/atcoder)、
エラーの例は [`crates/un/tests/ng`](crates/un/tests/ng) にあります。

## 中の流れ

| ファイル (`crates/un/src`) | 役割 |
|---|---|
| `lex.rs` | 文字の並びを、単語に分ける |
| `ast.rs` / `parse.rs` | 単語の並びを、構文木にする |
| `types.rs` | 型と、型の推論 |
| `hir.rs` / `check.rs` | 型を調べ、暗黙の変換を全部書き出した木にする |
| `check/adt.rs` | そのうち、struct・enum・union・継承・trait の部分 |
| `run.rs` | その木をたどって実行する |
| `diag.rs` | エラーの表示 |

## 段階

1. 整数・配列・文字列・分岐・ループ・関数
2. `struct`、enum、union、継承、trait ← 今ここ
3. 範囲や添字の証明
4. エラーと副作用の推論
5. 借用と線形型
6. 機械語の出力
