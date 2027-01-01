# UNDEFINED

作りかけのプログラミング言語。決めたことは [Issue](https://github.com/Nekozuki0509/undefined/issues) にあります。

## 動かす

```sh
cargo build --release
echo "3 1 2 3" | ./target/release/un run crates/un/tests/atcoder/tessoku-book-a24.un
./target/release/un check crates/un/tests/ok/flow.un   # 実行せずに型だけ調べる
./target/release/un prove crates/un/tests/prove/ok/04_lcs.un   # 範囲外や桁あふれが起きないことを、どこまで示せるか
cargo test --release
```

## 今できること (段階2まで)

- 整数・小数・文字列・組・配列・`Option`、`if` / `match` / `for` / `while`、関数、`read` / `print`
- `struct`、`enum`、`union`、継承、`@sealed`、`dyn`、`trait`、`impl`、`const`
- 型の引数 (`fn larger<T has Ord>`、`struct Matrix<const r: usize, const c: usize>`)
- 引数の型で関数を呼び分ける (`fn send { (..) { } (..) { } }`)、既定値、名前つき (`tls: true`)、可変長 (`xs: ...T`)
- 型の変換 (`impl From<A> for B`、`.into()`、`@from(A)`、`@into(B)`、`@implicit`)
- 関数を値として扱う (`|x| x + n`、`fn(u64) -> u64`)、`Map`、`Set`

書き方の例は [`crates/un/tests/ok`](crates/un/tests/ok)、問題を解いた例は [`crates/un/tests/atcoder`](crates/un/tests/atcoder)、
エラーの例は [`crates/un/tests/ng`](crates/un/tests/ng) にあります。

## 実行時エラーと警告

`un run` と `un check` は、失敗しないと示せない所をエラーにします。示せないときは、`else { .. }` で受けるか、`assert(..)` で確かめるか、止まる計算 `+|` `-|` `*|` や一周する計算 `+%` `-%` `*%` を使います。

**示せなければコンパイルエラーになるもの (10種類)**: 添字の範囲外、ゼロ除算、桁あふれ、`usize<0..n>` の範囲、配列の長さ、`Option` の中身、Map のキー、親から子などの型、終わりの無い範囲、小数から整数への変換

**まだ実行時に止まることがあるもの (6種類)**

| | 無くす予定 |
|---|---|
| `else` の無い `read` に、合わない入力が来た | 段階4 |
| `assert` が成り立たない | 残す |
| 移動した変数を使った | 段階5 |
| `&mut` の参照の先が、別のものに変わった | 段階5 |
| 再帰が深すぎる | 残る |
| 配列が大きすぎて、メモリに入らない | 残る |

`@file allow(panic);` を書いたファイルでは、上の10種類も実行時に調べます。

**警告 (1種類)**: 一度も呼ばれない関数 (中を調べていないため)

## 中の流れ

| ファイル (`crates/un/src`) | 役割 |
|---|---|
| `lex.rs` | 文字の並びを、単語に分ける |
| `ast.rs` / `parse.rs` | 単語の並びを、構文木にする |
| `types.rs` | 型と、型の推論 |
| `hir.rs` / `check.rs` | 型を調べ、暗黙の変換を全部書き出した木にする |
| `check/decl.rs` | 型の宣言を読む |
| `check/adt.rs` | struct・enum・union・trait の値を使う側 |
| `check/pick.rs` | 呼ぶ関数を選び、引数を並べる。`From` の変換 |
| `check/inst.rs` | 型の引数ごとに、関数と型を作る |
| `check/func.rs` | 関数の値、`Map`、`Set` |
| `run.rs` | その木をたどって実行する |
| `prove/` | 添字の範囲外・桁あふれ・ゼロ除算などが起きないことを、関数をまたいで示す。`solve.rs` が自作の証明器 |
| `diag.rs` | エラーの表示 |

## 段階

1. 整数・配列・文字列・分岐・ループ・関数
2. `struct`、enum、union、継承、trait、型の引数
3. 範囲や添字の証明 ← 今ここ
4. エラーと副作用の推論
5. 借用と線形型
6. 機械語の出力
