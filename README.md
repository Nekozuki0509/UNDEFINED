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

## 今できること

- 整数・小数・文字列・組・配列・`Option`、`if` / `match` / `for` / `while`、関数、`print`
- 入力: 1つ読む `read<u64>()?` と、まとめて読む `@read { n: usize, a: [u64; n] }?;`。自分の型は `impl Read for P` を書くと読める
- `comptime fn swap(t: Tokens) -> Code match { $a:expr, $b:expr => code { .. }, }` で、独自の書き方を作る。`@swap { x, y }` と呼ぶ。`@read` もこれで作ってある。展開した後のコードは `un expand` で見られる
- `struct`、`enum`、`union`、継承、`@sealed`、`dyn`、`trait`、`impl`、`const`
- `struct` のフィールドにいつも成り立つこと (`parent` のどの要素も `n` 未満、`head < buf.len` など) を、書かなくても調べて証明に使う。自分で書くなら `parent: [usize<0..n>; n]`。書けるのは整数と、その配列 (`Vec` `Deque` も) と組。書いたフィールドは `&mut` で借りられない
- 親が同じ `struct` を並べた `[Dog { .. }, Cat { .. }]` は、`dyn 親` の配列になる
- 自作の型でも使える構文。`has Index<usize, T>` を付けて `index` を書けば `b[i]` と読める。ほかに `b[i] = x` (`IndexSet`)、`for it |x|` (`Iter`)、`B[1, 2]` (`FromList`)、`B["a": 1]` (`FromPairs`)、`<` と並べ替え (`Ord` の `cmp`。書かなければフィールドの順)、表示 (`Show` の `show`。書かなければ `名前 { .. }`)、`+ - * / % ++ & | ^ << >> !`、`+% +|` など、それぞれの `+=` の形
- 変数やフィールドの型に範囲を書く (`let mut n: usize<0..5> = 1;`)。`mut` なら、入れるたびに調べる
- 型の引数 (`fn larger<T has Ord>`、`struct Matrix<const r: usize, const c: usize>`)
- 引数の型で関数を呼び分ける (`fn send { (..) { } (..) { } }`)、既定値、名前つき (`tls: true`)、可変長 (`xs: ...T`)
- 型の変換 (`impl From<A> for B`、`.into()`、`@from(A)`、`@into(B)`、`@implicit`)
- エラー (`error NotFound { id: u64 }`、`fail`、`f()?`、`else { .. }`、`else |e| { .. }`、`else match { .. }`、`match { Ok(..) => .., Err(..) => .. }`)。関数がどのエラーで失敗するかは推論する
- 失敗する関数を値として渡す。`xs.map(|x| load(x)?)?`、`xs.map(load)?`。関数の型や trait に `fails` を書かなければ、入りうる関数や今ある実装のエラーを全部集める。上限を決めるなら `fails E`、`fails _`、`fails !`。`pub` と `sub` は、書かなければ失敗しない
- `@critical error DataLoss { .. }` は、名前を書かないと受けられない。投げる所で `fail @critical e`、`fail @minor e`、ファイル全体で `@file critical(NetError);`、`@file minor(..);` と変えられる。`fails _` には入らない
- `@try(|e| ..)` で、関数の全部の `?` に同じ処理を入れる (`@file try(..);` ならファイル全体)。`@with("ユーザー {id} の保存")` で、失敗したときの説明を足す
- エラーが `main` から抜けるか、途中で止まったら、通ってきた関数と行 (該当する部分に波線) と、別のエラーに変わる前のエラーも表示する
- 関数を値として扱う (`|x| x + n`、`fn(u64) -> u64`)、`Map`、`Set`

書き方の例は [`crates/un/tests/ok`](crates/un/tests/ok)、問題を解いた例は [`crates/un/tests/atcoder`](crates/un/tests/atcoder)、
エラーの例は [`crates/un/tests/ng`](crates/un/tests/ng) にあります。

## 実行時エラーと警告

`un run` と `un check` は、失敗しないと示せない所をエラーにします。示せないときは、`else { .. }` で受けるか、`assert(..)` で確かめるか、止まる計算 `+|` `-|` `*|` や一周する計算 `+%` `-%` `*%` を使います。

**示せなければコンパイルエラーになるもの (10種類)**: 添字の範囲外、ゼロ除算、桁あふれ、`usize<0..n>` の範囲、配列の長さ、`Option` の中身、Map のキー、親から子などの型、終わりの無い範囲、小数から整数への変換

**まだ実行時に止まることがあるもの (5種類)**

| | 無くす予定 |
|---|---|
| `assert` が成り立たない、`unreachable()` に来た | 残す |
| 移動した変数を使った | 段階5 |
| `&mut` の参照の先が、別のものに変わった | 段階5 |
| 再帰が深すぎる | 残る |
| 配列が大きすぎて、メモリに入らない | 残る |

`@file allow(panic);` を書いたファイルでは、上の10種類も実行時に調べます。

`main` から `?` や `fail` で抜けると、エラーを表示して終わります。自分で書いた所だけなので、上には数えていません。

**警告 (18種類)**

| 名前 | 出るとき |
|---|---|
| `unused` | 使っていない変数・引数 / 呼ばれない関数 / 使っていない `struct` `enum` `union` `trait` `const` |
| `unused_result` | 計算や関数の結果を捨てている |
| `unused_assign` | 入れた値が、一度も読まれない |
| `unused_mut` | 書き換えない変数に `mut` が付いている |
| `always` | 条件が、いつも真か、いつも偽 |
| `unreachable_code` | `return` や `break` の後など、来ない文 |
| `endless` | 必ず自分を呼び続ける関数 |
| `needless` | 要らない `else` / 要らない `assert` / 要らない `?` / 要らない `allow(panic)` / 要らない `@suppress` / 効き目の無い `@file critical` `@file minor`、`@try` とその腕、`@with` |

関数だけを見ると要りそうでも、今の呼び出し方なら要らない条件・`else`・`assert` にも、「今の呼び出し方では」と付けて知らせます。
その関数が `pub` か `sub` なら、外から別の呼び方をされるかもしれないので、「弱い警告」にします。trait などに合わせた使わない引数も、同じ分け方です。

わざとなら、`@suppress(名前)` を、宣言か文の前に付けます。ファイル全体なら `@file suppress(名前);` です。
定数に付けた `@suppress(always)` は、その定数を使った条件に効きます。変数・引数・関数は、名前を `_` で始めても `unused` が消えます。

```
@suppress(always)
const DEBUG: bool = false;
```

`match` の来ない腕と、必ず失敗する `assert` は、警告ではなくエラーです。

## 中の流れ

| ファイル (`crates/un/src`) | 役割 |
|---|---|
| `lex.rs` | 文字の並びを、単語に分ける |
| `expand.rs` | `@read` などの `comptime fn` を展開する。後の段階は、展開した後のソースを見る |
| `ast.rs` / `parse.rs` | 単語の並びを、構文木にする |
| `types.rs` | 型と、型の推論 |
| `hir.rs` / `check.rs` | 型を調べ、暗黙の変換を全部書き出した木にする |
| `check/decl.rs` | 型の宣言を読む |
| `check/adt.rs` | struct・enum・union・trait の値を使う側 |
| `check/pick.rs` | 呼ぶ関数を選び、引数を並べる。`From` の変換 |
| `check/inst.rs` | 型の引数ごとに、関数と型を作る |
| `check/func.rs` | 関数の値、`Map`、`Set` |
| `check/fail.rs` | エラー。`fail` と `?` を読んで、関数がどのエラーで失敗するかを集める |
| `check/useful.rs` | `match` の来ない腕を見つける |
| `lint.rs` | 警告を集め、`@suppress` で消したものを除く |
| `run.rs` | その木をたどって実行する |
| `prove/` | 添字の範囲外・桁あふれ・ゼロ除算などが起きないことを、関数をまたいで示す。`inv.rs` が `struct` にいつも成り立つことを探す。`solve.rs` が自作の証明器 |
| `diag.rs` | エラーの表示 |

## 段階

1. 整数・配列・文字列・分岐・ループ・関数
2. `struct`、enum、union、継承、trait、型の引数
3. 範囲や添字の証明
4. エラーの推論 ← 今ここ (副作用は、パッケージを作るときに)
5. 借用と線形型
6. 機械語の出力
