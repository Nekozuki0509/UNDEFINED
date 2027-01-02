# Liquet

作りかけのプログラミング言語。決めたことは [Issue](https://github.com/Nekozuki0509/Liquet/issues) にあります。

今どこまでできていて、次に何をするかは [進み具合](#進み具合) にあります。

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
- 組み込みの型にも、自分の trait を足せる (`impl Hello for u8 { .. }`、`impl<T has Hello> Hello for Vec<T> { .. }`)。`if x |v|` `?` `else` は、`has Unwrap<T>` を付けた型でも使える
- `print` `min` `max` は、値として渡せる (`v.fold(0, max)`)。同じ名前の関数を自分で書けば、そちらが使われる
- 文字列・文字・小数・並びの関数: `replace` `split_whitespace` `to_uppercase` `sin` `zip` `chunks` `sorted_by` など。並びのものは [`std.un`](crates/un/src/std.un) に、この言語で書いてある
- 表示の指定: `{x:.2}` `{x:>8}` `{x:05}` `{x:x}`
- 変数やフィールドの型に範囲を書く (`let mut n: usize<0..5> = 1;`)。`mut` なら、入れるたびに調べる
- 型の引数 (`fn larger<T has Ord>`、`struct Matrix<const r: usize, const c: usize>`)
- 引数の型で関数を呼び分ける (`fn send { (..) { } (..) { } }`)、既定値、名前つき (`tls: true`)、可変長 (`xs: ...T`)
- 型の変換 (`impl From<A> for B`、`.into()`、`@from(A)`、`@into(B)`、`@implicit`)
- エラー (`error NotFound { id: u64 }`、`fail`、`f()?`、`else { .. }`、`else |e| { .. }`、`else match { .. }`、`match { Ok(..) => .., Err(..) => .. }`)。関数がどのエラーで失敗するかは推論する
- 失敗する関数を値として渡す。`xs.map(|x| load(x)?)?`、`xs.map(load)?`。関数の型や trait に `fails` を書かなければ、入りうる関数や今ある実装のエラーを全部集める。上限を決めるなら `fails E`、`fails _`、`fails !`。`pub` と `sub` は、書かなければ失敗しない
- `@critical error DataLoss { .. }` は、名前を書かないと受けられない。投げる所で `fail @critical e`、`fail @minor e`、ファイル全体で `@file critical(NetError);`、`@file minor(..);` と変えられる。`fails _` には入らない
- `@try(|e| ..)` で、関数の全部の `?` に同じ処理を入れる (`@file try(..);` ならファイル全体)。`@with("ユーザー {id} の保存")` で、失敗したときの説明を足す
- エラーが `main` から抜けるか、途中で止まったら、通ってきた関数と行 (該当する部分に波線) と、別のエラーに変わる前のエラーも表示する
- `if b == 0 fail Bad;` や `v.pop() else return;` のように、抜けるだけなら `{ }` を省ける。失敗を無視するときは `if s.parse<i64>() |Ok(n)| { .. }` と書く
- いくつかの腕に共通の処理は `any => { 共通の処理 match { 腕 } }` にまとめる
- 関数を値として扱う (`|x| x + n`、`fn(u64) -> u64`)、`Map`、`Set`

書き方の例は [`crates/un/tests/ok`](crates/un/tests/ok)、問題を解いた例は [`crates/un/tests/atcoder`](crates/un/tests/atcoder) と [`crates/un/tests/exercism`](crates/un/tests/exercism)、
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
| `expand.rs` | `@read` などの `comptime fn` を展開する。この後は、展開した後のソースを使う |
| `ast.rs` / `parse.rs` | 単語の並びを、構文木にする |
| `types.rs` | 型と、型の推論 |
| `hir.rs` / `check.rs` | 型を調べ、暗黙の変換を全部書き出した木にする |
| `check/decl.rs` | 型の宣言を読む |
| `check/adt.rs` | struct・enum・union・trait の値を使う側 |
| `check/pick.rs` | 呼ぶ関数を選び、引数を並べる。`From` の変換 |
| `check/inst.rs` | 型の引数ごとに、関数と型を作る |
| `check/func.rs` | 関数の値、`Map`、`Set` |
| `check/fail.rs` | エラー。`fail` と `?` を読んで、関数がどのエラーで失敗するかを集める |
| `builtin.rs` / `std.un` | 最初からあるメソッド。`std.un` は、使った関数だけをプログラムの後ろに付ける |
| `check/prim.rs` | 組み込みの型に足した trait |
| `check/useful.rs` | `match` の来ない腕を見つける |
| `lint.rs` | 警告を集め、`@suppress` で消したものを除く |
| `run.rs` | その木をたどって実行する |
| `prove/` | 添字の範囲外・桁あふれ・ゼロ除算などが起きないことを、関数をまたいで示す。`inv.rs` が `struct` にいつも成り立つことを探す。`solve.rs` が自作の証明器 |
| `diag.rs` | エラーの表示 |

## 進み具合

**今ここ: 4-7b「元の言語より狭まっている所を、元に戻す」**

| 段階 | できるようになること | 状態 |
|---|---|---|
| 1 | 計算、配列、文字列、分岐、ループ、関数 | ✅ 終わり |
| 2 | 自分の型、継承、型の引数、関数の呼び分け | ✅ 終わり |
| 3 | 範囲外や桁あふれが起きないことを、実行前に確かめる | ✅ 終わり |
| 4 | エラー処理と、自分で書き方を作る機能 | 🔨 11個のうち6個が終わり |
| 5 | 移動した変数や、借りたままの書き換えを、実行前に見つける | まだ |
| 6 | 機械語にして速くする | まだ |
| 7 | ファイルを分ける、ライブラリを使う | まだ |
| 8 | 同時に動かす | まだ |

段階7と8の順番は仮です。今は、プログラムを木のままたどって実行しているので、速さは出ません。速くなるのは段階6です。

### 段階4: エラー処理と、自分で書き方を作る機能 🔨

- [x] **4-1 エラーを書く** ([#26](https://github.com/Nekozuki0509/Liquet/pull/26))
  - [x] `error` `fail` `?` `else` `match { Ok(..) => .., Err(..) => .. }`
  - [x] 関数がどのエラーで失敗するかを、書かなくても調べる
- [x] **4-2 失敗する関数を、値として渡す** ([#27](https://github.com/Nekozuki0509/Liquet/pull/27))
  - [x] `xs.map(|x| load(x)?)?`
  - [x] 通ってきた関数と行を表示する
- [x] **4-3 エラーを見落とさない仕組み** ([#28](https://github.com/Nekozuki0509/Liquet/pull/28)、[#29](https://github.com/Nekozuki0509/Liquet/pull/29))
  - [x] `@critical`: 名前を書かないと受けられないエラー
  - [x] `@try` と `@with`: 全部の `?` に同じ処理と説明を足す
- [x] **4-4 フィールドにいつも成り立つことを調べる** ([#30](https://github.com/Nekozuki0509/Liquet/pull/30))
  - [x] `parent` の要素が全部 `n` 未満、などを書かなくても見つけて、証明に使う
- [x] **4-5 独自の書き方を作る** ([#31](https://github.com/Nekozuki0509/Liquet/pull/31))
  - [x] `comptime fn swap(t: Tokens)` と宣言して、`@swap { x, y }` と呼ぶ
  - [x] `read { .. }` を言語から外して、この機能で作った `@read { .. }` にする
- [x] **4-6 自作の型を、組み込みの型と同じように使えるようにする**
  - [x] `b[i]`、`for b |x|`、`<`、`print(b)`、`B[1, 2]`、`++` などの演算子 ([#32](https://github.com/Nekozuki0509/Liquet/pull/32))
  - [x] 範囲を書いた変数を `mut` にできる ([#32](https://github.com/Nekozuki0509/Liquet/pull/32))
  - [x] 組み込みの型に trait を足す: `impl Hello for u8 { .. }` ([#34](https://github.com/Nekozuki0509/Liquet/pull/34))
  - [x] `if x |v|`、`?`、`else` を、自作の型でも使う ([#34](https://github.com/Nekozuki0509/Liquet/pull/34))
  - [x] `print` `min` `max` を、ふつうの関数と同じように扱う: 値として渡す、自分で書き直す ([#34](https://github.com/Nekozuki0509/Liquet/pull/34))
- [x] **4-7 外の一覧やテスト集と比べて、抜けを埋める**
  - [x] PLDB の機能一覧 174 項目を、ある・まだ・入れないに分ける: [docs/features.md](docs/features.md) ([#35](https://github.com/Nekozuki0509/Liquet/pull/35))
  - [x] 文字列や並びの関数、`0o17` `1e3` `/* */`、表示の桁数、コマンドの引数 ([#35](https://github.com/Nekozuki0509/Liquet/pull/35))
  - [x] Exercism の共通問題を62問書いて、983件の答えを自動で比べる ([#36](https://github.com/Nekozuki0509/Liquet/pull/36))
  - [x] Exercism を書いて長かった所を短く書けるようにする: `if c fail Bad;`、`|Ok(x)|`、共通の処理を持つ腕 `any => { .. match { .. } }` ([#37](https://github.com/Nekozuki0509/Liquet/pull/37))
- [ ] **4-7b 元の言語より狭まっている所を、元に戻す** ← 今ここ
  - [x] パターン: `A(x) | B(x)`、`x @ 1..5`、`[a, .., z]`、定数、`..3`、`if a is Some(x) && x > 2`、確かめた後の型 ([#38](https://github.com/Nekozuki0509/Liquet/pull/38))
  - [ ] 関数と並び: 関数の中の `fn`、`P::g` を値に、引数の分解、`step_by` `retain`、終わりの無い並び
  - [ ] 型と trait: `+=` だけの演算子、右が別の型の演算子、親の trait、関連型、`type U = u64;`、`struct M(u8);`、数の付いた `enum`、全部の型への `impl`
  - [ ] `union` とオーバーロード: 共通のフィールド、`"a" | "b"`、オーバーロードへの自動の振り分け、`@foo { .. }` を置ける場所
- [ ] **4-8 関数や型を書き換える印を、自分で作る**
  - [ ] コンパイル中に型を調べる: フィールドの名前と型、付いている trait
  - [ ] `struct` などを受け取って、メソッドを足す: `@json struct User { .. }`
  - [ ] 関数を受け取って、前後に処理を足す: `@timer fn work() { .. }`
  - [ ] 似た `impl` を並べる: `comptime for [u8, u16] |T| { .. }`
  - [ ] `@try` と `@with` をこの機能で作り直し、言語から外す
- [ ] **4-9 名前と見た目を整える**
  - [ ] 何も書かなければ、そのモジュールの中だけで見える。パッケージの中に見せるのは `pkg`
  - [ ] コンソールに出る文を、全部英語にする
  - [ ] コマンドを `liq`、拡張子を `.lqt` に変える (今は `un` と `.un`)
- [ ] **4-10 警告を増やす** (一覧は [#25](https://github.com/Nekozuki0509/Liquet/issues/25))
  - [ ] 同じものを2回書いた: `x = x`、`if` と `else` の中身が同じ
  - [ ] 使っていないフィールド、`enum` の値、型の引数
  - [ ] 条件が変わらないループ、必ず1周で終わるループ、空の範囲
  - [ ] 重複したキーやパターン、要らない `as` や `== true`
- [ ] **4-11 証明を強くし、後片付けを足す**
  - [ ] 渡した `|i| v[i]` を、実際に渡される `i` の範囲だけで示す
  - [ ] trait の関数の戻り値の範囲を、今ある実装全部から決める
  - [ ] `defer`: 関数や `{ }` を抜けるときに、必ず動く処理

### 段階5: 借用と、使い忘れを防ぐ型

これが終わると、移動した変数と `&mut` の行き先の、2種類の実行時エラーが無くなります。

- [ ] **5-1 移動した変数を使っていたら、実行前にエラーにする**
- [ ] **5-2 借りている間の書き換えを、実行前にエラーにする**
  - [ ] 別のフィールドや別の要素なら、同時に借りられる
  - [ ] 添字が違うことは、段階3の証明で確かめる
- [ ] **5-3 今できない書き方を、できるようにする**
  - [ ] `&mut` を返す関数、`&mut b[i]`
  - [ ] `for &b |x|` を自作の型で使う
  - [ ] 変数に入れた `|x| ..` の中で、外の変数を書き換える
  - [ ] どこから借りたかを、書かなくても調べる (ライフタイムの記号は無し)
- [ ] **5-4 変数が消えるときの、自動の後片付け** (形は、段階5を始める前に決める)
- [ ] **5-5 使い忘れを防ぐ型 `@linear`**
  - [ ] `@consume`: `commit()` を忘れたらエラー
  - [ ] `@on_error`: 途中で失敗したら、自動で `rollback()`
- [ ] **5-6 必要な所だけ自動で複製する `@autoclone`** (ファイル全体の `@file allow(clone);` は使える)

### 段階6: 機械語の出力

細かい分け方は、段階5が終わってから決めます。

- [ ] 機械語を作る方法を決める (LLVM、Cranelift、自作など)
- [ ] 段階5の結果を使って、値を置く場所と片付ける時を決める
- [ ] 段階1〜5のものを、全部機械語で動かす
- [ ] 今の実行のしかたと結果が同じになるかを、全部のテストで比べる
- [ ] AtCoder の問題で、Rust と速さを比べる

### 段階7: パッケージ

- [ ] ファイルを分ける: `use`、モジュール
- [ ] `package.toml` と、ライブラリの取り込み
- [ ] `api.lock`: 外に見せている関数の条件が変わったら知らせる
- [ ] 副作用: 通信やファイルを使う関数を自動で調べ、パッケージごとに許可する
- [ ] 他人のパッケージを許可つきで開ける・差し替える: `[open]` `[patch]`
- [ ] jar のような1つのファイルにまとめる。後から置いた mod を読み込む

### 段階8: 並行処理

- [ ] 軽いスレッド: `scope` `spawn` `timeout`
- [ ] `lock m |v| { .. }` と、途中で落ちないことの確認
- [ ] 別のスレッドに渡してよい型かを、自動で調べる
- [ ] `Shared<T>` `Weak<T>` `Atomic<T>` `Mutex<T>`、`static`

### どの段階に入れるか、まだ決めていないもの

- [ ] 型に条件を付ける: `type Port : u16 where self >= 1;`
- [ ] 中身は同じでも混ざらない型: `@distinct type UserId = u64;`
- [ ] その場で作る無名の型 (#7)
- [ ] 足りない引数を自動で渡す `@implicit` (#5)
- [ ] 途中で値を返していく `yield`
- [ ] `++` でつなげたビットを、逆に分ける
- [ ] 小数を正確に計算する `@exact`、分数の `Ratio`、必要な桁まで後から計算する `Real`
- [ ] 配列のパターンなど、ほかの言語にある機能 ([#25](https://github.com/Nekozuki0509/Liquet/issues/25))

<details>
<summary>終わった段階1〜3の中身</summary>

**段階1** ([#16](https://github.com/Nekozuki0509/Liquet/pull/16))

- [x] 整数 (`u1`〜`u128`)、小数、文字列、組、配列
- [x] `if` `match` `for` `while`、関数、入出力

**段階2** ([#18](https://github.com/Nekozuki0509/Liquet/pull/18)、[#19](https://github.com/Nekozuki0509/Liquet/pull/19)、[#20](https://github.com/Nekozuki0509/Liquet/pull/20))

- [x] `struct` `enum` `union`、継承、`trait`
- [x] 型の引数、`|x| ..`、`Map` と `Set`
- [x] 引数の型で関数を呼び分ける、既定値、`From` と `.into()`

**段階3** ([#21](https://github.com/Nekozuki0509/Liquet/pull/21)〜[#24](https://github.com/Nekozuki0509/Liquet/pull/24))

- [x] 添字の範囲外、桁あふれ、ゼロ除算などが起きないことを、実行前に示す
- [x] 引数と戻り値の条件を、関数をまたいで調べる
- [x] 示せない所はコンパイルエラーにする (10種類)
- [x] 警告と `@suppress`

</details>
