# ほかの言語の機能との比較

[PLDB](https://pldb.io/lists/allFeatures.html) にある、プログラミング言語の機能の一覧 (174項目、2027-01-02) と比べたもの。**ある 111、まだ 32、入れない 31**。

名前は PLDB のまま。段階の番号は [README の進み具合](../README.md#進み具合) のもの。

## まだ

| 機能 | いつ、どう |
|---|---|
| File Imports | 段階7 |
| Module Pattern | 段階7 |
| Access Modifiers | 4-9 (今は `pri` だけ効く) |
| Disk Output | 段階7 (副作用と一緒に) |
| Message Passing | 段階8 |
| Type Aliases | `type U = u64;`。未定 |
| Pipes | メソッドをつなげて書く。専用の記号は未定 |
| Function Composition | 関数を返す関数で書ける。専用の記号は未定 |
| Threads | 段階8 |
| Namespaces | 段階7 |
| Fixed Point Numbers | 未定 (#25) |
| hasExports | 段階7 |
| Units of Measure | 未定 (#25) |
| Typed Holes | `todo()`。検討中 (#25) |
| Partial Application | `\|x\| f(1, x)` で書く。専用の記号は未定 |
| Dependent types | 長さと範囲だけ。広げるかは未定 |
| Breakpoints | 段階6 |
| Streams | 段階7 |
| Generators | `yield`。未定 |
| Symbol Tables | 4-8 (型を調べる) |
| Explicit Standard Library | 段階7 |
| hasGlobalScope | `static`。段階8 |
| Dispose Blocks Pattern | 4-11 (`defer`)、5-4 |
| Source Maps | 段階6 (行の情報) |
| Lazy Evaluation | 小数の `Real` だけ。未定 (#25) |
| Decimals | 未定 (#25) |
| hasTimestamps | 段階7 (副作用と一緒に) |
| Refinement Types | 範囲は書ける。`type Port : u16 where ..` は未定 |
| Implicit Arguments | `@implicit` (#5) |
| Decorators | 4-8 |
| hasBuiltInRegex | 未定 |
| Zippers | 標準ライブラリ。未定 |

## 入れない

| 機能 | 代わりや理由 |
|---|---|
| Semantic Indentation | `{ }` で区切る |
| Pointers | 参照だけ。生のポインタは `unsafe` の中 (#13) |
| Garbage Collection | 持ち主が消えたら片付ける |
| Case Insensitive Identifiers |  |
| Multiple Inheritance | 親は1つ。`trait` はいくつでも (#3) |
| Increment and decrement operators | `x += 1` |
| Null | `Option` |
| Regular Expression Syntax Sugar | ライブラリで足りる |
| Mixins | `trait` の既定の本体で足りる |
| Homoiconicity |  |
| Manual Memory Management | `unsafe` の中だけ (#13) |
| Async Await | 軽いスレッドにする (#15) |
| Single Pass Compiler | 宣言の順番を問わないため |
| Prefix Notation |  |
| Gotos | ラベル付きの `break` で足りる |
| Dynamic Typing |  |
| hasUserDefinedOperators | 新しい記号は作れない。今ある記号は自作の型で使える (#11) |
| Postfix Notation | `match` だけ後ろに置く |
| Multiple Dispatch | 引数の型での呼び分けは、実行前に決める (#6) |
| hasSymbols | `enum` で足りる |
| Magic Getters and Setters |  |
| hasGradualTypes |  |
| Dynamic Properties | `Map` で足りる |
| Duck Typing | `has` を書く |
| S-Expressions |  |
| Processor Registers | 段階6の後のインラインアセンブラだけ |
| Monad | `?` と `and_then` で足りる |
| hasIds |  |
| Clobs | データベースの型 |
| hasBlobs | `Vec<u8>` |
| canUseQuestionMarksAsPartOfIdentifier | `?` は失敗を伝える記号 |

## ある

| 機能 | 書き方 |
|---|---|
| Comments | `//` |
| Line Comments | `//` |
| Strings | `"a"` |
| Print() Debugging | `print(x)` |
| MultiLine Comments | `/* */`(入れ子可) |
| Integers | `u8`〜`u128`、`i8`〜`i128` など |
| Floats | `f64` |
| Booleans | `bool` |
| Hexadecimals | `0xff` |
| Conditionals | `if` |
| Functions | `fn` |
| Assignment | `x = 1;` |
| While Loops | `while` |
| Octals | `0o17` |
| Binary Literals | `0b101` |
| Standard Library | `std.un` と組み込み |
| Type Inference | `let x = 1;` |
| Static Typing |  |
| Lists | `Vec[1, 2]` |
| Operator Overloading | `has Add` など |
| Constants | `const` |
| Classes | `struct` と継承 |
| Pattern Matching | `match` |
| Macros | `comptime fn` |
| Exceptions | `error` と `fail` (大域脱出ではない) |
| Switch Statements | `match` |
| Case Sensitivity |  |
| Inheritance | `struct Dog : Animal` |
| Structs | `struct` |
| Enums | `enum` |
| Scientific Notation | `1e3` |
| Generics | `fn f<T>` |
| Directives | `@file allow(panic);` |
| Constructors | `P { x: 1 }`、`P::new()` |
| Bitwise Operators | `& \| ^ << >>` |
| Zero-based numbering |  |
| Multiline Strings | `""" """` |
| Maps | `Map["a": 1]` |
| Infix Notation |  |
| Anonymous Functions | `\|x\| x + 1` |
| hasForLoops | `for 0..n \|i\|` |
| hasForEachLoops | `for xs \|x\|` |
| Range Operator | `0..n` |
| hasEscapeCharacters | `\n`、`\u{3042}` |
| Algebraic Data Type | `enum`、`A \| B` |
| Interfaces | `trait` |
| Expressions |  |
| Doc comments | `///`(表示する道具はまだ) |
| Variadic Functions | `xs: ...T` |
| First-Class Functions | `v.map(f)` |
| hasContinue |  |
| hasBreak |  |
| canReadCommandLineArgs | `args()` |
| Ternary operators | `if c { a } else { b }` |
| Single Dispatch | `dyn` |
| Operators |  |
| Iterators | `has Iter<T>` |
| Here Document | `""" """` |
| Type Casting | `x as u8`、`as%` |
| Assert Statements | `assert(..)` |
| Unicode Identifers | `let 数 = 1;` |
| Type Annotations | `let x: u8` |
| Function Overloading | `fn f { (..) { } (..) { } }` |
| Destructuring | `let (a, b) = t;` |
| Unary Operators | `-x`、`!x` |
| Type Classes | `trait` と `has` |
| Single-Type Arrays | `[u8; 3]` |
| hasIfs |  |
| hasFnArguments |  |
| Default Parameters Pattern | `fn f(a: u8 = 1)` |
| Binary Operators |  |
| Shebang | `#!` |
| Variable Substitution Syntax | `"{x}"` |
| Structural Typing | 組と `A \| B` だけ。無名の型は #7 |
| Polymorphism |  |
| Named Arguments | `f(b: 1)` |
| hasIfElses |  |
| hasBoundedCheckedArrays | 実行前に確かめる |
| hasVoidFunctions |  |
| Union Types | `A \| B` |
| Type Parameters |  |
| hasStringConcatOperator | `++` |
| Sets | `Set[1, 2]` |
| hasReservedWords |  |
| References | `&x`、`&mut x` |
| Methods |  |
| Map Functions | `v.map(..)` |
| hasValueReturnedFunctions |  |
| Templates | `code { .. }` |
| Static Methods | `P::new()` |
| Statements |  |
| hasStatementTerminatorCharacter | `;` |
| hasSelfOrThisWord | `self` |
| Labels | `a: for ..` |
| Characters | `'a'` |
| hasArraySlicingSyntax | `v[1..3]` |
| Virtual function | `dyn Animal` |
| hasTryCatch | `f() else match { .. }` |
| hasRequiredMainFunction |  |
| Method Chaining |  |
| hasMemberVariables |  |
| Implicit Type Casting | 情報が減らないものだけ (#8) |
| hasDynamicSizedArrays | `Vec` |
| Merges Whitespace |  |
| Letter-first Identifiers |  |
| Traits | `trait` |
| Runtime Guards | `match` の `if` |
| Triples | `(1, 2, 3)` |
| Pairs | `(1, 2)` |
| hasMethodOverloading |  |
| Abstract Types | 本体の無いメソッド |
