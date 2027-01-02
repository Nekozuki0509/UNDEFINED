#!/usr/bin/env python3
"""Exercism の共通問題の入力と答えから、テストを作る。

使い方:
  git clone --depth 1 https://github.com/exercism/problem-specifications /tmp/spec
  python3 tools/exercism.py /tmp/spec

crates/un/tests/exercism/*.un の、MARK の行より上は人が書いた答え。下はこのスクリプトが作り直す。
関数の名前は問題の property、引数の名前は input の鍵を、`a_b` の形にしたもの。
合わせられない問題は、`// case: f(a, b)` と書けば、その式を呼ぶ (a や b は input の鍵)。
"""
import json
import pathlib
import re
import sys

MARK = "// ---- ここから下は tools/exercism.py が作る ----"
TESTS = pathlib.Path(__file__).resolve().parent.parent / "crates/un/tests/exercism"


def snake(s):
    return re.sub(r"(?<=[a-z0-9])([A-Z])", r"_\1", s).lower()


def split(s):
    """括弧の外の `,` で分ける"""
    out, depth, now = [], 0, ""
    for c in s:
        depth += (c in "<([{") - (c in ">)]}")
        if c == "," and depth == 0:
            out.append(now.strip())
            now = ""
        else:
            now += c
    return out + [now.strip()] if now.strip() else out


def funcs(src):
    """関数の名前から、引数 [(名前, 型)] と戻り値の型"""
    out = {}
    for m in re.finditer(r"^fn (\w+)(?:<.*?>)?\((.*?)\)(?: -> (.*?))? (?:\{|match)", src, re.M):
        ps = [p.split(":", 1) for p in split(m[2])]
        out[m[1]] = ([(n.replace("mut ", "").strip(), t.strip()) for n, t in ps], m[3] or "()")
    return out


def lit(v, t):
    """JSON の値を、型 `t` の式にする"""
    if t.startswith("&["):
        return "&[" + ", ".join(lit(x, t[2:-1]) for x in v) + "]"
    if t.startswith("&") and t != "&str":
        return "&" + lit(v, t[1:])
    if t in ("String", "&str"):
        v = "".join(x for x in ("" if v is None else str(v)))
        return '"' + re.sub(r'["\\]', lambda m: "\\" + m[0], v).replace("{", "{{").replace("}", "}}").replace("\n", "\\n").replace("\t", "\\t").replace("\r", "\\r") + '"'
    if t == "char":
        return "'" + ("\\" if v in "'\\" else "") + v + "'"
    if t == "bool":
        return "true" if v else "false"
    if t == "f64":
        return repr(float(v))
    if m := re.fullmatch(r"Option<(.*)>", t):
        return "None" if v is None else f"Some({lit(v, m[1])})"
    if m := re.fullmatch(r"(Vec|Set)<(.*)>", t):
        return m[1] + "[" + ", ".join(lit(x, m[2]) for x in v) + "]"
    if m := re.fullmatch(r"Map<(.*)>", t):
        k, x = split(m[1])
        return "Map[" + ", ".join(f"{lit(a, k)}: {lit(b, x)}" for a, b in v.items()) + "]" if v else "Map::new()"
    if t.startswith("("):
        v = list(v.values()) if isinstance(v, dict) else v
        return "(" + ", ".join(lit(x, y) for x, y in zip(v, split(t[1:-1]))) + ")"
    return str(v)


def show(v, t):
    """型 `t` の値を print したときの文字列"""
    if isinstance(v, dict) and "error" in v:
        return "error"
    if m := re.fullmatch(r"Option<(.*)>", t):
        return "None" if v is None else f"Some({show(v, m[1])})"
    if m := re.fullmatch(r"(?:Vec|Set)<(.*)>", t):
        b = "{}" if t.startswith("Set") else "[]"
        return b[0] + ", ".join(show(x, m[1]) for x in v) + b[1]
    if m := re.fullmatch(r"Map<(.*)>", t):
        k, x = split(m[1])
        return "{" + ", ".join(f"{show(a, k)}: {show(b, x)}" for a, b in v.items()) + "}"
    if t.startswith("("):
        v = list(v.values()) if isinstance(v, dict) else v
        return "(" + ", ".join(show(x, y) for x, y in zip(v, split(t[1:-1]))) + ")"
    if t == "bool":
        return "true" if v else "false"
    if t == "f64":
        return str(int(v)) if float(v).is_integer() else repr(float(v))
    if isinstance(v, dict):
        # 自作の型は、フィールドを組の形で表示するもの
        return "(" + ", ".join(show(x, "") for x in v.values()) + ")"
    return str(v)


def cases(v):
    for x in v:
        yield from cases(x["cases"]) if "cases" in x else [x]


def make(path, spec):
    src = path.read_text().split(MARK)[0].rstrip()
    data = list(cases(json.loads((spec / "exercises" / path.stem / "canonical-data.json").read_text())["cases"]))
    # 後の版で直された問題は、直したほうだけを使う
    old = {x.get("reimplements") for x in data}
    data = [x for x in data if x["uuid"] not in old]
    fs, out, body = funcs(src), [], []
    calls = dict(re.findall(r"^// case (\w+): (.*)$", src, re.M))
    skip = re.findall(r"^// skip: (\S+)", src, re.M)
    count = skipped = 0
    for x in data:
        if any(x["uuid"].startswith(s) for s in skip):
            skipped += 1
            continue
        p = x["property"]
        name = snake(p) if snake(p) in fs else None
        if p in calls:
            name = re.match(r"(\w+)\(", calls[p])[1]
        if name is None:
            sys.exit(f"{path.name}: {snake(p)} という関数がありません")
        params, ret = fs[name]
        vals = {snake(k): v for k, v in x["input"].items()}
        if p in calls:
            vals = {f"_{i}": eval(a, {}, dict(x["input"])) for i, a in enumerate(split(calls[p][len(name) + 1 : -1]))}
        args = [vals.get(n, list(vals.values())[i] if i < len(vals) else None) for i, (n, _) in enumerate(params)]
        call = f"{name}({', '.join(lit(v, t) for v, (_, t) in zip(args, params))})"
        fails = any(isinstance(y["expected"], dict) and "error" in y["expected"] for y in data if y["property"] == p)
        count += 1
        want = show(x["expected"], ret).split("\n")
        code = f'if {call} |x| {{ print(x); }} else {{ print("error"); }}' if fails else f"print({call});"
        body.append(f"    // {x['description']}\n    {code}" + "".join(f"\n    //> {w}" for w in want))
    groups = [body[i : i + 10] for i in range(0, len(body), 10)]
    for i, g in enumerate(groups):
        out.append(f"fn cases_{i}() {{\n" + "\n".join(g) + "\n}")
    out.append("fn main() {\n" + "".join(f"    cases_{i}();\n" for i in range(len(groups))) + "}")
    path.write_text(f"{src}\n\n{MARK}\n" + "\n".join(out) + "\n")
    return count, skipped


def main():
    spec = pathlib.Path(sys.argv[1])
    only = sys.argv[2:]
    n = total = 0
    for f in sorted(TESTS.glob("*.un")):
        if only and f.stem not in only:
            continue
        c, s = make(f, spec)
        n, total = n + 1, total + c
        if s:
            print(f"{f.stem}: {s} 件を外した")
    print(f"{n} 問、{total} 件")


if __name__ == "__main__":
    main()
