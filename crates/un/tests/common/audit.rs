//! 「示せた」と言った所で、実行時に失敗していないかを見る。
use un::prove::{Kind, Site};

/// 警告したことが、実際に動かしたときも正しいかを見る。間違っていれば、その説明を返す
#[allow(unreachable_code)]
pub fn lint(src: &str, input: &str) -> Option<String> {
    let p = un::load(src).ok()?;
    let r = un::prove::prove(&p);
    let w = un::lint::warnings(src, &p, &r);
    let mut claims: un::hir::Claims = r.always.iter().map(|(s, yes)| (*s, Some(*yes))).collect();
    claims.extend(r.holds.iter().map(|s| (*s, Some(true))));
    claims.extend(r.needless.iter().chain(&r.fails).map(|s| (*s, None)));
    claims.extend(w.iter().filter(|w| w.name == "unused_assign").map(|w| (w.error.span, None)));
    // 要らないはずの mut を消しても、型の検査に通る
    for m in w.iter().filter(|w| w.name == "unused_mut") {
        let (a, z) = (m.error.span.lo as usize, m.error.span.hi as usize);
        let cut = format!("{}{}{}", &src[..a], src[a..z].replacen("mut ", "", 1), &src[z..]);
        if let Err(e) = un::load(&cut) {
            return Some(format!("BUG mut を消せない: {}", e.render("", &cut)));
        }
    }
    // 要らないはずの assert を本当に消しても、示せない所は増えない
    if !r.holds.is_empty() {
        let mut cut = src.to_string();
        for s in r.holds.iter().rev() {
            let (a, z) = (src[..s.lo as usize].rfind("assert").unwrap(), s.hi as usize + src[s.hi as usize..].find(';').unwrap());
            cut.replace_range(a..=z, "");
        }
        let bad = |r: &un::prove::Report| r.sites.iter().filter(|s| !s.ok).count();
        let now = un::load(&cut).map(|p| bad(&un::prove::prove(&p)));
        if !now.as_ref().is_ok_and(|n| *n <= bad(&r)) {
            return Some(format!("BUG assert を消せない: {}\n{cut}", now.map_or_else(|e| e.render("", &cut), |n| n.to_string())));
        }
    }
    let run = |c| {
        let mut out = vec![];
        let e = un::exec_with(src, c, input, &mut out, 256 << 20).err().map(|e| (e.msg, e.span));
        (out, e)
    };
    let (old, new) = (run(None), run(Some(claims.clone())));
    (old != new).then(|| format!("BUG 警告と違う: {:?} {:?} {claims:?}", old.1, new.1))
}

/// 失敗した所が、示せなかった所なら `hit`、ここで扱わない失敗なら `skip`、食い違いなら `BUG`
pub fn audit(src: &str, sites: &[Site], e: &un::diag::Error) -> String {
    // 自分で `?` と書いて伝えたもの
    if e.msg.starts_with("main が失敗しました") {
        return "skip main".into();
    }
    // 入力の誤り、移動、assert、深すぎる再帰は、ここでは示さない
    let table = [
        ("入力", None),
        ("読めません", None),
        ("1文字では", None),
        ("引いた結果", None),
        ("移動して", None),
        // 参照の先が変わるのは、段階5の借用の検査で防ぐ
        ("別のものに変わって", None),
        ("assert", None),
        ("深すぎ", None),
        ("終わりの無い", Some(Kind::End)),
        ("整数にできません", Some(Kind::Float)),
        ("添字が範囲の外", Some(Kind::Index)),
        ("範囲から外れて", Some(Kind::Index)),
        ("0 で割って", Some(Kind::Zero)),
        ("収まりません", Some(Kind::Over)),
        ("128ビット", Some(Kind::Over)),
        ("入っていません", Some(Kind::Range)),
        ("配列の長さが -", Some(Kind::Len)),
        ("配列の長さが", None),
        ("配列のはず", Some(Kind::Len)),
        ("値がありません", Some(Kind::Some)),
        ("キー", Some(Kind::Key)),
        ("型", Some(Kind::Type)),
        ("ではありません", Some(Kind::Type)),
    ];
    let Some((_, kind)) = table.iter().find(|t| e.msg.contains(t.0)) else { return format!("BUG 知らない失敗: {}", e.msg) };
    let Some(kind) = kind else { return "skip".into() };
    // 呼ぶ側に条件を求めた所なら、守れない呼び出しのほうが「示せない」になっている
    let asked = |at| sites.iter().any(|c| !c.ok && c.from.as_ref().is_some_and(|f| src_fn(src, f.at) == src_fn(src, at)))
        // 1つの呼び出しが2つの条件を破っていると、出るのは片方だけ。通ってきた呼び出しの中にあればよい
        || sites.iter().any(|c| !c.ok && c.from.is_some() && e.via.iter().any(|v| v.0 == c.span));
    match sites.iter().find(|s| s.kind == *kind && s.span == e.span) {
        Some(s) if !s.ok => format!("hit {kind:?}"),
        _ if asked(e.span) => format!("hit {kind:?} (呼ぶ側)"),
        Some(_) => format!("BUG 示せたはずの所で失敗: {} {:?}", e.msg, e.span),
        // 小数からの変換は、大きさも1か所で調べている
        None if sites.iter().any(|s| s.kind == Kind::Float && !s.ok && e.span.lo <= s.span.lo && s.span.hi <= e.span.hi) => "hit Float".into(),
        None if src[e.span.lo as usize..e.span.hi as usize].chars().all(|c| c.is_alphanumeric() || c == '_') => "skip".into(),
        None => format!("BUG 調べていない所で失敗: {} {:?}", e.msg, e.span),
    }
}
/// この場所がどの関数の中か。一番近い、前にある `fn` の位置
fn src_fn(src: &str, s: un::diag::Span) -> Option<usize> {
    src[..s.lo as usize].rfind("fn ")
}
