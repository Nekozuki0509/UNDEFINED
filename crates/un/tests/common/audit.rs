//! 「示せた」と言った所で、実行時に失敗していないかを見る。
use un::prove::{Kind, Site};

/// 失敗した所が、示せなかった所なら `hit`、ここで扱わない失敗なら `skip`、食い違いなら `BUG`
pub fn audit(src: &str, sites: &[Site], e: &un::diag::Error) -> String {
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
        ("終わりの無い", None),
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
    match sites.iter().find(|s| s.kind == *kind && s.span == e.span) {
        Some(s) if !s.ok => format!("hit {kind:?}"),
        // 呼ぶ側に条件を求めた所なら、守れない呼び出しのほうが「示せない」になっている
        Some(s) if sites.iter().any(|c| !c.ok && c.from.as_ref().is_some_and(|f| f.1 == s.span || src_fn(src, f.1) == src_fn(src, s.span))) => format!("hit {kind:?} (呼ぶ側)"),
        Some(_) => format!("BUG 示せたはずの所で失敗: {} {:?}", e.msg, e.span),
        None if src[e.span.lo as usize..e.span.hi as usize].chars().all(|c| c.is_alphanumeric() || c == '_') => "skip".into(),
        None => format!("BUG 調べていない所で失敗: {} {:?}", e.msg, e.span),
    }
}
/// この場所がどの関数の中か。一番近い、前にある `fn` の位置
fn src_fn(src: &str, s: un::diag::Span) -> Option<usize> {
    src[..s.lo as usize].rfind("fn ")
}
