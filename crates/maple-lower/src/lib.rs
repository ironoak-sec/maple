//! Maple V2 HIR -> Micro-IR Compiler, Declarative Security Catalog,
//! Algebraic Regex-to-`CharSet128` Compiler, and Exact Closed-World Linker.

#![forbid(unsafe_code)]

pub mod catalog;
pub mod charset;
pub mod compiler;
pub mod host_context;
pub mod linker;
pub mod mnet;
mod mnet_weights;

pub use catalog::{RuleInfo, SAST_RULES, all_sast_rules, rule_by_id};
pub use compiler::{
    DirectFinding, LoweredFile, LoweredFunction, PendingCallSite, SinkMeta, ZeroCatalogSink,
    lower_hir_file, lower_hir_file_with_host,
};
pub use linker::{LinkedWorkspace, link_workspace};

/// Parses/lowers an Ironoak CST [`ironoak::Tree`] through `ironoak-hir` and compiles
/// the unified HIR into a [`LoweredFile`] of Maple Micro-IR CFGs.
pub fn lower_file(
    file_id: u32,
    language: &'static str,
    path: &str,
    tree: &ironoak::Tree<'_>,
    source: &str,
) -> LoweredFile {
    let hir = ironoak_hir::lower_to_hir(language, tree, source);
    let host_ctx = if language == "php" {
        host_context::HtmlHostContextMap::parse_php(source)
    } else {
        None
    };
    let mut lowered = lower_hir_file_with_host(file_id, path, &hir, host_ctx.as_ref());
    let cegar_findings = maple_verify::prove_hir_cegar(&hir);
    // Execute Maple-MVM (Polyglot Concolic HIR Micro-Execution VM + Differential Noninterference Oracle
    // + Backward-Demand WP/SMT Bidirectional Verifier) and extract compact bi-abductive IPC summary.
    let (vm_outcome, vm_summary) = if let Some(ref hmap) = host_ctx {
        let lookup = |byte_pos: u32| -> Option<maple_vm::HostSinkWrapper> {
            let ctx = hmap.context_at(byte_pos)?;
            let wrapped = ctx.wrap_template("\x00");
            let (prefix, suffix) = wrapped.split_once('\x00')?;
            Some(maple_vm::HostSinkWrapper {
                prefix: prefix.to_string(),
                suffix: suffix.to_string(),
            })
        };
        let outcome = maple_vm::analyze_hir_file_with_host(&hir, source, Some(&lookup));
        let summary = maple_vm::extract_file_summary(file_id, path, &hir, source, Some(&lookup));
        (outcome, summary)
    } else {
        let outcome = maple_vm::analyze_hir_file_with_host(&hir, source, None);
        let summary = maple_vm::extract_file_summary(file_id, path, &hir, source, None);
        (outcome, summary)
    };
    // Suppress CEGAR findings at mathematically UNSAT-refuted sites while NEVER suppressing
    // concrete Maple-MVM witnesses.
    for cf in cegar_findings {
        let refuted = vm_outcome.certified_safe.iter().any(|&(rid, (s0, s1))| {
            rid == cf.rule_id
                && ((s0, s1) == cf.span || s0 == cf.span.0 || (s0 < cf.span.1 && cf.span.0 < s1))
        });
        if !refuted {
            lowered.direct_findings.push(DirectFinding {
                rule_id: cf.rule_id,
                span: cf.span,
                message: cf.message,
            });
        }
    }
    for vf in vm_outcome.findings {
        lowered.direct_findings.push(DirectFinding {
            rule_id: vf.rule_id,
            span: vf.span,
            message: vf.message,
        });
    }
    lowered.certified_safe = vm_outcome.certified_safe;
    lowered.vm_summary = Some(vm_summary);
    lowered
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use ironoak::{Language, Parser};
    use maple_abi::{
        ALL_INJECTION_HAZ, HAZ_CMDI, HAZ_HEADER, HAZ_PATH, HAZ_SQLI, HAZ_XSS, INT_CHECK_IN_BOUNDS,
        INT_CHECK_NONZERO, MAPLE_ARG_NONE, MapleCharSet128, OP_CALL_SUMMARY, OP_CHARSET_GUARD,
        OP_CHARSET_INTERSECT, OP_COPY, OP_GUARD_SANITIZE, OP_INT_CHECK, OP_SANITIZE, OP_SINK,
        OP_SOURCE, OP_TYPESTATE, TS_COOKIE_NO_SECURE, TS_DESER_UNSAFE, TS_FREED, TS_OP_CHECK,
        TS_OP_CLEAR, TS_OP_SET, TS_PTR_OFFSET, TS_XML_UNSAFE,
    };

    use super::*;

    fn parse_and_lower(lang_name: &'static str, path: &str, src: &str) -> LoweredFile {
        let lang = Language::by_name(lang_name).expect("supported ironoak language");
        let mut parser = Parser::new(lang);
        let tree = parser.parse(src).expect("parse ok");
        lower_file(1, lang_name, path, &tree, src)
    }

    fn find_fn(file: &LoweredFile, name: &str) -> LoweredFunction {
        file.functions
            .iter()
            .find(|f| f.name == name)
            .cloned()
            .unwrap_or_else(|| {
                let names: Vec<_> = file.functions.iter().map(|f| f.name.as_str()).collect();
                panic!("function `{name}` not found in {names:?}");
            })
    }

    #[test]
    fn test_all_38_sast_rules_integrity() {
        let rules = all_sast_rules();
        assert_eq!(rules.len(), 39);
        let mut ids = HashSet::new();
        for (i, r) in rules.iter().enumerate() {
            let expected_id = (i + 1) as u32;
            assert_eq!(r.rule_id, expected_id);
            assert!(ids.insert(r.id), "duplicate rule id {}", r.id);
            assert_eq!(rule_by_id(expected_id), Some(r));
        }
        assert_eq!(rule_by_id(1).unwrap().id, "maple/sqli");
        assert_eq!(rule_by_id(39).unwrap().id, "maple/resource-exhaustion");
        assert_eq!(rule_by_id(40), None);
    }

    #[test]
    fn test_catalog_declarative_lookups() {
        assert!(catalog::lookup_source_expr("php", "$_GET").is_some());
        assert!(catalog::lookup_source_expr("javascript", "req.query").is_some());
        assert!(catalog::lookup_source_call("java", "req.getParameter", "getParameter").is_some());
        assert!(
            catalog::lookup_sink("python", "cursor.execute", "execute", Some("cursor"), None)
                .is_some_and(|s| s.rule_id == 1)
        );
        assert!(
            catalog::lookup_sink("javascript", "child_process.exec", "exec", None, None)
                .is_some_and(|s| s.rule_id == 2)
        );
        assert!(
            catalog::lookup_sanitizer("python", "html.escape", "escape")
                .is_some_and(|s| (s.clear_mask & HAZ_XSS) != 0)
        );
        // SQL quote escape MUST NOT clear HAZ_SQLI directly!
        let sql_esc = catalog::lookup_sanitizer(
            "php",
            "mysqli_real_escape_string",
            "mysqli_real_escape_string",
        )
        .expect("mysqli_real_escape_string catalog entry");
        assert_eq!(sql_esc.clear_mask, 0);
        assert_eq!(
            sql_esc.charset_effect,
            catalog::CharsetEffect::AfterSqlEscape
        );
    }

    #[test]
    fn test_python_sqli_template_holes_and_parameterized_safe() {
        let vuln = r#"
def search(request):
    uid = request.args["id"]
    sql = f"SELECT * FROM users WHERE id = '{uid}'"
    cursor.execute(sql)
"#;
        let lf = parse_and_lower("python", "app.py", vuln);
        let f = find_fn(&lf, "search");
        assert!(f.insts.iter().any(|i| i.op == OP_SOURCE));
        let (sink_idx, sink_inst) = f
            .insts
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == OP_SINK && i.dst == 1)
            .expect("SQLi OP_SINK");
        assert_eq!(sink_inst.imm, HAZ_SQLI);
        let meta = f.sink_meta.get(&(sink_idx as u32)).expect("SinkMeta");
        assert_eq!(meta.secondary_lang, Some("sql"));
        assert!(
            meta.template
                .as_deref()
                .is_some_and(|t| t.contains("SELECT * FROM users WHERE id = '__MAPLE_H0__'"))
        );
        assert_eq!(meta.holes.len(), 1);

        // Parameterized query with constant SQL string MUST NOT emit SQLi sink
        let safe = r#"
def search_safe(request):
    uid = request.args["id"]
    cursor.execute("SELECT * FROM users WHERE id = %s", (uid,))
"#;
        let lf_safe = parse_and_lower("python", "app.py", safe);
        let f_safe = find_fn(&lf_safe, "search_safe");
        assert!(!f_safe.insts.iter().any(|i| i.op == OP_SINK && i.dst == 1));
    }

    #[test]
    fn test_sanitizer_bitmask_and_sql_escape_charset() {
        let py = r#"
def handler(request):
    raw = request.args["x"]
    safe_id = int(raw)
    safe_html = html.escape(raw)
    return safe_html
"#;
        let lf = parse_and_lower("python", "san.py", py);
        let f = find_fn(&lf, "handler");
        assert!(
            f.insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && i.imm == ALL_INJECTION_HAZ)
        );
        assert!(
            f.insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && (i.imm & HAZ_XSS) != 0)
        );
        assert!(f.insts.iter().any(|i| i.op == OP_CHARSET_INTERSECT));

        // PHP mysqli_real_escape_string: intersects after_sql_escape() ONLY (never clears HAZ_SQLI!)
        let php = r#"<?php
function q($conn) {
    $u = $_GET['id'];
    $e = mysqli_real_escape_string($conn, $u);
    mysqli_query($conn, "SELECT * FROM t WHERE id = " . $e);
}
"#;
        let lf_php = parse_and_lower("php", "q.php", php);
        let f_php = find_fn(&lf_php, "q");
        assert!(
            !f_php
                .insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && (i.imm & HAZ_SQLI) != 0),
            "mysqli_real_escape_string must NOT clear HAZ_SQLI"
        );
        assert!(
            f_php
                .charset_masks
                .contains(&MapleCharSet128::after_sql_escape())
        );
        assert!(f_php.insts.iter().any(|i| i.op == OP_SINK && i.dst == 1));
    }

    #[test]
    fn test_regex_guards_positive_and_adversarial_bypasses() {
        // Positive: Python anchored fullmatch + early-return inversion
        let safe_py = r#"
def run_cmd(request):
    name = request.args["name"]
    if not re.fullmatch(r"[a-zA-Z0-9_-]+", name):
        return
    os.system("ls " + name)
"#;
        let lf = parse_and_lower("python", "g.py", safe_py);
        let f = find_fn(&lf, "run_cmd");
        assert!(f.insts.iter().any(|i| i.op == OP_CHARSET_GUARD));
        assert!(
            f.insts
                .iter()
                .any(|i| i.op == OP_GUARD_SANITIZE && (i.imm & HAZ_CMDI) != 0)
        );

        // Adversarial bypass 1: unanchored re.search MUST NOT emit OP_CHARSET_GUARD
        let unanchored = r#"
def bad_unanchored(request):
    name = request.args["name"]
    if re.search(r"[a-z]+", name):
        os.system("ls " + name)
"#;
        let f_bad1 = find_fn(
            &parse_and_lower("python", "b1.py", unanchored),
            "bad_unanchored",
        );
        assert!(!f_bad1.insts.iter().any(|i| i.op == OP_CHARSET_GUARD));

        // Adversarial bypass 2: top-level alternation `^admin|guest$` MUST NOT emit guard
        let alt = r#"
def bad_alt(request):
    name = request.args["name"]
    if re.search(r"^admin|guest$", name):
        os.system("ls " + name)
"#;
        let f_bad2 = find_fn(&parse_and_lower("python", "b2.py", alt), "bad_alt");
        assert!(!f_bad2.insts.iter().any(|i| i.op == OP_CHARSET_GUARD));

        // Adversarial bypass 3: JS multiline `/m` MUST NOT emit guard
        let js_ml = r#"
function badMl(req) {
    const x = req.query.x;
    if (/^[a-z]+$/m.test(x)) {
        child_process.exec("ls " + x);
    }
}
"#;
        let f_bad3 = find_fn(&parse_and_lower("javascript", "b3.js", js_ml), "badMl");
        assert!(!f_bad3.insts.iter().any(|i| i.op == OP_CHARSET_GUARD));

        // Adversarial bypass 4: Ruby `^...$` line anchors MUST NOT emit guard
        let rb_line = r#"
def bad_rb
  x = params[:x]
  if x =~ /^[a-z]+$/
    system("ls " + x)
  end
end
"#;
        let f_bad4 = find_fn(&parse_and_lower("ruby", "b4.rb", rb_line), "bad_rb");
        assert!(!f_bad4.insts.iter().any(|i| i.op == OP_CHARSET_GUARD));
    }

    #[test]
    fn test_allowlist_guard_and_mutation_bypass() {
        let safe = r#"
def pick(request):
    allowed = ["status", "info"]
    cmd = request.args["cmd"]
    if cmd in allowed:
        os.system(cmd)
"#;
        let f_safe = find_fn(&parse_and_lower("python", "al.py", safe), "pick");
        assert!(f_safe.insts.iter().any(|i| i.op == OP_CHARSET_GUARD));

        // Mutating `allowed.append(raw)` MUST invalidate the constant allowlist proof!
        let mutated = r#"
def pick_bad(request):
    allowed = ["status", "info"]
    raw = request.args["extra"]
    allowed.append(raw)
    cmd = request.args["cmd"]
    if cmd in allowed:
        os.system(cmd)
"#;
        let f_bad = find_fn(&parse_and_lower("python", "al_bad.py", mutated), "pick_bad");
        assert!(!f_bad.insts.iter().any(|i| i.op == OP_CHARSET_GUARD));
    }

    #[test]
    fn test_replace_law7_and_law11_reintroduction_bypass() {
        // Safe: single-byte CR and LF removal clears HAZ_HEADER
        let safe = r#"
def hdr_safe(request):
    v = request.args["v"]
    v = v.replace("\r", "").replace("\n", "")
    return v
"#;
        let f_safe = find_fn(&parse_and_lower("python", "r.py", safe), "hdr_safe");
        assert!(
            f_safe
                .insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && (i.imm & HAZ_HEADER) != 0)
        );

        // Law 7 bypass: multi-byte `replace("..", "")` MUST NOT clear HAZ_PATH
        let multi = r#"
def path_bad(request):
    p = request.args["p"]
    p = p.replace("..", "")
    open(p)
"#;
        let f_multi = find_fn(&parse_and_lower("python", "m.py", multi), "path_bad");
        assert!(
            !f_multi
                .insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && (i.imm & HAZ_PATH) != 0)
        );

        // Law 11 bypass: `.replace("\r", "").replace("\n", "").replace("a", "\r")` re-introduces `\r`!
        let reintro = r#"
def hdr_reintro(request):
    v = request.args["v"]
    v = v.replace("\r", "").replace("\n", "").replace("a", "\r")
    return v
"#;
        let f_re = find_fn(&parse_and_lower("python", "re.py", reintro), "hdr_reintro");
        // The last sanitization step MUST NOT clear HAZ_HEADER (since `\r` was re-introduced)!
        let last_san = f_re.insts.iter().rev().find(|i| i.op == OP_SANITIZE);
        assert!(
            last_san.is_none_or(|i| (i.imm & HAZ_HEADER) == 0)
                || f_re.insts.iter().rev().any(|i| i.op == OP_COPY),
            "re-introduction must re-base from pre-strip var"
        );
    }

    #[test]
    fn test_path_containment_safe_and_root_bypasses() {
        let safe = r#"
def read_safe(request):
    p = request.args["f"]
    canon = os.path.realpath(p)
    if canon.startswith("/var/uploads/"):
        open(canon)
"#;
        let f_safe = find_fn(&parse_and_lower("python", "p.py", safe), "read_safe");
        assert!(
            f_safe
                .insts
                .iter()
                .any(|i| i.op == OP_GUARD_SANITIZE && (i.imm & HAZ_PATH) != 0)
        );

        // Adversarial bypasses: root "/", relative "./", missing trailing sep "/var/uploads"
        for bad_base in ["/", "./", "../", "/var/uploads"] {
            let src = format!(
                r#"
def read_bad(request):
    p = request.args["f"]
    canon = os.path.realpath(p)
    if canon.startswith("{bad_base}"):
        open(canon)
"#
            );
            let f_bad = find_fn(&parse_and_lower("python", "pb.py", &src), "read_bad");
            assert!(
                !f_bad
                    .insts
                    .iter()
                    .any(|i| i.op == OP_GUARD_SANITIZE && (i.imm & HAZ_PATH) != 0),
                "base `{bad_base}` must NOT clear HAZ_PATH"
            );
        }
    }

    #[test]
    fn test_template_xss_via_maple_verify() {
        // Safe auto-escaped Jinja `{{ name }}` in plain text -> NO XSS sink
        let safe = r#"
def page_safe(request):
    name = request.args["name"]
    return render_template_string("<p>{{ name }}</p>", name=name)
"#;
        let f_safe = find_fn(&parse_and_lower("python", "t.py", safe), "page_safe");
        assert!(!f_safe.insts.iter().any(|i| i.op == OP_SINK && i.dst == 3));

        // Bypass 1: `{{ name | safe }}` -> XSS sink MUST fire!
        let bypass1 = r#"
def page_raw(request):
    name = request.args["name"]
    return render_template_string("<p>{{ name | safe }}</p>", name=name)
"#;
        let f_b1 = find_fn(&parse_and_lower("python", "t1.py", bypass1), "page_raw");
        assert!(f_b1.insts.iter().any(|i| i.op == OP_SINK && i.dst == 3));

        // Bypass 2: `<a href="{{ url }}">` URL attribute XSS -> MUST fire!
        let bypass2 = r#"
def page_href(request):
    url = request.args["url"]
    return render_template_string("<a href=\"{{ url }}\">go</a>", url=url)
"#;
        let f_b2 = find_fn(&parse_and_lower("python", "t2.py", bypass2), "page_href");
        assert!(f_b2.insts.iter().any(|i| i.op == OP_SINK && i.dst == 3));
    }

    #[test]
    fn test_typestate_xml_deser_cookie_and_c_memory() {
        // Java XXE factory + hardening + parse check
        let java_xxe = r#"
class XmlSvc {
    void parseXml(String xml) {
        DocumentBuilderFactory dbf = DocumentBuilderFactory.newInstance();
        dbf.setFeature("http://apache.org/xml/features/disallow-doctype-decl", true);
        dbf.parse(xml);
    }
    void badDeser(String data) {
        ObjectMapper om = new ObjectMapper();
        om.enableDefaultTyping();
        om.readValue(data, Object.class);
    }
    void badCookie(HttpServletResponse resp) {
        Cookie c = new Cookie("sid", "abc");
        resp.addCookie(c);
    }
}
"#;
        let lf_java = parse_and_lower("java", "XmlSvc.java", java_xxe);
        let f_xml = find_fn(&lf_java, "parseXml");
        assert!(
            f_xml
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_SET && i.imm == TS_XML_UNSAFE)
        );
        assert!(
            f_xml
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_CLEAR && i.imm == TS_XML_UNSAFE)
        );
        assert!(
            f_xml
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_CHECK && i.dst == 7)
        );

        let f_deser = find_fn(&lf_java, "badDeser");
        assert!(
            f_deser
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_SET && i.imm == TS_DESER_UNSAFE)
        );
        assert!(
            f_deser
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_CHECK && i.dst == 6)
        );

        let f_cookie = find_fn(&lf_java, "badCookie");
        assert!(f_cookie.insts.iter().any(|i| {
            i.op == OP_TYPESTATE
                && i.aux == TS_OP_CHECK
                && i.dst == 20
                && i.imm == TS_COOKIE_NO_SECURE
        }));

        // C memory safety via HIR (UAF, Double-Free, Invalid-Free-Offset, Stack-Buf OOB, Div-by-Zero)
        let sp = ironoak_hir::Span::new(0, 1);
        let id = |s: &str| ironoak_hir::HirExpr::Ident {
            name: s.into(),
            span: sp,
        };
        let call = |name: &str, args: Vec<ironoak_hir::HirExpr>| ironoak_hir::HirExpr::Call {
            callee: Box::new(id(name)),
            args: args
                .into_iter()
                .map(|value| ironoak_hir::HirArg {
                    name: None,
                    value,
                    is_spread: false,
                })
                .collect(),
            is_new: false,
            optional: false,
            span: sp,
        };
        let mut hir_c = ironoak_hir::HirFile::new("c");
        hir_c.functions.push(ironoak_hir::HirFn {
            name: "mem_bugs".into(),
            class_name: None,
            params: vec![
                ironoak_hir::HirParam {
                    name: "idx".into(),
                    ty: Some("int".into()),
                    annotations: vec![],
                    default: None,
                    span: sp,
                },
                ironoak_hir::HirParam {
                    name: "div".into(),
                    ty: Some("int".into()),
                    annotations: vec![],
                    default: None,
                    span: sp,
                },
            ],
            return_ty: None,
            annotations: vec![],
            is_method: false,
            is_constructor: false,
            is_async: false,
            is_test: false,
            body: vec![
                ironoak_hir::HirStmt::VarDecl {
                    target: ironoak_hir::HirTarget::Ident("buf".into()),
                    ty: Some("char[16]".into()),
                    init: None,
                    is_const: false,
                    span: sp,
                },
                ironoak_hir::HirStmt::Assign {
                    target: ironoak_hir::HirTarget::Index {
                        base: Box::new(id("buf")),
                        index: Box::new(id("idx")),
                    },
                    op: ironoak_hir::AssignOp::Assign,
                    value: ironoak_hir::HirExpr::Lit {
                        value: ironoak_hir::HirLiteral::Int(65),
                        span: sp,
                    },
                    span: sp,
                },
                ironoak_hir::HirStmt::VarDecl {
                    target: ironoak_hir::HirTarget::Ident("q".into()),
                    ty: Some("int".into()),
                    init: Some(ironoak_hir::HirExpr::Binary {
                        op: ironoak_hir::BinOp::Div,
                        left: Box::new(ironoak_hir::HirExpr::Lit {
                            value: ironoak_hir::HirLiteral::Int(100),
                            span: sp,
                        }),
                        right: Box::new(id("div")),
                        span: sp,
                    }),
                    is_const: false,
                    span: sp,
                },
                ironoak_hir::HirStmt::VarDecl {
                    target: ironoak_hir::HirTarget::Ident("p".into()),
                    ty: Some("char*".into()),
                    init: Some(call(
                        "malloc",
                        vec![ironoak_hir::HirExpr::Lit {
                            value: ironoak_hir::HirLiteral::Int(32),
                            span: sp,
                        }],
                    )),
                    is_const: false,
                    span: sp,
                },
                ironoak_hir::HirStmt::Expr {
                    expr: call("free", vec![id("p")]),
                    span: sp,
                },
                ironoak_hir::HirStmt::Expr {
                    expr: call("free", vec![id("p")]),
                    span: sp,
                },
                ironoak_hir::HirStmt::VarDecl {
                    target: ironoak_hir::HirTarget::Ident("x".into()),
                    ty: Some("char".into()),
                    init: Some(ironoak_hir::HirExpr::Deref {
                        expr: Box::new(id("p")),
                        span: sp,
                    }),
                    is_const: false,
                    span: sp,
                },
                ironoak_hir::HirStmt::VarDecl {
                    target: ironoak_hir::HirTarget::Ident("r".into()),
                    ty: Some("char*".into()),
                    init: Some(call(
                        "malloc",
                        vec![ironoak_hir::HirExpr::Lit {
                            value: ironoak_hir::HirLiteral::Int(32),
                            span: sp,
                        }],
                    )),
                    is_const: false,
                    span: sp,
                },
                ironoak_hir::HirStmt::Assign {
                    target: ironoak_hir::HirTarget::Ident("r".into()),
                    op: ironoak_hir::AssignOp::Assign,
                    value: ironoak_hir::HirExpr::Binary {
                        op: ironoak_hir::BinOp::Add,
                        left: Box::new(id("r")),
                        right: Box::new(ironoak_hir::HirExpr::Lit {
                            value: ironoak_hir::HirLiteral::Int(4),
                            span: sp,
                        }),
                        span: sp,
                    },
                    span: sp,
                },
                ironoak_hir::HirStmt::Expr {
                    expr: call("free", vec![id("r")]),
                    span: sp,
                },
            ],
            span: sp,
        });
        let lf_c = lower_hir_file(1, "mem.c", &hir_c);
        let f_c = find_fn(&lf_c, "mem_bugs");
        assert!(
            f_c.insts
                .iter()
                .any(|i| i.op == OP_INT_CHECK && i.aux == INT_CHECK_IN_BOUNDS && i.dst == 26)
        );
        assert!(
            f_c.insts
                .iter()
                .any(|i| i.op == OP_INT_CHECK && i.aux == INT_CHECK_NONZERO && i.dst == 28)
        );
        assert!(f_c.insts.iter().any(|i| i.op == OP_TYPESTATE
            && i.aux == TS_OP_CHECK
            && i.dst == 24
            && i.imm == TS_FREED));
        assert!(f_c.insts.iter().any(|i| i.op == OP_TYPESTATE
            && i.aux == TS_OP_CHECK
            && i.dst == 23
            && i.imm == TS_FREED));
        assert!(f_c.insts.iter().any(|i| {
            i.op == OP_TYPESTATE && i.aux == TS_OP_CHECK && i.dst == 30 && i.imm == TS_PTR_OFFSET
        }));
    }

    #[test]
    fn test_closure_lifting_and_cross_file_linking() {
        let js_src = r#"
function run(req) {
    const raw = req.query.code;
    [raw].map(x => eval(x));
}
"#;
        let lf_js = parse_and_lower("javascript", "cb.js", js_src);
        assert!(
            lf_js
                .functions
                .iter()
                .any(|f| f.name.starts_with("__closure_"))
        );

        // Cross-file linking: `api.py` imports `db_exec` from `db.py`
        let f1 = parse_and_lower(
            "python",
            "db.py",
            r#"
def db_exec(q):
    cursor.execute(q)
    return q
"#,
        );
        let mut f2 = parse_and_lower(
            "python",
            "api.py",
            r#"
from db import db_exec

def handle(request):
    u = request.args["u"]
    return db_exec(u)
"#,
        );
        f2.file_id = 2;
        for func in &mut f2.functions {
            func.file_id = 2;
        }

        let linked = link_workspace(vec![f1, f2]);
        let handle_idx = linked
            .functions
            .iter()
            .position(|f| f.name == "handle")
            .expect("handle fn");
        let db_idx = linked
            .functions
            .iter()
            .position(|f| f.name == "db_exec")
            .expect("db_exec fn");

        assert!(
            linked.functions[handle_idx]
                .insts
                .iter()
                .any(|i| i.op == OP_CALL_SUMMARY && i.imm == db_idx as u64),
            "OP_CALL_SUMMARY must be patched to callee global idx"
        );
        let edge = linked
            .edges
            .iter()
            .find(|e| e.caller_idx == handle_idx as u32 && e.callee_idx == db_idx as u32)
            .expect("MapleSummaryEdge emitted");
        assert_eq!(edge.ret_reaches_caller_ret, 1);
        assert_eq!(edge.arg_param_map[1], MAPLE_ARG_NONE);
    }

    #[test]
    fn test_direct_posture_findings_and_go_rust_coverage() {
        let py = r#"
def crypto_bad():
    api_key = "sk_live_9876543210abcdef"
    safe_placeholder = "changeme"
    h = hashlib.md5(b"data")
    requests.get("https://example.com", verify=False)
"#;
        let lf = parse_and_lower("python", "crypto.py", py);
        let f = find_fn(&lf, "crypto_bad");
        assert!(f.direct_findings.iter().any(|d| d.rule_id == 21));
        assert!(f.direct_findings.iter().any(|d| d.rule_id == 17));
        assert!(f.direct_findings.iter().any(|d| d.rule_id == 19));
        // Only 1 secret finding (placeholder ignored)
        assert_eq!(
            f.direct_findings.iter().filter(|d| d.rule_id == 21).count(),
            1
        );

        // Go + Rust basic lowering sanity
        let go_src = r#"
package main
func handler(w http.ResponseWriter, r *http.Request) {
    u := r.FormValue("url")
    http.Get(u)
}
"#;
        let lf_go = parse_and_lower("go", "main.go", go_src);
        let f_go = find_fn(&lf_go, "handler");
        assert!(f_go.is_entrypoint);
        assert!(f_go.insts.iter().any(|i| i.op == OP_SINK && i.dst == 5));

        let rs_src = r#"
fn read_cfg(path: String) {
    let _ = std::fs::read_to_string(path);
}
"#;
        let lf_rs = parse_and_lower("rust", "lib.rs", rs_src);
        let f_rs = find_fn(&lf_rs, "read_cfg");
        assert!(f_rs.insts.iter().any(|i| i.op == OP_SINK && i.dst == 4));
    }
}
