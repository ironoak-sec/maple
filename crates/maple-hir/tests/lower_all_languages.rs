//! End-to-end CST -> HIR tests across all 14 supported languages (15 modes)
//! plus language-exact string/regex unescaping tests.

use maple_hir::unescape::{is_valid_string_literal, parse_regex_literal, unescape_string};
use maple_hir::{
    BinOp, HirExpr, HirFile, HirLiteral, HirStmt, HirTarget, HirTemplatePart, lower_to_hir,
};

fn parse_and_lower(lang: &'static str, source: &str) -> HirFile {
    let language = ironoak::Language::by_name(lang).expect("known ironoak language");
    let mut parser = ironoak::Parser::new(language);
    let tree = parser.parse(source).expect("parse succeeds");
    lower_to_hir(lang, &tree, source)
}

fn has_stmt(stmts: &[HirStmt], pred: &impl Fn(&HirStmt) -> bool) -> bool {
    for s in stmts {
        if pred(s) {
            return true;
        }
        match s {
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if has_stmt(then_body, pred) || has_stmt(else_body, pred) {
                    return true;
                }
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                if has_stmt(body, pred) {
                    return true;
                }
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                if has_stmt(body, pred)
                    || catches.iter().any(|c| has_stmt(&c.body, pred))
                    || has_stmt(finally, pred)
                {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. } => {
                if arms.iter().any(|a| has_stmt(&a.body, pred)) || has_stmt(default, pred) {
                    return true;
                }
            }
            HirStmt::LocalFn(f) if has_stmt(&f.body, pred) => return true,
            _ => {}
        }
    }
    false
}

fn has_expr_in_expr(expr: &HirExpr, pred: &impl Fn(&HirExpr) -> bool) -> bool {
    if pred(expr) {
        return true;
    }
    match expr {
        HirExpr::Field { base, .. }
        | HirExpr::Unary { operand: base, .. }
        | HirExpr::Cast { expr: base, .. }
        | HirExpr::AddressOf { expr: base, .. }
        | HirExpr::Deref { expr: base, .. } => has_expr_in_expr(base, pred),
        HirExpr::Index { base, index, .. } => {
            has_expr_in_expr(base, pred) || has_expr_in_expr(index, pred)
        }
        HirExpr::Binary { left, right, .. } => {
            has_expr_in_expr(left, pred) || has_expr_in_expr(right, pred)
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            has_expr_in_expr(cond, pred)
                || has_expr_in_expr(then_expr, pred)
                || has_expr_in_expr(else_expr, pred)
        }
        HirExpr::Call { callee, args, .. } => {
            has_expr_in_expr(callee, pred) || args.iter().any(|a| has_expr_in_expr(&a.value, pred))
        }
        HirExpr::Template { parts, .. } => parts.iter().any(|p| match p {
            HirTemplatePart::Expr(e) => has_expr_in_expr(e, pred),
            HirTemplatePart::Literal(_) => false,
        }),
        HirExpr::List { elements, .. } => elements.iter().any(|e| has_expr_in_expr(e, pred)),
        HirExpr::Map { entries, .. } => entries.iter().any(|(k, v)| {
            k.as_ref().is_some_and(|ke| has_expr_in_expr(ke, pred)) || has_expr_in_expr(v, pred)
        }),
        HirExpr::Closure { body, .. } => has_expr(body, pred),
        HirExpr::AssignExpr { value, .. } => has_expr_in_expr(value, pred),
        HirExpr::Lit { .. } | HirExpr::Ident { .. } | HirExpr::Raw { .. } => false,
    }
}

fn has_expr(stmts: &[HirStmt], pred: &impl Fn(&HirExpr) -> bool) -> bool {
    for s in stmts {
        match s {
            HirStmt::VarDecl { init: Some(e), .. }
            | HirStmt::Assign { value: e, .. }
            | HirStmt::Expr { expr: e, .. }
            | HirStmt::Return { value: Some(e), .. }
            | HirStmt::Throw { value: Some(e), .. } => {
                if has_expr_in_expr(e, pred) {
                    return true;
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if has_expr_in_expr(cond, pred)
                    || has_expr(then_body, pred)
                    || has_expr(else_body, pred)
                {
                    return true;
                }
            }
            HirStmt::Loop {
                cond,
                iter_expr,
                body,
                ..
            } => {
                if cond.as_ref().is_some_and(|c| has_expr_in_expr(c, pred))
                    || iter_expr
                        .as_ref()
                        .is_some_and(|i| has_expr_in_expr(i, pred))
                    || has_expr(body, pred)
                {
                    return true;
                }
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                if has_expr(body, pred)
                    || catches.iter().any(|c| has_expr(&c.body, pred))
                    || has_expr(finally, pred)
                {
                    return true;
                }
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                if has_expr_in_expr(scrutinee, pred)
                    || arms.iter().any(|a| has_expr(&a.body, pred))
                    || has_expr(default, pred)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts, .. } => {
                if has_expr(stmts, pred) {
                    return true;
                }
            }
            HirStmt::LocalFn(f) if has_expr(&f.body, pred) => return true,
            _ => {}
        }
    }
    false
}

#[test]
fn unescape_all_languages_and_adversarial_concat() {
    // Adversarial concatenation MUST NOT be accepted as a single string literal!
    assert!(!is_valid_string_literal("javascript", r#""/a" + u + "/""#));
    assert!(!is_valid_string_literal("python", r#"'a' + x + 'b'"#));
    assert!(!is_valid_string_literal("go", r#"`a` + x + `b`"#));
    assert!(!is_valid_string_literal("rust", r##"r#"a"# + x + r#"b"#"##));
    assert!(!is_valid_string_literal("csharp", r#"@"a" + x + @"b""#));

    // Language-exact raw and escaped strings
    assert_eq!(
        unescape_string("python", r#"r"\n\t""#),
        Some(r"\n\t".to_string())
    );
    assert_eq!(
        unescape_string("python", r#""a\nb\x41\u0042""#),
        Some("a\nbAB".to_string())
    );
    assert_eq!(
        unescape_string("python", r#""""hello café 🚀""""#),
        Some("hello café 🚀".to_string())
    );
    assert_eq!(
        unescape_string("rust", r##"r#"hello "world"\n"#"##),
        Some(r#"hello "world"\n"#.to_string())
    );
    assert_eq!(
        unescape_string("rust", r#""\u{1F680}\n""#),
        Some("🚀\n".to_string())
    );
    assert_eq!(
        unescape_string("go", "`raw\\nline`"),
        Some("raw\\nline".to_string())
    );
    assert_eq!(
        unescape_string("csharp", r#"@"a""b\n""#),
        Some(r#"a"b\n"#.to_string())
    );
    assert_eq!(
        unescape_string("csharp", r#""""raw "text" """"#),
        Some(r#"raw "text" "#.to_string())
    );
    assert_eq!(
        unescape_string("kotlin", r#""""line\n""""#),
        Some(r"line\n".to_string())
    );
    assert_eq!(
        unescape_string("swift", r##"#"quote " and \n"#"##),
        Some(r#"quote " and \n"#.to_string())
    );
    assert_eq!(
        unescape_string("php", r"'\n\'\\'"),
        Some(r"\n'\".to_string())
    );
    assert_eq!(
        unescape_string("php", r#""\n\t\"\$""#),
        Some("\n\t\"$".to_string())
    );
    assert_eq!(
        unescape_string("c", r#""\101\x42\0""#),
        Some("AB\0".to_string())
    );

    // Regex literals
    assert_eq!(
        parse_regex_literal("javascript", r"/^[a-z\/]+[/]$/gi"),
        Some((r"^[a-z\/]+[/]$".to_string(), "gi".to_string()))
    );
    assert_eq!(parse_regex_literal("javascript", "/a/ + x + /b/"), None);
    assert_eq!(
        parse_regex_literal("php", "#^foo\\#bar$#imu"),
        Some((r"^foo\#bar$".to_string(), "imu".to_string()))
    );
    assert_eq!(
        parse_regex_literal("php", "~abc~i"),
        Some(("abc".to_string(), "i".to_string()))
    );
}

#[test]
fn lower_python_comprehensive() {
    let src = r#"
import os as operating_system
from pathlib import Path

MAX_RETRIES = 3

class Worker(Base):
    def __init__(self, name: str = "anon"):
        self.name = name

@custom_dec
async def process(items: list, limit: int = 10) -> str:
    msg = f"count={len(items)}"
    joined = "hello " "world"
    fn_double = lambda x: x * 2
    if (n := len(items)) > limit:
        raise ValueError("too many")
    elif n == 0:
        return ""
    else:
        for item in items:
            pass
    try:
        with open("f") as fh:
            data = {"k": fh, "arr": [1, 2]}
    except ValueError as err:
        return str(err)
    finally:
        assert limit > 0
    match limit:
        case 1:
            return "one"
        case _:
            return msg

@pytest.mark.unit
def test_process():
    assert True

def test_connection():
    return True
"#;
    let hir = parse_and_lower("python", src);
    assert_eq!(hir.language, "python");
    assert_eq!(hir.imports.len(), 2);
    assert!(
        hir.consts
            .iter()
            .any(|(k, v)| k == "MAX_RETRIES" && *v == HirLiteral::Int(3))
    );
    assert_eq!(hir.classes.len(), 1);
    assert_eq!(hir.classes[0].name, "Worker");
    assert_eq!(hir.classes[0].bases, vec!["Base"]);
    assert!(hir.classes[0].methods[0].is_constructor);
    let proc_fn = hir
        .functions
        .iter()
        .find(|f| f.name == "process")
        .expect("process fn");
    assert!(proc_fn.is_async);
    assert_eq!(proc_fn.return_ty.as_deref(), Some("str"));
    assert_eq!(proc_fn.params.len(), 2);
    assert!(
        proc_fn
            .annotations
            .iter()
            .any(|a| a.contains("@custom_dec"))
    );
    assert!(has_expr(&proc_fn.body, &|e| matches!(
        e,
        HirExpr::Template { .. }
    )));
    assert!(has_expr(
        &proc_fn.body,
        &|e| matches!(e, HirExpr::Lit { value: HirLiteral::Str(s), .. } if s == "hello world")
    ));
    assert!(has_expr(&proc_fn.body, &|e| matches!(
        e,
        HirExpr::Closure { .. }
    )));
    assert!(has_expr(&proc_fn.body, &|e| matches!(
        e,
        HirExpr::AssignExpr { .. }
    )));
    assert!(has_stmt(
        &proc_fn.body,
        &|s| matches!(s, HirStmt::Try { catches, finally, .. } if !catches.is_empty() && !finally.is_empty())
    ));
    assert!(has_stmt(&proc_fn.body, &|s| matches!(
        s,
        HirStmt::Switch { .. }
    )));
    assert!(
        hir.functions
            .iter()
            .any(|f| f.name == "test_process" && f.is_test)
    );
    assert!(
        hir.functions
            .iter()
            .any(|f| f.name == "test_connection" && !f.is_test),
        "unannotated test_* function must not be marked is_test"
    );
    assert!(
        collect_raw_leaks_in_file(&hir).is_empty(),
        "python comprehensive leaked Raw: {:?}",
        collect_raw_leaks_in_file(&hir)
    );
}

#[test]
fn lower_js_and_ts_comprehensive() {
    let src = r#"
import { readFile as rf } from "fs";

export const VERSION = "1.0";

export class Service extends BaseService {
    constructor(cfg: Config) {
        this.cfg = cfg;
    }
    async fetch(id: string): Promise<string> {
        const { host, port } = this.cfg;
        const url = `https://${host}:${port}/${id}`;
        const re = /^[a-z0-9]+$/i;
        const val = this.cfg?.extra?.[0] as string;
        const list = [1, 2, 3];
        const obj = { url, ...this.cfg };
        const cb = (x: number) => x + 1;
        const inst = new Helper(val, ...list);
        if (re.test(id)) {
            return inst.run(cb(1));
        }
        switch (id) {
            case "a":
                break;
            default:
                return "";
        }
        for (const item of list) {
            console.log(item);
        }
        try {
            return await rf(url);
        } catch (err) {
            throw err;
        }
    }
}
"#;
    for lang in ["typescript", "javascript"] {
        let code = if lang == "javascript" {
            src.replace(": Config", "")
                .replace(": string", "")
                .replace(": Promise<string>", "")
                .replace(" as string", "")
                .replace(": number", "")
        } else {
            src.to_string()
        };
        let hir = parse_and_lower(lang, &code);
        assert_eq!(hir.language, lang);
        assert_eq!(hir.imports.len(), 1);
        assert_eq!(hir.imports[0].module, "fs");
        assert!(
            hir.consts
                .iter()
                .any(|(k, v)| k == "VERSION" && *v == HirLiteral::Str("1.0".into()))
        );
        assert_eq!(hir.classes.len(), 1);
        assert_eq!(hir.classes[0].name, "Service");
        assert!(hir.classes[0].methods.iter().any(|m| m.is_constructor));
        let fetch = hir.classes[0]
            .methods
            .iter()
            .find(|m| m.name == "fetch")
            .expect("fetch method");
        assert!(fetch.is_async);
        assert!(has_expr(&fetch.body, &|e| matches!(
            e,
            HirExpr::Template { .. }
        )));
        assert!(has_expr(&fetch.body, &|e| matches!(
            e,
            HirExpr::Lit {
                value: HirLiteral::Regex { .. },
                ..
            }
        )));
        assert!(has_expr(&fetch.body, &|e| matches!(
            e,
            HirExpr::Closure { .. }
        )));
        assert!(has_expr(&fetch.body, &|e| matches!(
            e,
            HirExpr::Call { is_new: true, .. }
        )));
        assert!(has_expr(&fetch.body, &|e| matches!(
            e,
            HirExpr::Field { optional: true, .. }
        )));
        assert!(has_stmt(&fetch.body, &|s| matches!(
            s,
            HirStmt::VarDecl {
                target: HirTarget::Destructure(_),
                ..
            }
        )));
        assert!(has_stmt(&fetch.body, &|s| matches!(
            s,
            HirStmt::Switch { .. }
        )));
        assert!(has_stmt(&fetch.body, &|s| matches!(s, HirStmt::Try { .. })));
        if lang == "typescript" {
            assert!(has_expr(&fetch.body, &|e| matches!(
                e,
                HirExpr::Cast { .. }
            )));
        }
        assert!(
            collect_raw_leaks_in_file(&hir).is_empty(),
            "{lang} comprehensive leaked Raw: {:?}",
            collect_raw_leaks_in_file(&hir)
        );
    }
}

#[test]
fn lower_java_and_csharp_comprehensive() {
    let java_src = r#"
import java.util.List;

public class Greeter extends Base {
    private final String prefix = "hi";

    public Greeter(String p) {
        this.prefix = p;
    }

    @Test
    public String greet(String name) {
        String out = (String) name;
        StringBuilder sb = new StringBuilder(out);
        if (name != null) {
            return sb.toString();
        }
        try {
            for (String item : items) {
                sb.append(item);
            }
        } catch (Exception e) {
            throw new RuntimeException(e);
        } finally {
            sb.setLength(0);
        }
        return "";
    }
}
"#;
    let jhir = parse_and_lower("java", java_src);
    assert_eq!(jhir.imports.len(), 1);
    assert_eq!(jhir.classes.len(), 1);
    assert_eq!(jhir.classes[0].name, "Greeter");
    assert!(jhir.classes[0].bases.iter().any(|b| b == "Base"));
    let greet = jhir.classes[0]
        .methods
        .iter()
        .find(|m| m.name == "greet")
        .expect("greet");
    assert!(greet.is_test);
    assert!(has_expr(&greet.body, &|e| matches!(
        e,
        HirExpr::Call { is_new: true, .. }
    )));
    assert!(has_stmt(
        &greet.body,
        &|s| matches!(s, HirStmt::Try { catches, finally, .. } if !catches.is_empty() && !finally.is_empty())
    ));

    let cs_src = r#"
using System;

namespace Demo {
    public class Handler {
        [Fact]
        public async Task<string> Handle(string user) {
            var msg = $"Hello {user}";
            var fn = (x) => x + 1;
            if (user != null) {
                return msg;
            }
            return "";
        }
    }
}
"#;
    let chir = parse_and_lower("csharp", cs_src);
    assert_eq!(chir.imports.len(), 1);
    assert_eq!(chir.classes.len(), 1);
    let handle = chir.classes[0]
        .methods
        .iter()
        .find(|m| m.name == "Handle")
        .expect("Handle");
    assert!(handle.is_test);
    assert!(handle.is_async);
    assert!(has_expr(&handle.body, &|e| matches!(
        e,
        HirExpr::Template { .. }
    )));
    assert!(has_expr(&handle.body, &|e| matches!(
        e,
        HirExpr::Closure { .. }
    )));
    assert!(
        collect_raw_leaks_in_file(&jhir).is_empty(),
        "java comprehensive leaked Raw: {:?}",
        collect_raw_leaks_in_file(&jhir)
    );
    assert!(
        collect_raw_leaks_in_file(&chir).is_empty(),
        "csharp comprehensive leaked Raw: {:?}",
        collect_raw_leaks_in_file(&chir)
    );
}

#[test]
fn lower_php_comprehensive() {
    let src = r#"<?php
use App\Models\User as U;

class Controller {
    public function __construct($db) {
        $this->db = $db;
    }

    public function handle($id) {
        $raw = $_GET['q'];
        $msg = "Hello $raw";
        $cb = fn($x) => $x . "!";
        $obj = new Helper($id);
        $val = $obj?->fetch($raw);
        list($a, $b) = $val;
        foreach ($items as $item) {
            echo $cb($item);
        }
        try {
            return $msg;
        } catch (Exception $e) {
            throw $e;
        }
    }
}
"#;
    let hir = parse_and_lower("php", src);
    assert_eq!(hir.imports.len(), 1);
    assert_eq!(hir.classes.len(), 1);
    let handle = hir.classes[0]
        .methods
        .iter()
        .find(|m| m.name == "handle")
        .expect("handle");
    assert_eq!(handle.params[0].name, "id");
    // Superglobal $_GET MUST preserve leading `$`, normal vars strip `$`!
    assert!(has_expr(
        &handle.body,
        &|e| matches!(e, HirExpr::Ident { name, .. } if name == "$_GET")
    ));
    assert!(has_expr(&handle.body, &|e| matches!(
        e,
        HirExpr::Template { .. }
    )));
    assert!(has_expr(&handle.body, &|e| matches!(
        e,
        HirExpr::Closure { .. }
    )));
    assert!(has_expr(&handle.body, &|e| matches!(
        e,
        HirExpr::Call { is_new: true, .. }
    )));
    assert!(has_expr(&handle.body, &|e| matches!(
        e,
        HirExpr::Field { optional: true, .. }
    )));
    assert!(has_stmt(&handle.body, &|s| matches!(
        s,
        HirStmt::Assign {
            target: HirTarget::Destructure(_),
            ..
        }
    )));

    let only = parse_and_lower("php_only", src.trim_start_matches("<?php"));
    assert_eq!(only.classes.len(), 1);
    assert!(
        collect_raw_leaks_in_file(&hir).is_empty(),
        "php comprehensive leaked Raw: {:?}",
        collect_raw_leaks_in_file(&hir)
    );
    assert!(
        collect_raw_leaks_in_file(&only).is_empty(),
        "php_only comprehensive leaked Raw: {:?}",
        collect_raw_leaks_in_file(&only)
    );
}

#[test]
fn lower_go_comprehensive() {
    let src = r#"
package main

import (
    "fmt"
    f "os"
)

const MaxSize = 128

type Server struct {
    Host string
}

func (s *Server) Run(addr string) error {
    val, err := fetch(addr)
    raw := `hello\nworld`
    ptr := &val
    deref := *ptr
    cb := func(x int) int { return x + 1 }
    defer fmt.Println(raw, deref, cb(1))
    go worker(addr)
    if err != nil {
        return err
    }
    switch addr {
    case "a":
        return nil
    default:
        return err
    }
}

func TestRun(t *testing.T) {}
func TestHelper() {}
"#;
    let hir = parse_and_lower("go", src);
    assert_eq!(hir.imports.len(), 2);
    assert!(
        hir.consts
            .iter()
            .any(|(k, v)| k == "MaxSize" && *v == HirLiteral::Int(128))
    );
    assert_eq!(hir.classes.len(), 1);
    assert_eq!(hir.classes[0].name, "Server");
    let run = hir.functions.iter().find(|f| f.name == "Run").expect("Run");
    assert!(run.is_method);
    assert_eq!(run.class_name.as_deref(), Some("Server"));
    assert!(has_stmt(&run.body, &|s| matches!(
        s,
        HirStmt::VarDecl {
            target: HirTarget::Destructure(_),
            ..
        }
    )));
    assert!(has_expr(&run.body, &|e| matches!(
        e,
        HirExpr::AddressOf { .. }
    )));
    assert!(has_expr(&run.body, &|e| matches!(e, HirExpr::Deref { .. })));
    assert!(has_expr(&run.body, &|e| matches!(
        e,
        HirExpr::Closure { .. }
    )));
    assert!(has_expr(
        &run.body,
        &|e| matches!(e, HirExpr::Lit { value: HirLiteral::Str(s), .. } if s == r"hello\nworld")
    ));
    assert!(has_stmt(&run.body, &|s| matches!(
        s,
        HirStmt::Switch { .. }
    )));
    assert!(
        hir.functions
            .iter()
            .any(|f| f.name == "TestRun" && f.is_test)
    );
    assert!(
        hir.functions
            .iter()
            .any(|f| f.name == "TestHelper" && !f.is_test),
        "Go function without *testing.T must not be marked is_test"
    );
    assert!(
        collect_raw_leaks_in_file(&hir).is_empty(),
        "go comprehensive leaked Raw: {:?}",
        collect_raw_leaks_in_file(&hir)
    );
}

#[test]
fn lower_rust_comprehensive() {
    let src = r##"
use std::collections::HashMap;

const LIMIT: i64 = 42;

struct Engine {
    port: u16,
}

impl Engine {
    pub fn new(port: u16) -> Self {
        Self { port }
    }

    pub async fn run(&self, input: &str) -> String {
        let raw = r#"hello "world""#;
        let msg = format!("{}: {}", raw, input);
        let parsed = parse::<u32>(input);
        let r = &parsed;
        let d = *r;
        let f = |x| x + 1;
        if d > 0 {
            return msg;
        }
        match d {
            0 => msg,
            _ => String::new(),
        }
    }
}

#[test]
fn check_engine() {}
"##;
    let hir = parse_and_lower("rust", src);
    assert_eq!(hir.imports.len(), 1);
    assert!(
        hir.consts
            .iter()
            .any(|(k, v)| k == "LIMIT" && *v == HirLiteral::Int(42))
    );
    assert_eq!(hir.classes.len(), 1);
    assert_eq!(hir.classes[0].name, "Engine");
    let run = hir.functions.iter().find(|f| f.name == "run").expect("run");
    assert!(run.is_method);
    assert!(run.is_async);
    assert_eq!(run.class_name.as_deref(), Some("Engine"));
    assert!(has_expr(
        &run.body,
        &|e| matches!(e, HirExpr::Call { callee, .. } if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if name == "format!"))
    ));
    assert!(has_expr(
        &run.body,
        &|e| matches!(e, HirExpr::Lit { value: HirLiteral::Str(s), .. } if s == r#"hello "world""#)
    ));
    assert!(has_expr(&run.body, &|e| matches!(
        e,
        HirExpr::AddressOf { .. }
    )));
    assert!(has_expr(&run.body, &|e| matches!(e, HirExpr::Deref { .. })));
    assert!(has_expr(&run.body, &|e| matches!(
        e,
        HirExpr::Closure { .. }
    )));
    assert!(has_stmt(&run.body, &|s| matches!(
        s,
        HirStmt::Switch { .. }
    )));
    assert!(
        hir.functions
            .iter()
            .any(|f| f.name == "check_engine" && f.is_test)
    );
    assert!(
        collect_raw_leaks_in_file(&hir).is_empty(),
        "rust comprehensive leaked Raw: {:?}",
        collect_raw_leaks_in_file(&hir)
    );
}

#[test]
fn lower_c_and_cpp_comprehensive() {
    let c_src = r#"
#include <stdio.h>
#define BUF_LEN 64

struct Node {
    int val;
};

int copy_data(struct Node *p, const char *src) {
    char buf[64];
    int x = p->val;
    int *ptr = &x;
    int y = *ptr;
    int sz = (int) sizeof(buf);
    if (y > 0) {
        return sz;
    }
    for (int i = 0; i < sz; i++) {
        buf[i] = src[i];
    }
    return 0;
}
"#;
    let chir = parse_and_lower("c", c_src);
    assert_eq!(chir.imports.len(), 1);
    assert_eq!(chir.imports[0].module, "stdio.h");
    assert!(
        chir.consts
            .iter()
            .any(|(k, v)| k == "BUF_LEN" && *v == HirLiteral::Int(64))
    );
    assert_eq!(chir.classes.len(), 1);
    let copy_fn = chir
        .functions
        .iter()
        .find(|f| f.name == "copy_data")
        .expect("copy_data");
    assert!(has_stmt(
        &copy_fn.body,
        &|s| matches!(s, HirStmt::VarDecl { target: HirTarget::Ident(n), ty: Some(t), .. } if n == "buf" && t == "char[64]")
    ));
    assert!(has_expr(
        &copy_fn.body,
        &|e| matches!(e, HirExpr::Field { field, .. } if field == "val")
    ));
    assert!(has_expr(&copy_fn.body, &|e| matches!(
        e,
        HirExpr::AddressOf { .. }
    )));
    assert!(has_expr(&copy_fn.body, &|e| matches!(
        e,
        HirExpr::Deref { .. }
    )));
    assert!(has_expr(
        &copy_fn.body,
        &|e| matches!(e, HirExpr::Call { callee, .. } if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if name == "sizeof"))
    ));

    let cpp_src = r#"
#include <vector>

class Box {
public:
    Box(int v) { value = v; }
    int compute(int x) {
        auto f = [&](int a) { return a + x; };
        int *p = new int(x);
        try {
            delete p;
        } catch (...) {
            return -1;
        }
        return f(value);
    }
};
"#;
    let cpphir = parse_and_lower("cpp", cpp_src);
    assert_eq!(cpphir.imports.len(), 1);
    assert_eq!(cpphir.classes.len(), 1);
    let comp = cpphir.classes[0]
        .methods
        .iter()
        .find(|m| m.name == "compute")
        .expect("compute");
    assert!(has_expr(&comp.body, &|e| matches!(
        e,
        HirExpr::Closure { .. }
    )));
    assert!(has_expr(&comp.body, &|e| matches!(
        e,
        HirExpr::Call { is_new: true, .. }
    )));
    assert!(has_stmt(&comp.body, &|s| matches!(s, HirStmt::Try { .. })));
    assert!(
        collect_raw_leaks_in_file(&chir).is_empty(),
        "c comprehensive leaked Raw: {:?}",
        collect_raw_leaks_in_file(&chir)
    );
    assert!(
        collect_raw_leaks_in_file(&cpphir).is_empty(),
        "cpp comprehensive leaked Raw: {:?}",
        collect_raw_leaks_in_file(&cpphir)
    );
}

#[test]
fn lower_bash_comprehensive() {
    let src = r#"
source ./helpers.sh

run_job() {
    local input="$1"
    msg="hello $input"
    if [[ "$input" =~ ^[a-z]+$ ]]; then
        cat "$input" | grep foo
    else
        echo "$msg"
    fi
    case "$input" in
        start)
            echo ok
            ;;
        *)
            echo other
            ;;
    esac
}
"#;
    let hir = parse_and_lower("bash", src);
    assert_eq!(hir.imports.len(), 1);
    assert_eq!(hir.functions.len(), 1);
    let f = &hir.functions[0];
    assert_eq!(f.name, "run_job");
    assert!(has_expr(&f.body, &|e| matches!(
        e,
        HirExpr::Template { .. }
    )));
    assert!(has_expr(&f.body, &|e| matches!(
        e,
        HirExpr::Binary {
            op: BinOp::Pipeline,
            ..
        }
    )));
    assert!(has_expr(&f.body, &|e| matches!(
        e,
        HirExpr::Binary {
            op: BinOp::RegexMatch,
            ..
        }
    )));
    assert!(has_stmt(&f.body, &|s| matches!(s, HirStmt::Switch { .. })));
    assert!(
        collect_raw_leaks_in_file(&hir).is_empty(),
        "bash comprehensive leaked Raw: {:?}",
        collect_raw_leaks_in_file(&hir)
    );
}

#[test]
fn lower_kotlin_swift_ruby_flat_frontends() {
    let kt_src = r#"
import kotlin.io.println

class Greeter : Base {
    val prefix = "hi"
    @Test
    fun greet(name: String): String {
        val msg = "Hello ${name}"
        val items = list.map { x -> x + 1 }
        if (name != "") {
            return msg
        }
        return ""
    }
}
"#;
    let kt = parse_and_lower("kotlin", kt_src);
    assert_eq!(kt.imports.len(), 1);
    assert_eq!(kt.classes.len(), 1);
    let kgreet = kt.classes[0]
        .methods
        .iter()
        .find(|m| m.name == "greet")
        .expect("kt greet");
    assert!(kgreet.is_test);
    assert!(has_expr(&kgreet.body, &|e| matches!(
        e,
        HirExpr::Template { .. }
    )));
    assert!(has_expr(&kgreet.body, &|e| matches!(
        e,
        HirExpr::Closure { .. }
    )));

    let sw_src = r#"
import Foundation

struct User {
    let id: Int
    func describe(tag: String) -> String {
        let label = "user-\(tag)"
        let mapped = items.map { x in x + 1 }
        if tag != "" {
            return label
        }
        return ""
    }
}
"#;
    let sw = parse_and_lower("swift", sw_src);
    assert_eq!(sw.imports.len(), 1);
    assert_eq!(sw.classes.len(), 1);
    let desc = sw.classes[0]
        .methods
        .iter()
        .find(|m| m.name == "describe")
        .expect("swift describe");
    assert!(has_expr(&desc.body, &|e| matches!(
        e,
        HirExpr::Template { .. }
    )));
    assert!(has_expr(&desc.body, &|e| matches!(
        e,
        HirExpr::Closure { .. }
    )));

    let rb_src = r#"
require "json"

class Account < Entity
    def initialize(name)
        @name = name
    end

    def format(input)
        re = /^[a-z]+$/i
        msg = "hi #{input}"
        items.each do |x|
            puts x
        end
        unless input == ""
            return msg
        end
    end
end
"#;
    let rb = parse_and_lower("ruby", rb_src);
    assert_eq!(rb.imports.len(), 1);
    assert_eq!(rb.classes.len(), 1);
    assert_eq!(rb.classes[0].bases, vec!["Entity"]);
    assert!(rb.classes[0].methods.iter().any(|m| m.is_constructor));
    let fmt_m = rb.classes[0]
        .methods
        .iter()
        .find(|m| m.name == "format")
        .expect("ruby format");
    assert!(has_expr(&fmt_m.body, &|e| matches!(
        e,
        HirExpr::Lit {
            value: HirLiteral::Regex { .. },
            ..
        }
    )));
    assert!(has_expr(&fmt_m.body, &|e| matches!(
        e,
        HirExpr::Template { .. }
    )));
    assert!(has_expr(&fmt_m.body, &|e| matches!(
        e,
        HirExpr::Closure { .. }
    )));
    assert!(has_stmt(&fmt_m.body, &|s| matches!(s, HirStmt::If { .. })));
}

#[test]
fn edge_cases_utf8_empty_errors_and_php_superglobals() {
    // Empty files across all 14+1 languages never panic.
    for lang in [
        "python",
        "javascript",
        "typescript",
        "java",
        "csharp",
        "php",
        "php_only",
        "go",
        "rust",
        "c",
        "cpp",
        "bash",
        "ruby",
        "kotlin",
        "swift",
    ] {
        let hir = parse_and_lower(lang, "");
        assert_eq!(hir.language, lang);
    }

    // Multi-byte UTF-8 identifiers and strings never panic on char boundaries.
    let py_utf8 = "def saluer(nom):\n    return f\"Bonjour café 🚀 {nom}\"\n";
    let hir = parse_and_lower("python", py_utf8);
    assert_eq!(hir.functions.len(), 1);
    assert!(has_expr(&hir.functions[0].body, &|e| matches!(
        e,
        HirExpr::Template { .. }
    )));

    // Syntax errors recover gracefully without panicking.
    let broken = "function oops( { let x = ; return 1 + ; }";
    let _ = parse_and_lower("javascript", broken);

    // PHP preserves all standard language superglobals while stripping `$` from locals.
    let php_sg = "<?php\nfunction f() {\n  $a = $_POST['x'];\n  $b = $_REQUEST['y'];\n  $c = $_COOKIE['z'];\n  $d = $_SERVER['u'];\n  $e = $_FILES['f'];\n  $g = $_ENV['k'];\n  return $a;\n}\n";
    let phir = parse_and_lower("php", php_sg);
    let body = &phir.functions[0].body;
    for sg in [
        "$_POST",
        "$_REQUEST",
        "$_COOKIE",
        "$_SERVER",
        "$_FILES",
        "$_ENV",
    ] {
        assert!(
            has_expr(
                body,
                &|e| matches!(e, HirExpr::Ident { name, .. } if name == sg)
            ),
            "missing PHP superglobal {sg}"
        );
    }
    assert!(has_expr(
        body,
        &|e| matches!(e, HirExpr::Ident { name, .. } if name == "a")
    ));
    assert!(!has_expr(
        body,
        &|e| matches!(e, HirExpr::Ident { name, .. } if name == "$a")
    ));

    // Unknown language falls back cleanly via fallback_lower.
    let lang = ironoak::Language::by_name("json").expect("json");
    let mut parser = ironoak::Parser::new(lang);
    let tree = parser.parse(r#"{"k": 1}"#).expect("parse json");
    let fallback = lower_to_hir("json", &tree, r#"{"k": 1}"#);
    assert_eq!(fallback.language, "json");
    assert_eq!(fallback.top_stmts.len(), 1);
}

#[test]
fn c_expression_statements_and_php_free_calls_lower_cleanly() {
    let c_src = r#"
void work(char *p, char *r, const char *user, int idx) {
    char buf[16];
    free(p);
    buf[idx] = 'a';
    r = r + 4;
    printf(user);
}
"#;
    let chir = parse_and_lower("c", c_src);
    let work = chir
        .functions
        .iter()
        .find(|f| f.name == "work")
        .expect("work fn");
    assert!(
        has_stmt(&work.body, &|s| matches!(
            s,
            HirStmt::Expr {
                expr: HirExpr::Call { callee, args, .. },
                ..
            } if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if name == "free")
                && args.len() == 1
        )),
        "free(p); must lower to HirStmt::Expr(HirExpr::Call(Ident(free)))"
    );
    assert!(
        has_stmt(&work.body, &|s| matches!(
            s,
            HirStmt::Expr {
                expr: HirExpr::Call { callee, args, .. },
                ..
            } if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if name == "printf")
                && args.len() == 1
        )),
        "printf(user); must lower to HirStmt::Expr(HirExpr::Call(Ident(printf)))"
    );
    assert!(
        has_stmt(&work.body, &|s| matches!(
            s,
            HirStmt::Assign {
                target: HirTarget::Index { base, index },
                ..
            } if matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == "buf")
                && matches!(index.as_ref(), HirExpr::Ident { name, .. } if name == "idx")
        )),
        "buf[idx] = 'a'; must lower to HirStmt::Assign with HirTarget::Index"
    );
    assert!(
        has_stmt(&work.body, &|s| matches!(
            s,
            HirStmt::Assign {
                target: HirTarget::Ident(t),
                value: HirExpr::Binary { op: BinOp::Add, .. },
                ..
            } if t == "r"
        )),
        "r = r + 4; must lower to HirStmt::Assign with Binary Add"
    );

    let php_src = r#"<?php
function run($conn) {
    $x = $_GET['q'];
    $esc = mysqli_real_escape_string($conn, $x);
    $safe = htmlspecialchars($x);
    system($x);
    \system($esc);
    return $safe;
}
"#;
    let phir = parse_and_lower("php", php_src);
    let run = phir
        .functions
        .iter()
        .find(|f| f.name == "run")
        .expect("run fn");
    for expected in ["mysqli_real_escape_string", "htmlspecialchars", "system"] {
        assert!(
            has_expr(&run.body, &|e| matches!(
                e,
                HirExpr::Call { callee, .. }
                    if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if name == expected)
            )),
            "PHP free call `{expected}` must populate HirExpr::Call.callee as Ident (not Raw)"
        );
    }
}

fn collect_raw_leaks_in_file(hir: &HirFile) -> Vec<String> {
    let mut leaks = Vec::new();
    fn walk_expr(e: &HirExpr, out: &mut Vec<String>) {
        match e {
            HirExpr::Raw { text, .. } => out.push(text.clone()),
            HirExpr::Field { base, .. }
            | HirExpr::Unary { operand: base, .. }
            | HirExpr::Cast { expr: base, .. }
            | HirExpr::AddressOf { expr: base, .. }
            | HirExpr::Deref { expr: base, .. } => walk_expr(base, out),
            HirExpr::Index { base, index, .. } => {
                walk_expr(base, out);
                walk_expr(index, out);
            }
            HirExpr::Binary { left, right, .. } => {
                walk_expr(left, out);
                walk_expr(right, out);
            }
            HirExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                walk_expr(cond, out);
                walk_expr(then_expr, out);
                walk_expr(else_expr, out);
            }
            HirExpr::Call { callee, args, .. } => {
                walk_expr(callee, out);
                for a in args {
                    walk_expr(&a.value, out);
                }
            }
            HirExpr::Template { parts, .. } => {
                for p in parts {
                    if let HirTemplatePart::Expr(ex) = p {
                        walk_expr(ex, out);
                    }
                }
            }
            HirExpr::List { elements, .. } => {
                for el in elements {
                    walk_expr(el, out);
                }
            }
            HirExpr::Map { entries, .. } => {
                for (k, v) in entries {
                    if let Some(ke) = k {
                        walk_expr(ke, out);
                    }
                    walk_expr(v, out);
                }
            }
            HirExpr::Closure { body, .. } => walk_stmts(body, out),
            HirExpr::AssignExpr { value, .. } => walk_expr(value, out),
            HirExpr::Lit { .. } | HirExpr::Ident { .. } => {}
        }
    }
    fn walk_stmts(stmts: &[HirStmt], out: &mut Vec<String>) {
        for s in stmts {
            match s {
                HirStmt::VarDecl { init: Some(e), .. }
                | HirStmt::Assign { value: e, .. }
                | HirStmt::Expr { expr: e, .. }
                | HirStmt::Return { value: Some(e), .. }
                | HirStmt::Throw { value: Some(e), .. } => walk_expr(e, out),
                HirStmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    walk_expr(cond, out);
                    walk_stmts(then_body, out);
                    walk_stmts(else_body, out);
                }
                HirStmt::Switch {
                    scrutinee,
                    arms,
                    default,
                    ..
                } => {
                    walk_expr(scrutinee, out);
                    for a in arms {
                        for p in &a.patterns {
                            walk_expr(p, out);
                        }
                        walk_stmts(&a.body, out);
                    }
                    walk_stmts(default, out);
                }
                HirStmt::Loop {
                    init,
                    cond,
                    update,
                    iter_expr,
                    body,
                    ..
                } => {
                    if let Some(i) = init {
                        walk_stmts(std::slice::from_ref(i.as_ref()), out);
                    }
                    if let Some(c) = cond {
                        walk_expr(c, out);
                    }
                    if let Some(u) = update {
                        walk_stmts(std::slice::from_ref(u.as_ref()), out);
                    }
                    if let Some(it) = iter_expr {
                        walk_expr(it, out);
                    }
                    walk_stmts(body, out);
                }
                HirStmt::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    walk_stmts(body, out);
                    for c in catches {
                        walk_stmts(&c.body, out);
                    }
                    walk_stmts(finally, out);
                }
                HirStmt::Block { stmts, .. } => walk_stmts(stmts, out),
                HirStmt::LocalFn(f) => walk_stmts(&f.body, out),
                _ => {}
            }
        }
    }
    walk_stmts(&hir.top_stmts, &mut leaks);
    for f in &hir.functions {
        walk_stmts(&f.body, &mut leaks);
    }
    for c in &hir.classes {
        for fld in &c.fields {
            if let Some(init) = &fld.init {
                walk_expr(init, &mut leaks);
            }
        }
        for m in &c.methods {
            walk_stmts(&m.body, &mut leaks);
        }
    }
    leaks
}

#[test]
fn realistic_polyglot_zero_raw_leaks_all_15_modes() {
    let cases: &[(&'static str, &str)] = &[
        (
            "python",
            r#"
def init(app):
    @app.route("/run")
    def handler(req):
        q = req.args.get("q")
        msg = f"val={q}"
        if (n := len(msg)) > 0:
            return msg
        return ""
"#,
        ),
        (
            "go",
            r#"
package main
import "net/http"
func Serve(w http.ResponseWriter, r *http.Request) {
    v, err := r.URL.Query().Get("q"), error(nil)
    if err != nil {
        return
    }
    w.Write([]byte(v))
}
"#,
        ),
        (
            "java",
            r#"
public record Item(String key, int count) {}
public class Endpoint {
    public String handle(HttpServletRequest req) {
        String x = req.getParameter("q");
        StringBuilder sb = new StringBuilder(x);
        if (x != null) {
            return sb.toString();
        }
        return "";
    }
}
"#,
        ),
        (
            "csharp",
            r#"
namespace App {
    public class Controller(string root) {
        public string Handle(HttpRequest req) {
            var q = req.Query["q"];
            var msg = $"path={root}/{q}";
            var f = (x) => x + "!";
            return f(msg);
        }
    }
}
"#,
        ),
        (
            "rust",
            r#"
use std::process::Command;
pub fn exec_cmd(u: &str) -> String {
    let out = Command::new("sh").arg("-c").arg(u).output();
    let f = |x| x + 1;
    let _ = f(1);
    match out {
        Ok(v) => v,
        _ => String::new(),
    }
}
"#,
        ),
        (
            "php",
            r#"<?php
function run($conn) {
    $x = $_GET['q'];
    $msg = "hi $x";
    echo $msg;
    \system($x);
}
"#,
        ),
        (
            "php_only",
            r#"
function run($conn) {
    $x = $_GET['q'];
    echo $x;
}
"#,
        ),
        (
            "javascript",
            r#"
export function run(req) {
    const { q } = req.query;
    const url = `https://example.com/${q}`;
    const cb = x => x.trim();
    return cb(url);
}
"#,
        ),
        (
            "typescript",
            r#"
export function run(req: Request): string {
    const { q } = req.query;
    const url = `https://example.com/${q}`;
    const cb = (x: string) => x.trim();
    return cb(url as string);
}
"#,
        ),
        (
            "c",
            r#"
void work(char *p, const char *u, int idx) {
    char buf[16];
    free(p);
    buf[idx] = 'a';
    printf(u);
}
"#,
        ),
        (
            "cpp",
            r#"
class Worker {
public:
    int run(int x) {
        auto f = [&](int a) { return a + x; };
        int *p = new int(x);
        delete p;
        return f(1);
    }
};
"#,
        ),
        (
            "bash",
            r#"
run() {
    local x="$1"
    eval "$x"
}
"#,
        ),
        (
            "kotlin",
            r#"
class Svc {
    fun run(q: String): String {
        val msg = "hi ${q}"
        return msg
    }
}
"#,
        ),
        (
            "swift",
            r#"
struct Svc {
    func run(q: String) -> String {
        let msg = "hi \(q)"
        return msg
    }
}
"#,
        ),
        (
            "ruby",
            r#"
class Svc
    def run(q)
        msg = "hi #{q}"
        return msg
    end
end
"#,
        ),
    ];

    for &(lang, src) in cases {
        let hir = parse_and_lower(lang, src);
        let leaks = collect_raw_leaks_in_file(&hir);
        assert!(
            leaks.is_empty(),
            "language `{lang}` leaked HirExpr::Raw nodes: {leaks:?}"
        );
    }

    // Verify nested decorated Python handler is lowered as LocalFn with decorator + body.
    let py = parse_and_lower("python", cases[0].1);
    let init_fn = py
        .functions
        .iter()
        .find(|f| f.name == "init")
        .expect("init");
    assert!(
        has_stmt(&init_fn.body, &|s| matches!(
            s,
            HirStmt::LocalFn(f)
                if f.name == "handler"
                    && f.annotations.iter().any(|a| a.contains("@app.route"))
                    && has_expr(&f.body, &|e| matches!(e, HirExpr::Template { .. }))
        )),
        "nested decorated Python LocalFn must preserve decorator and body"
    );

    // Verify Java record fields and C# primary constructor fields are captured.
    let jhir = parse_and_lower("java", cases[2].1);
    let rec = jhir
        .classes
        .iter()
        .find(|c| c.name == "Item")
        .expect("Item record");
    assert_eq!(rec.fields.len(), 2);

    let chir = parse_and_lower("csharp", cases[3].1);
    let ctrl = chir
        .classes
        .iter()
        .find(|c| c.name == "Controller")
        .expect("Controller");
    assert_eq!(ctrl.fields.len(), 1);
    assert_eq!(ctrl.fields[0].name, "root");

    // Verify Go multi-LHS `v, err := r.URL.Query().Get("q"), ...` lowers cleanly with Call chain.
    let ghir = parse_and_lower("go", cases[1].1);
    let serve = ghir
        .functions
        .iter()
        .find(|f| f.name == "Serve")
        .expect("Serve");
    assert!(has_expr(&serve.body, &|e| matches!(
        e,
        HirExpr::Call { callee, .. }
            if matches!(callee.as_ref(), HirExpr::Field { field, .. } if field == "Get")
    )));

    // Verify Rust `Command::new("sh").arg("-c").arg(u).output()` chain lowers cleanly.
    let rhir = parse_and_lower("rust", cases[4].1);
    let exec_fn = rhir
        .functions
        .iter()
        .find(|f| f.name == "exec_cmd")
        .expect("exec_cmd");
    assert!(has_expr(&exec_fn.body, &|e| matches!(
        e,
        HirExpr::Call { callee, .. }
            if matches!(callee.as_ref(), HirExpr::Field { field, .. } if field == "new")
    )));
    assert!(has_expr(&exec_fn.body, &|e| matches!(
        e,
        HirExpr::Call { callee, .. }
            if matches!(callee.as_ref(), HirExpr::Field { field, .. } if field == "output")
    )));
}
