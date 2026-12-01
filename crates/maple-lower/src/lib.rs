//! Direct polyglot Ironoak CST -> Maple Micro-IR (`MapleBlock[]` + `MapleInst[]`) lowerer
//! and zero-build cross-file call-graph linker.

#![forbid(unsafe_code)]

pub mod catalog;
pub mod charset;
pub mod linker;
pub mod lower;
pub mod mnet;

pub use catalog::{RuleInfo, SinkSpec, all_sast_rules, rule_by_id};
pub use charset::{
    charset_for_builtin_sanitizer, charset_for_removed_substring, compile_regex_charset,
};
pub use linker::{LinkedWorkspace, link_workspace};
pub use lower::{
    DirectFinding, FieldFlow, FileImport, LoweredFile, LoweredFunction, PendingCallSite,
    SinkTemplate, TAINT_SENTINEL, TypeHierarchy, lower_file,
};
pub use mnet::{
    CallFeatureInput, InferredApiRole, LoadedMnet, extract_callsite_features, infer_unseen_api,
};

#[cfg(test)]
mod tests {
    use ironoak::{Language, Parser};
    use maple_abi::{
        ALL_INJECTION_HAZ, ALL_SOURCE_BITS, BIN_EQ, BIN_GT, BIN_MUL, BIN_SUB, BIT_HTTP_BODY,
        BIT_HTTP_PARAM, HAZ_CMDI, HAZ_DESER, HAZ_LDAPI, HAZ_PATH, HAZ_SQLI, HAZ_SSRF,
        HAZ_TRUSTBOUND, HAZ_XPATHI, HAZ_XSS, MAPLE_NO_BLOCK, MapleCharSet128, OP_BRANCH_CONST,
        OP_CALL_SUMMARY, OP_CHARSET_GUARD, OP_CHARSET_INTERSECT, OP_CONST_BINOP, OP_COPY,
        OP_GUARD_SANITIZE, OP_KILL, OP_LOAD_KEY, OP_MERGE, OP_RETURN, OP_SANITIZE, OP_SINK,
        OP_SOURCE, OP_STORE_FIELD_SUMMARY, OP_STORE_KEY, OP_TYPESTATE, TS_COOKIE_NO_SECURE,
        TS_DESER_SAFE, TS_MAYBE_NULL, TS_OP_CHECK, TS_OP_CLEAR, TS_OP_SET, TS_XML_UNSAFE, fnv1a_56,
        pack_const_int, pack_const_str, param_tag_bit,
    };

    use super::*;

    fn parse_and_lower(
        file_id: u32,
        path: &str,
        lang_name: &'static str,
        src: &str,
    ) -> LoweredFile {
        let lang = Language::by_name(lang_name).expect("valid ironoak language");
        let mut parser = Parser::new(lang);
        let tree = parser.parse(src).expect("ironoak parse succeeded");
        lower_file(file_id, path, lang_name, &tree)
    }

    #[test]
    fn python_constant_folding_branch_cfg() {
        let src = r#"
def check(x):
    if 7 * 42 - 86 > 200:
        return x
    else:
        return "safe"
"#;
        let lf = parse_and_lower(0, "branch.py", "python", src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "check")
            .expect("check function lowered");

        assert!(
            func.blocks.len() >= 4,
            "expected multi-block CFG (cond, then, else, merge), got {}",
            func.blocks.len()
        );
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_CONST_BINOP && i.aux == BIN_MUL),
            "expected BIN_MUL in {:?}",
            func.insts
        );
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_CONST_BINOP && i.aux == BIN_SUB),
            "expected BIN_SUB in {:?}",
            func.insts
        );
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_CONST_BINOP && i.aux == BIN_GT),
            "expected BIN_GT in {:?}",
            func.insts
        );
        assert!(
            func.insts.iter().any(|i| i.op == OP_BRANCH_CONST),
            "expected OP_BRANCH_CONST terminator"
        );
        // Entry block must fork to two distinct successor blocks
        let b0 = func.blocks[0];
        assert_ne!(b0.succ_true, MAPLE_NO_BLOCK);
        assert_ne!(b0.succ_false, MAPLE_NO_BLOCK);
        assert_ne!(b0.succ_true, b0.succ_false);
        // Must contain packed constants 7, 42, 86, 200
        for &c in &[7i64, 42, 86, 200] {
            assert!(
                func.insts.iter().any(|i| i.imm == pack_const_int(c) as u64),
                "missing packed constant {c}"
            );
        }
    }

    #[test]
    fn java_constant_folding_and_map_put_get() {
        let src = r#"
import java.util.HashMap;
public class Demo {
    public String run(String x) {
        HashMap<String, String> m = new HashMap<>();
        m.put("a", x);
        String y = m.get("b");
        if (7 * 42 - 86 > 200) {
            return y;
        }
        return "ok";
    }
}
"#;
        let lf = parse_and_lower(0, "Demo.java", "java", src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "run")
            .expect("run method lowered");

        let hash_a = fnv1a_56(b"a");
        let hash_b = fnv1a_56(b"b");
        assert_ne!(hash_a, hash_b);

        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_STORE_KEY && i.aux == 1 && i.src1 == 0 && i.imm == hash_a),
            "expected OP_STORE_KEY(aux=1, src1=0, imm=fnv1a_56(\"a\")) in {:?}",
            func.insts
        );
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_LOAD_KEY && i.aux == 1 && i.src2 == 0 && i.imm == hash_b),
            "expected OP_LOAD_KEY(aux=1, src2=0, imm=fnv1a_56(\"b\")) in {:?}",
            func.insts
        );
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_CONST_BINOP && i.aux == BIN_MUL)
        );
        assert!(func.insts.iter().any(|i| i.op == OP_BRANCH_CONST));
    }

    #[test]
    fn python_subscript_map_put_get_distinct_keys() {
        let src = r#"
def map_ops(x):
    d = {}
    d["a"] = x
    y = d["b"]
    return y
"#;
        let lf = parse_and_lower(0, "map_ops.py", "python", src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "map_ops")
            .expect("map_ops lowered");

        let hash_a = fnv1a_56(b"a");
        let hash_b = fnv1a_56(b"b");
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_STORE_KEY && i.aux == 1 && i.src1 == 0 && i.imm == hash_a),
            "expected OP_STORE_KEY(aux=1, src1=0, \"a\") in {:?}",
            func.insts
        );
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_LOAD_KEY && i.aux == 1 && i.src2 == 0 && i.imm == hash_b),
            "expected OP_LOAD_KEY(aux=1, src2=0, \"b\") in {:?}",
            func.insts
        );
    }

    #[test]
    fn sanitizer_bitmasks_are_hazard_specific() {
        let src = r#"
import html
import shlex

def clean_and_run(user_input):
    escaped_html = html.escape(user_input)
    escaped_sh = shlex.quote(user_input)
    num = int(user_input)
    return escaped_html
"#;
        let lf = parse_and_lower(0, "san.py", "python", src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "clean_and_run")
            .expect("clean_and_run lowered");

        let html_san = func
            .insts
            .iter()
            .find(|i| i.op == OP_SANITIZE && (i.imm & HAZ_XSS) != 0 && (i.imm & HAZ_SQLI) == 0);
        assert!(
            html_san.is_some(),
            "html.escape must clear HAZ_XSS without clearing HAZ_SQLI; insts = {:?}",
            func.insts
        );

        let sh_san = func
            .insts
            .iter()
            .find(|i| i.op == OP_SANITIZE && i.imm == HAZ_CMDI);
        assert!(sh_san.is_some(), "shlex.quote must clear HAZ_CMDI");

        let int_san = func
            .insts
            .iter()
            .find(|i| i.op == OP_SANITIZE && i.imm == ALL_INJECTION_HAZ);
        assert!(int_san.is_some(), "int() must clear ALL_INJECTION_HAZ");
    }

    #[test]
    fn guard_predicate_emits_op_guard_sanitize() {
        let src = r#"
def serve_file(path):
    if is_valid_path(path):
        return open(path)
    return None
"#;
        let lf = parse_and_lower(0, "guard.py", "python", src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "serve_file")
            .expect("serve_file lowered");

        assert!(
            func.insts.iter().any(|i| i.op == OP_GUARD_SANITIZE),
            "expected OP_GUARD_SANITIZE in guarded branch; insts = {:?}",
            func.insts
        );
    }

    #[test]
    fn sqli_parameterized_vs_concatenated_and_template() {
        let src = r#"
@app.get("/users")
def get_user(uid):
    cursor.execute("SELECT * FROM users WHERE id = ?", (uid,))
    q = "SELECT * FROM users WHERE id = '" + uid + "'"
    cursor.execute(q)
"#;
        let lf = parse_and_lower(0, "users.py", "python", src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "get_user")
            .expect("get_user lowered");

        assert!(func.is_entrypoint, "@app.get should infer entrypoint");
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_SOURCE && (i.imm & BIT_HTTP_PARAM) != 0),
            "entrypoint param must be seeded with BIT_HTTP_PARAM"
        );

        // Exactly ONE SQLi sink (the concatenated query, NOT the parameterized query!)
        let sqli_sinks: Vec<_> = func
            .insts
            .iter()
            .filter(|i| i.op == OP_SINK && i.dst == 1 && i.imm == HAZ_SQLI)
            .collect();
        assert_eq!(
            sqli_sinks.len(),
            1,
            "parameterized query must not emit SQLi sink; got {:?}",
            sqli_sinks
        );

        assert_eq!(func.sink_templates.len(), 1);
        let tpl = &func.sink_templates[0];
        assert_eq!(tpl.secondary_lang, "sql");
        assert!(
            tpl.template.contains("SELECT * FROM users WHERE id = '")
                && tpl.template.contains(TAINT_SENTINEL),
            "unexpected sink template: {}",
            tpl.template
        );
    }

    #[test]
    fn cross_file_python_linking_and_topo_order() {
        let handler_src = r#"
from service import fetch_profile

@app.get("/profile")
def handle_profile(user_id):
    return fetch_profile(user_id)
"#;
        let service_src = r#"
from db import query_user

def fetch_profile(uid):
    return query_user(uid)
"#;
        let db_src = r#"
def query_user(uid):
    sql = "SELECT * FROM accounts WHERE id = " + uid
    cursor.execute(sql)
    return uid
"#;
        let mut files = vec![
            parse_and_lower(0, "app/handler.py", "python", handler_src),
            parse_and_lower(1, "app/service.py", "python", service_src),
            parse_and_lower(2, "app/db.py", "python", db_src),
        ];

        let linked = link_workspace(&mut files);
        assert_eq!(linked.total_functions, 3);
        assert_eq!(linked.resolved_calls, 2);
        assert_eq!(linked.summary_edges.len(), 2);

        let handler_id = files[0].functions[0].func_id;
        let service_id = files[1].functions[0].func_id;
        let db_id = files[2].functions[0].func_id;

        // Verify OP_CALL_SUMMARY.imm was patched in handler -> service and service -> db
        let handler_call = files[0].functions[0]
            .insts
            .iter()
            .find(|i| i.op == OP_CALL_SUMMARY)
            .expect("handler OP_CALL_SUMMARY");
        assert_eq!(handler_call.imm, service_id as u64);

        let service_call = files[1].functions[0]
            .insts
            .iter()
            .find(|i| i.op == OP_CALL_SUMMARY)
            .expect("service OP_CALL_SUMMARY");
        assert_eq!(service_call.imm, db_id as u64);

        // Verify bottom-up topological order: db BEFORE service BEFORE handler
        let pos_db = linked
            .topo_order
            .iter()
            .position(|&x| x == db_id as usize)
            .unwrap();
        let pos_svc = linked
            .topo_order
            .iter()
            .position(|&x| x == service_id as usize)
            .unwrap();
        let pos_hdl = linked
            .topo_order
            .iter()
            .position(|&x| x == handler_id as usize)
            .unwrap();
        assert!(
            pos_db < pos_svc && pos_svc < pos_hdl,
            "expected db < service < handler in topo_order, got {:?}",
            linked.topo_order
        );
    }

    #[test]
    fn cross_file_typescript_linking_and_topo_order() {
        let handler_ts = r#"
import { loadAccount } from './service';

export function handleGet(req: any, res: any) {
    const id = req.query.id;
    return loadAccount(id);
}
"#;
        let service_ts = r#"
import { runLookup } from './db';

export function loadAccount(accountId: string) {
    return runLookup(accountId);
}
"#;
        let db_ts = r#"
export function runLookup(id: string) {
    const sql = `SELECT * FROM accounts WHERE id = ${id}`;
    return db.query(sql);
}
"#;
        let mut files = vec![
            parse_and_lower(0, "src/handler.ts", "typescript", handler_ts),
            parse_and_lower(1, "src/service.ts", "typescript", service_ts),
            parse_and_lower(2, "src/db.ts", "typescript", db_ts),
        ];

        let linked = link_workspace(&mut files);
        assert!(
            linked.resolved_calls >= 2,
            "expected >= 2 resolved TS cross-file calls, got {}",
            linked.resolved_calls
        );

        let handler_id = files[0]
            .functions
            .iter()
            .find(|f| f.name == "handleGet")
            .unwrap()
            .func_id;
        let service_id = files[1]
            .functions
            .iter()
            .find(|f| f.name == "loadAccount")
            .unwrap()
            .func_id;
        let db_id = files[2]
            .functions
            .iter()
            .find(|f| f.name == "runLookup")
            .unwrap()
            .func_id;

        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == handler_id && e.callee_idx == service_id),
            "missing handler -> service edge in {:?}",
            linked.summary_edges
        );
        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == service_id && e.callee_idx == db_id),
            "missing service -> db edge in {:?}",
            linked.summary_edges
        );

        let pos_db = linked
            .topo_order
            .iter()
            .position(|&x| x == db_id as usize)
            .unwrap();
        let pos_svc = linked
            .topo_order
            .iter()
            .position(|&x| x == service_id as usize)
            .unwrap();
        let pos_hdl = linked
            .topo_order
            .iter()
            .position(|&x| x == handler_id as usize)
            .unwrap();
        assert!(pos_db < pos_svc && pos_svc < pos_hdl);
    }

    #[test]
    fn polyglot_lowering_go_rust_kotlin_swift_ruby_php_c() {
        // Go: net/http + loop back-edge + SQLi
        let go_src = r#"
package main
import "net/http"
func handler(w http.ResponseWriter, r *http.Request) {
    id := r.FormValue("id")
    for i := 0; i < 3; i++ {
        db.Query("SELECT * FROM t WHERE id = " + id)
    }
}
"#;
        let go_lf = parse_and_lower(0, "main.go", "go", go_src);
        let go_fn = go_lf
            .functions
            .iter()
            .find(|f| f.name == "handler")
            .expect("Go handler");
        assert!(go_fn.insts.iter().any(|i| i.op == OP_SOURCE));
        assert!(go_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 1));
        // Cyclic loop back-edge: some block jumps backward to an earlier block index
        assert!(
            go_fn
                .blocks
                .iter()
                .enumerate()
                .any(|(idx, b)| b.succ_true != MAPLE_NO_BLOCK && (b.succ_true as usize) < idx),
            "expected cyclic CFG back-edge in Go loop"
        );

        // Rust: env::var -> Command::new
        let rs_src = r#"
fn run_tool() {
    let arg = std::env::var("TOOL_ARG");
    std::process::Command::new(arg);
}
"#;
        let rs_lf = parse_and_lower(1, "main.rs", "rust", rs_src);
        let rs_fn = rs_lf
            .functions
            .iter()
            .find(|f| f.name == "run_tool")
            .expect("Rust run_tool");
        assert!(rs_fn.insts.iter().any(|i| i.op == OP_SOURCE));
        assert!(rs_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 2));

        // Kotlin: branch + constant folding + map subscript
        let kt_src = r#"
fun process(x: String): String {
    d["a"] = x
    val y = d["b"]
    if (7 * 42 - 86 > 200) {
        return y
    }
    return "ok"
}
"#;
        let kt_lf = parse_and_lower(2, "App.kt", "kotlin", kt_src);
        let kt_fn = kt_lf
            .functions
            .iter()
            .find(|f| f.name == "process")
            .expect("Kotlin process");
        assert!(kt_fn.insts.iter().any(|i| i.op == OP_STORE_KEY));
        assert!(kt_fn.insts.iter().any(|i| i.op == OP_LOAD_KEY));
        assert!(kt_fn.insts.iter().any(|i| i.op == OP_BRANCH_CONST));
        assert!(kt_fn.insts.iter().any(|i| i.op == OP_RETURN));

        // Swift: function + branch + return
        let sw_src = r#"
func handle(input: String) -> String {
    if 7 * 42 - 86 > 200 {
        return input
    }
    return "default"
}
"#;
        let sw_lf = parse_and_lower(3, "App.swift", "swift", sw_src);
        let sw_fn = sw_lf
            .functions
            .iter()
            .find(|f| f.name == "handle")
            .expect("Swift handle");
        assert!(sw_fn.insts.iter().any(|i| i.op == OP_CONST_BINOP));
        assert!(sw_fn.insts.iter().any(|i| i.op == OP_BRANCH_CONST));

        // Ruby: params -> Kernel.system
        let rb_src = r#"
def run_cmd()
    v = params["cmd"]
    Kernel.system(v)
end
"#;
        let rb_lf = parse_and_lower(4, "app.rb", "ruby", rb_src);
        let rb_fn = rb_lf
            .functions
            .iter()
            .find(|f| f.name == "run_cmd")
            .expect("Ruby run_cmd");
        assert!(rb_fn.insts.iter().any(|i| i.op == OP_SOURCE));
        assert!(rb_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 2));

        // PHP: $_GET -> echo XSS & top-level script lowering
        let php_src = r#"<?php
$name = $_GET["name"];
echo $name;
?>"#;
        let php_lf = parse_and_lower(5, "index.php", "php", php_src);
        let php_top = php_lf
            .functions
            .iter()
            .find(|f| f.name == "<top_level>")
            .expect("PHP <top_level>");
        assert!(php_top.insts.iter().any(|i| i.op == OP_SOURCE));
        assert!(php_top.insts.iter().any(|i| i.op == OP_SINK && i.dst == 3));

        // C: getenv -> system
        let c_src = r#"
int main(int argc, char **argv) {
    char *cmd = getenv("USER_CMD");
    system(cmd);
    return 0;
}
"#;
        let c_lf = parse_and_lower(6, "main.c", "c", c_src);
        let c_fn = c_lf
            .functions
            .iter()
            .find(|f| f.name == "main")
            .expect("C main");
        assert!(c_fn.is_entrypoint);
        assert!(c_fn.insts.iter().any(|i| i.op == OP_SOURCE));
        assert!(c_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 2));
    }

    #[test]
    fn direct_semantic_checks_crypto_tls_cookie_secrets() {
        let java_src = r#"
public class SecurityAudit {
    public void weakConfig() throws Exception {
        Cipher c = Cipher.getInstance("DES/ECB/PKCS5Padding");
        MessageDigest md = MessageDigest.getInstance("MD5");
        cookie.setSecure(false);
        String api_key = "AKIA1234567890ABCDEF";
    }
}
"#;
        let lf = parse_and_lower(0, "SecurityAudit.java", "java", java_src);
        let rule_ids: Vec<u32> = lf.direct_findings.iter().map(|f| f.rule_id).collect();
        assert!(
            rule_ids.contains(&16),
            "expected Weak Cipher (16), got {rule_ids:?}"
        );
        assert!(
            rule_ids.contains(&17),
            "expected Weak Hash (17), got {rule_ids:?}"
        );
        assert!(
            rule_ids.contains(&20),
            "expected Insecure Cookie (20), got {rule_ids:?}"
        );
        assert!(
            rule_ids.contains(&21),
            "expected Hardcoded Secret (21), got {rule_ids:?}"
        );
    }

    #[test]
    fn linker_does_not_blindly_link_generic_method_names() {
        let a_src = r#"
def caller(x):
    return obj.toString(x)
"#;
        let b_src = r#"
class Other:
    def toString(self, v):
        return v
"#;
        let mut files = vec![
            parse_and_lower(0, "a.py", "python", a_src),
            parse_and_lower(1, "b.py", "python", b_src),
        ];
        let linked = link_workspace(&mut files);
        assert_eq!(
            linked.resolved_calls, 0,
            "generic `toString` across unrelated files must not be blindly linked"
        );
    }

    #[test]
    fn catalog_rules_complete_and_indexed() {
        let rules = all_sast_rules();
        assert_eq!(rules.len(), 22);
        for id in 1..=22 {
            let r = rule_by_id(id).expect("rule exists");
            assert_eq!(r.rule_id, id);
            assert!(!r.cwe.is_empty());
        }
    }

    #[test]
    fn switch_case_and_early_return_guard_and_cfg_invariants() {
        let ts_src = r#"
function dispatch(kind: string, input: string) {
    if (!isValidPath(input)) {
        return "";
    }
    switch (kind) {
        case "a":
            return input;
        case "b":
            return "fixed";
        default:
            return "none";
    }
}
"#;
        let lf = parse_and_lower(0, "dispatch.ts", "typescript", ts_src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "dispatch")
            .expect("dispatch lowered");

        // Early-return negated guard emits OP_GUARD_SANITIZE on the false (non-returning) branch
        assert!(
            func.insts.iter().any(|i| i.op == OP_GUARD_SANITIZE),
            "expected OP_GUARD_SANITIZE on early-return negated guard"
        );
        // Switch cases emit BIN_EQ comparisons + OP_BRANCH_CONST terminators
        assert!(
            func.insts
                .iter()
                .filter(|i| i.op == OP_BRANCH_CONST)
                .count()
                >= 2,
            "expected multiple OP_BRANCH_CONST for if + switch"
        );
        // Strict CFG layout invariants
        assert_eq!(func.inst_spans.len(), func.insts.len());
        for blk in &func.blocks {
            assert!(
                (blk.inst_start as usize) + (blk.inst_len as usize) <= func.insts.len(),
                "block slice out of bounds: {blk:?} vs len {}",
                func.insts.len()
            );
        }
    }

    #[test]
    fn same_class_self_linking_and_cyclic_scc_tarjan() {
        let py_src = r#"
class Worker:
    def entry(self, x):
        return self.ping(x)

    def ping(self, a):
        return self.pong(a)

    def pong(self, b):
        return self.ping(b)
"#;
        let mut files = vec![parse_and_lower(0, "worker.py", "python", py_src)];
        let linked = link_workspace(&mut files);
        assert_eq!(linked.total_functions, 3);
        assert_eq!(linked.resolved_calls, 3);
        assert_eq!(linked.topo_order.len(), 3);

        let entry_id = files[0]
            .functions
            .iter()
            .find(|f| f.name == "entry")
            .unwrap()
            .func_id as usize;
        let ping_id = files[0]
            .functions
            .iter()
            .find(|f| f.name == "ping")
            .unwrap()
            .func_id as usize;
        let pong_id = files[0]
            .functions
            .iter()
            .find(|f| f.name == "pong")
            .unwrap()
            .func_id as usize;

        // Cyclic SCC {ping, pong} must appear before caller `entry` in bottom-up topo order!
        let pos_entry = linked
            .topo_order
            .iter()
            .position(|&x| x == entry_id)
            .unwrap();
        let pos_ping = linked
            .topo_order
            .iter()
            .position(|&x| x == ping_id)
            .unwrap();
        let pos_pong = linked
            .topo_order
            .iter()
            .position(|&x| x == pong_id)
            .unwrap();
        assert!(
            pos_ping < pos_entry && pos_pong < pos_entry,
            "expected cyclic callees before caller: {:?}",
            linked.topo_order
        );
    }

    #[test]
    fn bash_top_level_and_csharp_lowering() {
        let sh_src = "eval $1\n";
        let sh_lf = parse_and_lower(0, "run.sh", "bash", sh_src);
        let sh_top = sh_lf
            .functions
            .iter()
            .find(|f| f.name == "<top_level>")
            .expect("Bash <top_level>");
        assert!(sh_top.insts.iter().any(|i| i.op == OP_SOURCE));
        assert!(sh_top.insts.iter().any(|i| i.op == OP_SINK && i.dst == 2));

        let cs_src = r#"
namespace Demo {
    public class UserController {
        public void GetUser() {
            var id = Request.Query["id"];
            db.ExecuteSqlRaw("SELECT * FROM users WHERE id = " + id);
        }
    }
}
"#;
        let cs_lf = parse_and_lower(1, "UserController.cs", "csharp", cs_src);
        assert_eq!(cs_lf.package_or_module.as_deref(), Some("Demo"));
        let cs_fn = cs_lf
            .functions
            .iter()
            .find(|f| f.name == "GetUser")
            .expect("C# GetUser");
        assert!(cs_fn.insts.iter().any(|i| i.op == OP_SOURCE));
        assert!(cs_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 1));
    }

    #[test]
    fn c1_c2_c3_key_field_abi_and_param_seeding() {
        let py_src = r#"
class Store:
    def save(self, x, k):
        self.val = x
        d = {}
        d[k] = x
        y = d[k]
        return y
"#;
        let lf = parse_and_lower(0, "store.py", "python", py_src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "save")
            .expect("save method lowered");

        // C3: `self` must NOT consume param_tag_bit(0); `x` is param 0, `k` is param 1
        assert_eq!(func.param_names, vec!["x".to_string(), "k".to_string()]);
        assert_eq!(func.num_params, 2);

        // C2: Non-entrypoint params get `ALL_INJECTION_HAZ | param_tag_bit(p)` with NO source bits
        let param_sources: Vec<_> = func.insts.iter().filter(|i| i.op == OP_SOURCE).collect();
        assert_eq!(param_sources.len(), 2);
        assert_eq!(param_sources[0].imm, ALL_INJECTION_HAZ | param_tag_bit(0));
        assert_eq!(param_sources[0].imm & ALL_SOURCE_BITS, 0);
        assert_eq!(param_sources[1].imm, ALL_INJECTION_HAZ | param_tag_bit(1));
        assert_eq!(param_sources[1].imm & ALL_SOURCE_BITS, 0);

        let x_var = param_sources[0].dst;
        let k_var = param_sources[1].dst;

        // C1: OP_STORE_FIELD_SUMMARY has dst=0, src1=receiver_var, src2=rhs_var, imm=0
        let field_sum = func
            .insts
            .iter()
            .find(|i| i.op == OP_STORE_FIELD_SUMMARY)
            .expect("OP_STORE_FIELD_SUMMARY emitted");
        assert_eq!(field_sum.dst, 0);
        assert_eq!(field_sum.src2, x_var);
        assert_eq!(field_sum.imm, 0);

        // C1: Dynamic OP_STORE_KEY has aux=0, src1=key_var, src2=val_var, imm=0
        assert!(
            func.insts.iter().any(|i| {
                i.op == OP_STORE_KEY
                    && i.aux == 0
                    && i.src1 == k_var
                    && i.src2 == x_var
                    && i.imm == 0
            }),
            "expected dynamic OP_STORE_KEY(aux=0, src1=k, src2=x, imm=0) in {:?}",
            func.insts
        );

        // C1: Dynamic OP_LOAD_KEY has aux=0, src2=key_var, imm=0
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_LOAD_KEY && i.aux == 0 && i.src2 == k_var && i.imm == 0),
            "expected dynamic OP_LOAD_KEY(aux=0, src2=k, imm=0) in {:?}",
            func.insts
        );
    }

    #[test]
    fn c4_ssrf_and_paths_get_emit_sinks_not_sources_or_containers() {
        let py_src = r#"
import requests
import httpx

@app.get("/proxy")
def proxy(url):
    requests.get(url)
    httpx.get(url)
"#;
        let py_lf = parse_and_lower(0, "proxy.py", "python", py_src);
        let py_fn = py_lf
            .functions
            .iter()
            .find(|f| f.name == "proxy")
            .expect("proxy lowered");
        let ssrf_sinks: Vec<_> = py_fn
            .insts
            .iter()
            .filter(|i| i.op == OP_SINK && i.dst == 5 && i.imm == HAZ_SSRF)
            .collect();
        assert_eq!(
            ssrf_sinks.len(),
            2,
            "requests.get and httpx.get must both emit SSRF OP_SINK; insts = {:?}",
            py_fn.insts
        );

        let ts_src = r#"
export function fetchRemote(req: any, res: any) {
    const u = req.query.url;
    axios.get(u);
    http.get(u);
}
"#;
        let ts_lf = parse_and_lower(1, "remote.ts", "typescript", ts_src);
        let ts_fn = ts_lf
            .functions
            .iter()
            .find(|f| f.name == "fetchRemote")
            .expect("fetchRemote lowered");
        let ts_ssrf: Vec<_> = ts_fn
            .insts
            .iter()
            .filter(|i| i.op == OP_SINK && i.dst == 5 && i.imm == HAZ_SSRF)
            .collect();
        assert_eq!(
            ts_ssrf.len(),
            2,
            "axios.get and http.get must both emit SSRF OP_SINK; insts = {:?}",
            ts_fn.insts
        );

        let java_src = r#"
import java.nio.file.Paths;
public class FilesSvc {
    public void load(String p) {
        Paths.get(p);
    }
}
"#;
        let java_lf = parse_and_lower(2, "FilesSvc.java", "java", java_src);
        let java_fn = java_lf
            .functions
            .iter()
            .find(|f| f.name == "load")
            .expect("load lowered");
        assert!(
            java_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 4 && i.imm == HAZ_PATH),
            "Paths.get(p) must emit Path Traversal OP_SINK; insts = {:?}",
            java_fn.insts
        );
    }

    #[test]
    fn m4_try_finally_after_return_elif_guard_and_foreach_taint() {
        // try returning early must still lower catch & finally sinks
        let py_try = r#"
def handle(x):
    try:
        return x
    except Exception:
        os.system(x)
    finally:
        open(x)
"#;
        let lf = parse_and_lower(0, "try_test.py", "python", py_try);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "handle")
            .expect("handle lowered");
        assert!(
            func.insts.iter().any(|i| i.op == OP_SINK && i.dst == 2),
            "except block after try-return must be lowered; insts = {:?}",
            func.insts
        );
        assert!(
            func.insts.iter().any(|i| i.op == OP_SINK && i.dst == 4),
            "finally block after try-return must be lowered; insts = {:?}",
            func.insts
        );

        // elif guard predicate must emit OP_GUARD_SANITIZE
        let py_elif = r#"
def check_elif(mode, p):
    if mode == 1:
        return "one"
    elif is_valid_path(p):
        return open(p)
    return None
"#;
        let lf2 = parse_and_lower(1, "elif_test.py", "python", py_elif);
        let fn2 = lf2
            .functions
            .iter()
            .find(|f| f.name == "check_elif")
            .expect("check_elif lowered");
        assert!(
            fn2.insts.iter().any(|i| i.op == OP_GUARD_SANITIZE),
            "elif guard must emit OP_GUARD_SANITIZE; insts = {:?}",
            fn2.insts
        );

        // for item in items must propagate iterable taint into item via OP_COPY
        let py_for = r#"
def run_all(cmds):
    for cmd in cmds:
        os.system(cmd)
"#;
        let lf3 = parse_and_lower(2, "for_test.py", "python", py_for);
        let fn3 = lf3
            .functions
            .iter()
            .find(|f| f.name == "run_all")
            .expect("run_all lowered");
        let cmds_var = fn3
            .insts
            .iter()
            .find(|i| i.op == OP_SOURCE)
            .expect("cmds param source")
            .dst;
        let cmd_sink_var = fn3
            .insts
            .iter()
            .find(|i| i.op == OP_SINK && i.dst == 2)
            .expect("cmd CMDi sink")
            .src1;
        assert!(
            fn3.insts
                .iter()
                .any(|i| i.op == OP_COPY && i.dst == cmd_sink_var && i.src1 == cmds_var),
            "for-each loop must copy iterable var {cmds_var} into target var {cmd_sink_var}; insts = {:?}",
            fn3.insts
        );
    }

    #[test]
    fn m6_linker_blocks_cross_language_and_receiver_mismatch() {
        let py_caller = r#"
def call_foreign(x):
    unique_polyglot_helper(x)
    other.unique_py_free_fn(x)
"#;
        let py_free = r#"
def unique_py_free_fn(a):
    return a
"#;
        let java_callee = r#"
public class Foreign {
    public static String unique_polyglot_helper(String s) {
        return s;
    }
}
"#;
        let mut files = vec![
            parse_and_lower(0, "a/caller.py", "python", py_caller),
            parse_and_lower(1, "b/free.py", "python", py_free),
            parse_and_lower(2, "c/Foreign.java", "java", java_callee),
        ];
        let linked = link_workspace(&mut files);
        assert_eq!(
            linked.resolved_calls, 0,
            "cross-language bare call and receiver-qualified call to bare function must NOT link"
        );
    }

    #[test]
    fn fix1_hardcoded_secret_zero_fp_on_non_literal_rhs() {
        // Non-literal `new` / call RHS assigned to `secret` or `api_key` must NEVER trigger rule 21
        let ts_src = r#"
export function provision(scope: any) {
    const secret = new secretsmanager.Secret(scope, "DbSecret");
    const api_key = vault.fetchSecret("prod");
    const tlsCfg = { rejectUnauthorized: false };
    return secret;
}
"#;
        let ts_lf = parse_and_lower(0, "stack.ts", "typescript", ts_src);
        assert!(
            !ts_lf.direct_findings.iter().any(|f| f.rule_id == 21),
            "non-literal RHS must not trigger hardcoded-secret (21); got {:?}",
            ts_lf.direct_findings
        );
        assert!(
            ts_lf.direct_findings.iter().any(|f| f.rule_id == 19),
            "boolean literal rejectUnauthorized: false must still trigger TLS bypass (19); got {:?}",
            ts_lf.direct_findings
        );

        // Boolean literal `verify = False` and real string literal secret still fire
        let py_src = r#"
def configure(session):
    session.verify = False
    password = get_env_password()
    db_password = "real_hardcoded_prod_pass"
"#;
        let py_lf = parse_and_lower(1, "cfg.py", "python", py_src);
        assert!(
            py_lf.direct_findings.iter().any(|f| f.rule_id == 19),
            "session.verify = False must trigger TLS bypass (19); got {:?}",
            py_lf.direct_findings
        );
        let secret_hits: Vec<_> = py_lf
            .direct_findings
            .iter()
            .filter(|f| f.rule_id == 21)
            .collect();
        assert_eq!(
            secret_hits.len(),
            1,
            "only the literal string db_password should trigger rule 21, not get_env_password(); got {secret_hits:?}"
        );
    }

    #[test]
    fn fix2_chained_call_receivers_polyglot() {
        // Python: cur.execute(sql).fetchall()
        let py_src = r#"
@app.get("/search")
def search(uid):
    sql = "SELECT * FROM users WHERE id = '" + uid + "'"
    return cur.execute(sql).fetchall()
"#;
        let py_lf = parse_and_lower(0, "search.py", "python", py_src);
        let py_fn = py_lf
            .functions
            .iter()
            .find(|f| f.name == "search")
            .expect("search");
        assert!(
            py_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 1),
            "cur.execute(sql).fetchall() must lower inner execute() SQLi sink; insts = {:?}",
            py_fn.insts
        );

        // Java: new Random().nextFloat() and new ProcessBuilder("sh", "-c", cmd).start()
        let java_src = r#"
import java.util.Random;
public class Chains {
    public void run(String cmd) throws Exception {
        float r = new Random().nextFloat();
        new ProcessBuilder("sh", "-c", cmd).start();
    }
}
"#;
        let java_lf = parse_and_lower(1, "Chains.java", "java", java_src);
        assert!(
            java_lf.direct_findings.iter().any(|f| f.rule_id == 18),
            "new Random().nextFloat() must trigger Weak PRNG (18); got {:?}",
            java_lf.direct_findings
        );
        let java_fn = java_lf
            .functions
            .iter()
            .find(|f| f.name == "run")
            .expect("run");
        assert!(
            java_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 2 && i.imm == HAZ_CMDI),
            "new ProcessBuilder(...).start() must emit CMDi sink; insts = {:?}",
            java_fn.insts
        );

        // TypeScript: execSync(cmd).toString()
        let ts_src = r#"
export function runCmd(req: any, res: any) {
    const cmd = req.query.cmd;
    return execSync(cmd).toString();
}
"#;
        let ts_lf = parse_and_lower(2, "cmd.ts", "typescript", ts_src);
        let ts_fn = ts_lf
            .functions
            .iter()
            .find(|f| f.name == "runCmd")
            .expect("runCmd");
        assert!(
            ts_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 2),
            "execSync(cmd).toString() must emit CMDi sink; insts = {:?}",
            ts_fn.insts
        );

        // Rust: Command::new("sh").arg("-c").arg(cmd).output() and load_report(&x).unwrap_or_default()
        let rs_src = r#"
fn exec_and_load(cmd: &str, id: &str) -> String {
    Command::new("sh").arg("-c").arg(cmd).output();
    load_report(&id).unwrap_or_default()
}
"#;
        let rs_lf = parse_and_lower(3, "exec.rs", "rust", rs_src);
        let rs_fn = rs_lf
            .functions
            .iter()
            .find(|f| f.name == "exec_and_load")
            .expect("exec_and_load");
        assert!(
            rs_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 2),
            "Command::new().arg().arg(cmd).output() must emit CMDi sink; insts = {:?}",
            rs_fn.insts
        );
        assert!(
            rs_fn
                .call_sites
                .iter()
                .any(|cs| cs.method_name == "load_report" && cs.ret_reaches_caller_ret),
            "load_report(&id).unwrap_or_default() must record inner call & propagate ret_reaches_caller_ret; cs = {:?}",
            rs_fn.call_sites
        );
    }

    #[test]
    fn fix3_taint_preserving_transformers_and_sink_ordering() {
        let java_src = r#"
import java.net.URLDecoder;
import java.io.File;
import java.io.FileInputStream;
import java.nio.file.Files;
import java.nio.file.Paths;
public class TransformDemo {
    public void handle(HttpServletRequest req, HttpServletResponse response) throws Exception {
        String raw = req.getParameter("q");
        String decoded = URLDecoder.decode(raw, "UTF-8");
        response.getWriter().format("Result: %s", decoded);
        new FileInputStream(new File(decoded));
        Files.delete(Paths.get(decoded));
        StringBuilder sb = new StringBuilder();
        sb.append("SELECT * FROM items WHERE name = '").append(decoded).append("'");
        stmt.executeQuery(sb.toString());
    }
}
"#;
        let lf = parse_and_lower(0, "TransformDemo.java", "java", java_src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "handle")
            .expect("handle");

        // URLDecoder.decode must be lowered as a taint-preserving transformer, NOT an unresolved call
        assert!(
            !func.call_sites.iter().any(|cs| cs.method_name == "decode"),
            "URLDecoder.decode should be handled as a taint-preserving transformer; cs = {:?}",
            func.call_sites
        );
        // response.getWriter().format(...) MUST hit XSS sink (classify_sink BEFORE .format transformer!)
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 3 && i.imm == HAZ_XSS),
            "response.getWriter().format(...) must emit XSS OP_SINK; insts = {:?}",
            func.insts
        );
        // new File(decoded) -> new FileInputStream(...) and Paths.get(decoded) -> Files.delete(...)
        let path_sinks: Vec<_> = func
            .insts
            .iter()
            .filter(|i| i.op == OP_SINK && i.dst == 4 && i.imm == HAZ_PATH)
            .collect();
        assert!(
            path_sinks.len() >= 4,
            "expected Path Traversal sinks on new File, FileInputStream, Paths.get, and Files.delete; got {path_sinks:?}"
        );
        // StringBuilder chained append + toString -> SQLi sink
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 1 && i.imm == HAZ_SQLI),
            "StringBuilder.append().toString() -> stmt.executeQuery must emit SQLi OP_SINK"
        );
    }

    #[test]
    fn fix4_nested_functions_closures_and_trailing_lambdas() {
        // Nested Python Flask routes inside factory function: first route's `return` must NOT
        // terminate `create_app` or swallow the second route!
        let py_src = r#"
def create_app():
    app = Flask(__name__)
    @app.route("/first")
    def first_route():
        q = request.args.get("q")
        cursor.execute(f"SELECT * FROM items WHERE a = '{q}'")
        return f"<div>{q}</div>"

    @app.route("/second")
    def second_route():
        c = request.args.get("c")
        os.system(c)
        return "ok"

    return app
"#;
        let py_lf = parse_and_lower(0, "factory.py", "python", py_src);
        let first = py_lf
            .functions
            .iter()
            .find(|f| f.name == "first_route")
            .expect("nested first_route lowered");
        let second = py_lf
            .functions
            .iter()
            .find(|f| f.name == "second_route")
            .expect("nested second_route lowered");
        assert!(first.is_entrypoint, "nested @app.route must be entrypoint");
        assert!(
            second.is_entrypoint,
            "second nested route must be entrypoint"
        );
        assert!(
            first.insts.iter().any(|i| i.op == OP_SINK && i.dst == 1),
            "first_route must emit SQLi sink"
        );
        assert!(
            first.insts.iter().any(|i| i.op == OP_SINK && i.dst == 3),
            "first_route returning HTML template must emit XSS sink"
        );
        assert!(
            second.insts.iter().any(|i| i.op == OP_SINK && i.dst == 2),
            "second_route must emit CMDi sink"
        );

        // JS/TS inline route arrow function
        let ts_src = r#"
app.get("/users", (req, res) => {
    const id = req.query.id;
    db.query("SELECT * FROM users WHERE id = " + id);
});
"#;
        let ts_lf = parse_and_lower(1, "routes.ts", "typescript", ts_src);
        let arrow_fn = ts_lf
            .functions
            .iter()
            .find(|f| f.name.starts_with("__lambda_"))
            .expect("inline route arrow lowered as separate function");
        assert!(arrow_fn.is_entrypoint);
        assert!(arrow_fn.insts.iter().any(|i| i.op == OP_SOURCE));
        assert!(arrow_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 1));

        // Kotlin Ktor trailing lambdas `routing { get("/orders/search") { ... } }`
        let kt_src = r#"
fun configureRouting() {
    routing {
        get("/orders/search") {
            val q = call.request.queryParameters["q"] ?: ""
            call.respondText(q)
        }
    }
}
"#;
        let kt_lf = parse_and_lower(2, "Routing.kt", "kotlin", kt_src);
        let ktor_route = kt_lf
            .functions
            .iter()
            .find(|f| f.name.starts_with("__route_get_"))
            .expect("Ktor trailing get lambda lowered");
        assert!(ktor_route.is_entrypoint);
        assert!(ktor_route.insts.iter().any(|i| i.op == OP_SOURCE));
        assert!(
            ktor_route
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 3 && i.imm == HAZ_XSS),
            "Ktor respondText must emit XSS sink; insts = {:?}",
            ktor_route.insts
        );

        // Java lambda assigned to Function<...> and invoked via `.apply(x)`
        let java_lambda_src = r#"
import java.util.function.Function;
public class LambdaDemo {
    public String run(String x) {
        Function<String, String> f = (s) -> s.trim();
        return f.apply(x);
    }
}
"#;
        let mut jfiles = vec![parse_and_lower(
            3,
            "LambdaDemo.java",
            "java",
            java_lambda_src,
        )];
        assert!(
            jfiles[0]
                .functions
                .iter()
                .any(|f| f.name.starts_with("__lambda_")),
            "Java lambda must be lowered as a separate function"
        );
        let jlinked = link_workspace(&mut jfiles);
        assert_eq!(
            jlinked.resolved_calls, 1,
            "f.apply(x) must link directly to the lowered Java lambda"
        );
    }

    #[test]
    fn fix5_ironoak_cst_mismatches_py_go_rust_and_interp() {
        // Python f-string, augmented `+=`, `with`, and `match`
        let py_src = r#"
@app.get("/run")
def run(user_id, path, mode):
    q = f"SELECT * FROM accounts WHERE id = '{user_id}'"
    cursor.execute(q)
    RESPONSE = "prefix:"
    RESPONSE += user_id
    with open(path) as fh:
        pass
    match mode:
        case "a":
            return RESPONSE
        case _:
            return "default"
"#;
        let py_lf = parse_and_lower(0, "py_cst.py", "python", py_src);
        let py_fn = py_lf
            .functions
            .iter()
            .find(|f| f.name == "run")
            .expect("run");
        assert!(
            py_fn
                .sink_templates
                .iter()
                .any(|t| t.secondary_lang == "sql"
                    && t.template.contains("SELECT * FROM accounts")
                    && t.template.contains(TAINT_SENTINEL)),
            "Python f-string must build SQL template with TAINT_SENTINEL; tpls = {:?}",
            py_fn.sink_templates
        );
        assert!(
            py_fn.insts.iter().any(|i| i.op == OP_MERGE),
            "Python f-string and `+=` must emit OP_MERGE"
        );
        assert!(
            py_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 4),
            "Python `with open(path) as fh` must lower open(path) sink"
        );
        assert!(
            py_fn.insts.iter().any(|i| i.op == OP_BRANCH_CONST),
            "Python `match_statement` must emit OP_BRANCH_CONST"
        );

        // Go `if err := c.ShouldBindJSON(&req); err != nil { return }`
        let go_src = r#"
package main
func create(c *gin.Context) {
    var payload Input
    if err := c.ShouldBindJSON(&payload); err != nil {
        return
    }
    db.Exec("DELETE FROM items WHERE id = " + payload.ID)
}
"#;
        let go_lf = parse_and_lower(1, "handler.go", "go", go_src);
        let go_fn = go_lf
            .functions
            .iter()
            .find(|f| f.name == "create")
            .expect("create");
        assert!(
            go_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SOURCE && (i.imm & BIT_HTTP_BODY) != 0),
            "Go `if err := c.ShouldBindJSON(&payload); err != nil` must lower ShouldBindJSON out-param source; insts = {:?}",
            go_fn.insts
        );
        assert!(
            go_fn.insts.iter().any(|i| i.op == OP_BRANCH_CONST),
            "Go `if init; cond` must still branch on `err != nil`"
        );
        assert!(
            go_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 1),
            "SQLi sink after `if err := ...; err != nil` must be lowered"
        );

        // Rust `format!` macro + destructuring `Form(form): Form<Login>` + tail return
        let rs_src = r#"
async fn login(Form(form): Form<LoginForm>) -> String {
    let sql = format!("SELECT * FROM users WHERE name = '{}'", form.user);
    db.execute(sql);
    form.user
}
"#;
        let rs_lf = parse_and_lower(2, "auth.rs", "rust", rs_src);
        let rs_fn = rs_lf
            .functions
            .iter()
            .find(|f| f.name == "login")
            .expect("login");
        assert!(
            rs_fn.is_entrypoint,
            "bare Rust Form<LoginForm> must infer entrypoint"
        );
        assert_eq!(
            rs_fn.param_names,
            vec!["form".to_string()],
            "destructuring Form(form) must bind `form`, NOT `Form`"
        );
        assert!(
            rs_fn
                .sink_templates
                .iter()
                .any(|t| t.secondary_lang == "sql"
                    && t.template.contains("SELECT * FROM users WHERE name = '")
                    && t.template.contains(TAINT_SENTINEL)),
            "Rust format! must construct SQL SinkTemplate; tpls = {:?}",
            rs_fn.sink_templates
        );
        assert!(
            rs_fn.insts.iter().any(|i| i.op == OP_RETURN),
            "Rust tail expression `form.user` must emit implicit OP_RETURN"
        );

        // TypeScript template string lowers actual CST expression inside `${...}`
        let ts_src = r#"
export function find(req: any, res: any) {
    const q = `SELECT * FROM t WHERE id = '${req.query.id}'`;
    db.query(q);
}
"#;
        let ts_lf = parse_and_lower(3, "interp.ts", "typescript", ts_src);
        let ts_fn = ts_lf
            .functions
            .iter()
            .find(|f| f.name == "find")
            .expect("find");
        assert!(
            ts_fn.insts.iter().any(|i| i.op == OP_SOURCE),
            "template_substitution `${{req.query.id}}` must lower inner source expression"
        );
        assert!(
            ts_fn
                .sink_templates
                .iter()
                .any(|t| t.template.contains("SELECT * FROM t")
                    && t.template.contains(TAINT_SENTINEL))
        );
    }

    #[test]
    fn fix6_kotlin_and_swift_flat_lowerer() {
        // Kotlin: 3-token `@GetMapping`, `@RequestParam`, bare `$customerCode`, `?:`
        let kt_src = r#"
@GetMapping("/orders")
fun search(@RequestParam customerCode: String): String {
    val q = "SELECT * FROM orders WHERE code = '$customerCode'"
    db.exec(q)
    val fallback = call.parameters["x"] ?: "none"
    fallback
}
"#;
        let kt_lf = parse_and_lower(0, "Orders.kt", "kotlin", kt_src);
        let kt_fn = kt_lf
            .functions
            .iter()
            .find(|f| f.name == "search")
            .expect("Kotlin search");
        assert!(
            kt_fn.is_entrypoint,
            "3-token @GetMapping(\"/orders\") must infer entrypoint; decs = {:?}",
            kt_fn.decorators
        );
        assert!(
            kt_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SOURCE && (i.imm & BIT_HTTP_PARAM) != 0),
            "@RequestParam customerCode must be seeded with BIT_HTTP_PARAM"
        );
        assert!(
            kt_fn
                .sink_templates
                .iter()
                .any(|t| t.secondary_lang == "sql"
                    && t.template.contains("SELECT * FROM orders WHERE code = '")
                    && t.template.contains(TAINT_SENTINEL)),
            "Kotlin bare `$customerCode` must build SQL SinkTemplate; tpls = {:?}",
            kt_fn.sink_templates
        );
        assert!(
            kt_fn.insts.iter().any(|i| i.op == OP_RETURN),
            "Kotlin tail expression must emit implicit OP_RETURN"
        );

        // Swift: `try await sql.raw(...).all()`, `proc.arguments = [...]`, `try proc.run()`, `??`
        let sw_src = r#"
func handle(req: Request) async throws -> Response {
    let q = req.query["q"] ?? ""
    let rows = try await sql.raw("SELECT * FROM items WHERE name = '\(q)'").all()
    let proc = Process()
    proc.arguments = ["-c", q]
    try proc.run()
    return Response(body: q)
}
"#;
        let sw_lf = parse_and_lower(1, "Routes.swift", "swift", sw_src);
        let sw_fn = sw_lf
            .functions
            .iter()
            .find(|f| f.name == "handle")
            .expect("Swift handle");
        assert!(
            sw_fn.is_entrypoint,
            "Swift Vapor `req: Request` must infer entrypoint"
        );
        assert!(
            sw_fn
                .sink_templates
                .iter()
                .any(|t| t.secondary_lang == "sql"
                    && t.template.contains("SELECT * FROM items")
                    && t.template.contains(TAINT_SENTINEL)),
            "Swift `try await sql.raw(...).all()` must emit SQLi sink + template; insts = {:?}, tpls = {:?}",
            sw_fn.insts,
            sw_fn.sink_templates
        );
        assert!(
            sw_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 2 && i.imm == HAZ_CMDI),
            "Swift `proc.arguments = [...]` + `try proc.run()` must emit CMDi sink; insts = {:?}",
            sw_fn.insts
        );
        assert!(
            sw_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 3 && i.imm == HAZ_XSS),
            "Swift `Response(body: q)` must emit XSS sink"
        );
    }

    #[test]
    fn fix7_var_types_configparser_slices_and_typed_linking() {
        // Java var_types: InitialDirContext idc & XPath xp + cross-file typed class field UserService svc
        let ctrl_java = r#"
public class DirectoryController {
    private final UserService svc;
    public void lookup(String user, String expr) throws Exception {
        InitialDirContext idc = new InitialDirContext();
        idc.search("ou=users", "(uid=" + user + ")", null);
        XPath xp = XPathFactory.newInstance().newXPath();
        xp.evaluate(expr, doc);
        svc.findUser(user);
    }
}
"#;
        let svc_java = r#"
public class UserService {
    public String findUser(String u) {
        return u;
    }
}
"#;
        let mut files = vec![
            parse_and_lower(0, "DirectoryController.java", "java", ctrl_java),
            parse_and_lower(1, "UserService.java", "java", svc_java),
        ];
        let linked = link_workspace(&mut files);
        let lookup = files[0]
            .functions
            .iter()
            .find(|f| f.name == "lookup")
            .expect("lookup");
        assert!(
            lookup
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 8 && i.imm == HAZ_LDAPI),
            "InitialDirContext idc.search(...) must match LDAP sink via var_types; insts = {:?}",
            lookup.insts
        );
        assert!(
            lookup
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 9 && i.imm == HAZ_XPATHI),
            "XPath xp.evaluate(...) must match XPath sink via var_types; insts = {:?}",
            lookup.insts
        );
        assert!(
            lookup
                .call_sites
                .iter()
                .any(|cs| cs.method_name == "findUser"
                    && cs.receiver_type.as_deref() == Some("UserService")),
            "typed field call `svc.findUser` must carry receiver_type = UserService; cs = {:?}",
            lookup.call_sites
        );
        assert!(
            linked.resolved_calls >= 1,
            "typed field call `svc.findUser` must resolve to UserService.findUser across files"
        );

        // Python 3-arg ConfigParser.set/get + slice propagation + list append
        let py_src = r#"
import configparser
def config_and_slice(x):
    cp = configparser.ConfigParser()
    cp.set("main", "a", x)
    clean_val = cp.get("main", "b")
    sliced = x[1:5]
    lst = []
    lst.append(x)
    first = lst[0]
    return sliced
"#;
        let py_lf = parse_and_lower(2, "cfg_slice.py", "python", py_src);
        let py_fn = py_lf
            .functions
            .iter()
            .find(|f| f.name == "config_and_slice")
            .expect("config_and_slice");
        let hash_a = fnv1a_56(b"a");
        let hash_b = fnv1a_56(b"b");
        assert!(
            py_fn
                .insts
                .iter()
                .any(|i| i.op == OP_STORE_KEY && i.aux == 1 && i.imm == hash_a),
            "3-arg ConfigParser.set(\"main\", \"a\", x) must store under key \"a\" (arg 1); insts = {:?}",
            py_fn.insts
        );
        assert!(
            py_fn
                .insts
                .iter()
                .any(|i| i.op == OP_LOAD_KEY && i.aux == 1 && i.imm == hash_b),
            "2-arg ConfigParser.get(\"main\", \"b\") must load key \"b\" (arg 1); insts = {:?}",
            py_fn.insts
        );
        // Slice `x[1:5]` must emit OP_COPY, NOT OP_LOAD_KEY with key `1:5`
        let slice_hash = fnv1a_56(b"1:5");
        assert!(
            !py_fn
                .insts
                .iter()
                .any(|i| i.op == OP_LOAD_KEY && i.imm == slice_hash),
            "Python slice x[1:5] must not emit OP_LOAD_KEY"
        );
        assert!(
            py_fn.insts.iter().any(|i| i.op == OP_MERGE),
            "lst.append(x) must merge taint into lst"
        );
    }

    #[test]
    fn fix8_expanded_catalog_entrypoints_sinks_crypto_and_prng() {
        // NestJS controller decorator + param decorator + HTML return XSS
        let nest_ts = r#"
class UsersController {
    @Get('/profile')
    profile(@Query('name') name: string) {
        return `<section>${name}</section>`;
    }
}
"#;
        let nest_lf = parse_and_lower(0, "users.controller.ts", "typescript", nest_ts);
        let prof = nest_lf
            .functions
            .iter()
            .find(|f| f.name == "profile")
            .expect("NestJS method name must be `profile`, NOT `Get`");
        assert_eq!(prof.param_names, vec!["name".to_string()]);
        assert!(prof.is_entrypoint);
        assert!(
            prof.insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 3 && i.imm == HAZ_XSS),
            "NestJS route returning HTML template must emit XSS sink"
        );

        // Java Trust Boundary: session.setAttribute checks BOTH key and value (primary_arg: None)
        // + qualified java.io.File + Spring JdbcTemplate
        let java_src = r#"
public class Expanded {
    public void run(HttpSession session, JdbcTemplate jdbc, String taintedKey, String path) {
        session.setAttribute(taintedKey, "constant_val");
        new java.io.File(path);
        jdbc.queryForList("SELECT * FROM t WHERE id = " + taintedKey);
    }
}
"#;
        let java_lf = parse_and_lower(1, "Expanded.java", "java", java_src);
        let jfn = java_lf
            .functions
            .iter()
            .find(|f| f.name == "run")
            .expect("run");
        let tb_sinks: Vec<_> = jfn
            .insts
            .iter()
            .filter(|i| i.op == OP_SINK && i.dst == 15 && i.imm == HAZ_TRUSTBOUND)
            .collect();
        assert_eq!(
            tb_sinks.len(),
            2,
            "session.setAttribute must emit Trust Boundary sinks for BOTH key and value; got {tb_sinks:?}"
        );
        assert!(
            jfn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 4),
            "new java.io.File(path) must emit Path Traversal sink"
        );
        assert!(
            jfn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 1),
            "JdbcTemplate.queryForList must emit SQLi sink"
        );

        // Python hashlib.new("md5"), random.choice, codecs.open, sqlalchemy.text
        let py_src = r#"
import hashlib, random, codecs, sqlalchemy
def audit(x):
    h = hashlib.new("md5")
    r = random.choice(["a", "b"])
    codecs.open(x)
    sqlalchemy.text("SELECT * FROM t WHERE a = " + x)
"#;
        let py_lf = parse_and_lower(2, "audit.py", "python", py_src);
        assert!(
            py_lf.direct_findings.iter().any(|f| f.rule_id == 17),
            "hashlib.new(\"md5\") must trigger Weak Hash (17)"
        );
        assert!(
            py_lf.direct_findings.iter().any(|f| f.rule_id == 18),
            "random.choice must trigger Weak PRNG (18)"
        );
        let pfn = py_lf
            .functions
            .iter()
            .find(|f| f.name == "audit")
            .expect("audit");
        assert!(pfn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 4));
        assert!(pfn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 1));

        // Swift: arc4random MUST NOT be flagged as weak PRNG; rand() MUST be flagged; Data(contentsOf:) is Path sink
        let sw_src = r#"
func cryptoAndFile(p: String) {
    let good = arc4random()
    let bad = rand()
    let d = Data(contentsOf: p)
}
"#;
        let sw_lf = parse_and_lower(3, "Crypto.swift", "swift", sw_src);
        let prng_hits: Vec<_> = sw_lf
            .direct_findings
            .iter()
            .filter(|f| f.rule_id == 18)
            .collect();
        assert_eq!(
            prng_hits.len(),
            1,
            "arc4random must NOT be flagged; only rand() should trigger rule 18; got {prng_hits:?}"
        );
        let sfn = sw_lf
            .functions
            .iter()
            .find(|f| f.name == "cryptoAndFile")
            .expect("cryptoAndFile");
        assert!(
            sfn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 4),
            "Swift Data(contentsOf:) must emit Path Traversal sink"
        );

        // Ruby params.require(:user).permit(:name) + Rust imported fs::read_to_string
        let rb_src = r#"
def update_user
    name = params.require(:user).permit(:name)
    Kernel.system(name)
end
"#;
        let rb_lf = parse_and_lower(4, "users.rb", "ruby", rb_src);
        let rbfn = rb_lf
            .functions
            .iter()
            .find(|f| f.name == "update_user")
            .expect("update_user");
        assert!(rbfn.insts.iter().any(|i| i.op == OP_SOURCE));
        assert!(rbfn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 2));

        let rs_src = r#"
use std::fs;
fn read_cfg(p: &str) {
    let _ = fs::read_to_string(p);
}
"#;
        let rs_lf = parse_and_lower(5, "cfg.rs", "rust", rs_src);
        let rsfn = rs_lf
            .functions
            .iter()
            .find(|f| f.name == "read_cfg")
            .expect("read_cfg");
        assert!(
            rsfn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 4),
            "imported Rust fs::read_to_string must emit Path Traversal sink"
        );
    }

    #[test]
    fn fix9_and_fix10_tail_returns_and_secondary_sink_candidates() {
        // Ruby & Swift implicit tail returns
        let rb_src = r#"
def pass_through(x)
    x
end
"#;
        let rb_lf = parse_and_lower(0, "helper.rb", "ruby", rb_src);
        let rb_fn = rb_lf
            .functions
            .iter()
            .find(|f| f.name == "pass_through")
            .expect("Ruby pass_through");
        assert!(
            rb_fn.insts.iter().any(|i| i.op == OP_RETURN),
            "Ruby tail expression must emit implicit OP_RETURN"
        );

        let sw_src = r#"
func echoVal(x: String) -> String {
    x
}
"#;
        let sw_lf = parse_and_lower(1, "helper.swift", "swift", sw_src);
        let sw_fn = sw_lf
            .functions
            .iter()
            .find(|f| f.name == "echoVal")
            .expect("Swift echoVal");
        assert!(
            sw_fn.insts.iter().any(|i| i.op == OP_RETURN),
            "Swift tail expression must emit implicit OP_RETURN"
        );

        // Fix 10: Unresolved external call with embedded SQL template emits secondary-parser OP_SINK + SinkTemplate,
        // while a resolved workspace call neutralizes the speculative sink so real summaries decide!
        let caller_py = r#"
@app.get("/report")
def report(uid):
    q = "SELECT * FROM invoices WHERE user_id = '" + uid + "'"
    external_driver.run_custom(q)
    safe_local_helper(q)
"#;
        let helper_py = r#"
def safe_local_helper(sql_text):
    return "ignored"
"#;
        let mut files = vec![
            parse_and_lower(2, "caller.py", "python", caller_py),
            parse_and_lower(3, "helper.py", "python", helper_py),
        ];
        // Before linking, both unknown calls have candidate secondary SQL templates
        assert_eq!(
            files[0].functions[0].sink_templates.len(),
            2,
            "expected 2 candidate templates before linking"
        );
        let linked = link_workspace(&mut files);
        assert_eq!(linked.resolved_calls, 1);
        // After linking, `safe_local_helper` is neutralized while unresolved `external_driver.run_custom` keeps its SQL sink!
        assert_eq!(
            files[0].functions[0].sink_templates.len(),
            1,
            "unresolved external call must keep its SQL SinkTemplate while resolved call is neutralized; tpls = {:?}",
            files[0].functions[0].sink_templates
        );
        assert_eq!(
            files[0].functions[0].sink_templates[0].secondary_lang,
            "sql"
        );
    }

    #[test]
    fn maple3d_regex_and_sanitizer_charset_compiler() {
        // 1. Strict alphanumeric + underscore/dash whitelist
        let cs1 = compile_regex_charset(r"^[a-zA-Z0-9_-]+$").expect("alnum_- charset");
        assert!(cs1.contains_byte(b'a'));
        assert!(cs1.contains_byte(b'Z'));
        assert!(cs1.contains_byte(b'9'));
        assert!(cs1.contains_byte(b'_'));
        assert!(cs1.contains_byte(b'-'));
        for &meta in b"'\"<>;|&`$/\\\r\n " {
            assert!(
                !cs1.contains_byte(meta),
                "metacharacter {:?} must NOT be in ^[a-zA-Z0-9_-]+$",
                meta as char
            );
        }

        // 2. Finite literal alternation
        let cs2 = compile_regex_charset(r"^(status|info)$").expect("status|info charset");
        assert!(cs2.contains_byte(b's'));
        assert!(cs2.contains_byte(b't'));
        assert!(cs2.contains_byte(b'f'));
        assert!(cs2.contains_byte(b'o'));
        assert!(!cs2.contains_byte(b'z'));
        assert!(!cs2.contains_byte(b'0'));
        assert!(!cs2.contains_byte(b'\''));

        // 3. Negated character class `[^'<>]+`
        let cs3 = compile_regex_charset(r"[^'<>]+").expect("negated class charset");
        assert!(!cs3.contains_byte(b'\''));
        assert!(!cs3.contains_byte(b'<'));
        assert!(!cs3.contains_byte(b'>'));
        assert!(cs3.contains_byte(b'a'));
        assert!(cs3.contains_byte(b'"'));

        // 4. Case-insensitive flag `(?i)` and rich punctuation whitelist
        let cs4 = compile_regex_charset(r"(?i)^[a-f0-9]+$").expect("case-insensitive hex");
        assert_eq!(cs4, MapleCharSet128::hex());

        let cs5 = compile_regex_charset(r"^[a-zA-Z0-9 _.#%\-]+$").expect("safe label charset");
        assert!(cs5.contains_byte(b' '));
        assert!(cs5.contains_byte(b'.'));
        assert!(cs5.contains_byte(b'%'));
        for &bad in b"'\"<>;|/\\\r\n" {
            assert!(!cs5.contains_byte(bad));
        }

        // 5. Wildcard `.` must conservatively return None
        assert!(compile_regex_charset(".*").is_none());
        assert!(compile_regex_charset("^.*$").is_none());
        assert!(compile_regex_charset("^a.b$").is_none());

        // 6. Removed substring & builtin sanitizer alphabets
        let no_quote = charset_for_removed_substring("'").expect("remove single quote");
        assert!(!no_quote.contains_byte(b'\''));
        assert!(no_quote.contains_byte(b'a'));

        let no_path = charset_for_removed_substring("../").expect("remove traversal");
        assert!(!no_path.contains_byte(b'/'));
        assert!(!no_path.contains_byte(b'\\'));

        assert_eq!(
            charset_for_builtin_sanitizer("html.escape"),
            Some(MapleCharSet128::after_html_escape())
        );
        assert_eq!(
            charset_for_builtin_sanitizer("html.escapestring"),
            Some(MapleCharSet128::after_html_escape())
        );
        assert_eq!(
            charset_for_builtin_sanitizer("encodeuricomponent"),
            Some(MapleCharSet128::urlencoded_alphabet())
        );
        assert_eq!(
            charset_for_builtin_sanitizer("base64.b64encode"),
            Some(MapleCharSet128::base64_alphabet())
        );
        assert_eq!(
            charset_for_builtin_sanitizer("uuid.fromstring"),
            Some(MapleCharSet128::hex().with_byte(b'-'))
        );
    }

    #[test]
    fn maple3d_concrete_strings_java_switch_cast_braceless_if_and_ternary() {
        let java_src = r#"
import java.util.HashMap;
public class ControlFlowDemo {
    public String run(HttpServletRequest req, String param) {
        HashMap<String, Object> map = new HashMap<>();
        map.put("keyA", param);
        map.put("keyB", "safe");
        String picked = (String) map.get("keyB");

        String possible = "ABC";
        char guess = possible.charAt(1);
        String bar = "init";
        switch (guess) {
            case 'A':
                bar = param;
                break;
            case 'B':
                bar = "safe_branch";
                break;
            default:
                bar = "other";
                break;
        }

        int loc = -1;
        if (param != null) loc = 5;
        String chosen = (10 > 5) ? "const_yes" : param;
        String dyn = (loc > 0) ? param : "fallback";
        return bar;
    }
}
"#;
        let lf = parse_and_lower(0, "ControlFlowDemo.java", "java", java_src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "run")
            .expect("run lowered");

        // 1. Cast `(String) map.get("keyB")` must emit OP_LOAD_KEY with hash("keyB")
        let key_b_hash = fnv1a_56(b"keyB");
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_LOAD_KEY && i.aux == 1 && i.imm == key_b_hash),
            "cast `(String) map.get(\"keyB\")` must emit OP_LOAD_KEY; insts = {:?}",
            func.insts
        );

        // 2. Concrete `possible.charAt(1)` must evaluate to `OP_KILL(pack_const_str(fnv1a_56(b"B")))`
        let b_packed = pack_const_str(fnv1a_56(b"B")) as u64;
        assert!(
            func.insts
                .iter()
                .filter(|i| i.op == OP_KILL && i.imm == b_packed)
                .count()
                >= 2,
            "expected concrete charAt(1) AND case 'B' to both pack hash(\"B\"); insts = {:?}",
            func.insts
        );

        // 3. Java `switch_expression` must emit BIN_EQ + OP_BRANCH_CONST and lower `s_assign`
        assert!(
            func.insts
                .iter()
                .filter(|i| i.op == OP_CONST_BINOP && i.aux == BIN_EQ)
                .count()
                >= 2,
            "Java switch_expression must emit BIN_EQ per case"
        );
        assert!(
            func.insts
                .iter()
                .filter(|i| i.op == OP_BRANCH_CONST)
                .count()
                >= 4,
            "expected OP_BRANCH_CONST for switch cases, braceless if, and dynamic ternary"
        );

        // 4. Braceless `if (param != null) loc = 5;` must emit packed constant `5` and assign it
        let five_packed = pack_const_int(5) as u64;
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_KILL && i.imm == five_packed),
            "braceless `if` assignment `loc = 5` must execute; insts = {:?}",
            func.insts
        );

        // 5. Constant ternary `(10 > 5) ? "const_yes" : param` folds to `"const_yes"`
        let yes_packed = pack_const_str(fnv1a_56(b"const_yes")) as u64;
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_KILL && i.imm == yes_packed),
            "constant ternary must evaluate true arm"
        );

        // Python concrete string indexing `possible = "ABC"; guess = possible[1]`
        let py_src = r#"
def pick():
    possible = "ABC"
    guess = possible[1]
    return guess
"#;
        let py_lf = parse_and_lower(1, "pick.py", "python", py_src);
        let py_fn = py_lf
            .functions
            .iter()
            .find(|f| f.name == "pick")
            .expect("pick");
        assert!(
            py_fn
                .insts
                .iter()
                .any(|i| i.op == OP_KILL && i.imm == b_packed),
            "Python possible[1] must concretely fold to \"B\"; insts = {:?}",
            py_fn.insts
        );
    }

    #[test]
    fn maple3d_ordered_mutable_list_add_remove_get() {
        let java_src = r#"
import java.util.ArrayList;
import java.util.List;
public class ListFlow {
    public String taintedAtZero(String param) {
        List<String> list = new ArrayList<>();
        list.add("safe");
        list.add(param);
        list.remove(0);
        String bar = list.get(0);
        return bar;
    }
    public String safeAtZero(String param) {
        List<String> list = new ArrayList<>();
        list.add(param);
        list.add("safe");
        list.remove(0);
        String bar = list.get(0);
        return bar;
    }
}
"#;
        let lf = parse_and_lower(0, "ListFlow.java", "java", java_src);

        // Case 1: `remove(0)` shifts `param` down to index 0 -> `list.get(0)` copies from `param`!
        let fn_tainted = lf
            .functions
            .iter()
            .find(|f| f.name == "taintedAtZero")
            .expect("taintedAtZero");
        let param_var = fn_tainted
            .insts
            .iter()
            .find(|i| i.op == OP_SOURCE)
            .expect("param source")
            .dst;
        assert!(
            fn_tainted
                .insts
                .iter()
                .any(|i| i.op == OP_COPY && i.src1 == param_var),
            "after remove(0), list.get(0) must emit OP_COPY directly from param ({param_var}); insts = {:?}",
            fn_tainted.insts
        );
        assert!(
            !fn_tainted.insts.iter().any(|i| i.op == OP_LOAD_KEY),
            "tracked ordered list.get(0) should bypass conservative OP_LOAD_KEY"
        );

        // Case 2: `remove(0)` shifts `"safe"` down to index 0 -> `list.get(0)` copies from `"safe"`, NOT `param`!
        let fn_safe = lf
            .functions
            .iter()
            .find(|f| f.name == "safeAtZero")
            .expect("safeAtZero");
        let safe_lit_var = fn_safe
            .insts
            .iter()
            .find(|i| i.op == OP_KILL && i.imm == pack_const_str(fnv1a_56(b"safe")) as u64)
            .expect("safe literal")
            .dst;
        assert!(
            fn_safe
                .insts
                .iter()
                .any(|i| i.op == OP_COPY && i.src1 == safe_lit_var),
            "after removing param at 0, list.get(0) must copy from clean literal ({safe_lit_var}); insts = {:?}",
            fn_safe.insts
        );
    }

    #[test]
    fn maple3d_derived_relational_projection_and_dominating_guards() {
        let py_src = r#"
from urllib.parse import urlparse

@app.get("/go")
def go_redirect(bar):
    u = urlparse(bar)
    if u.netloc not in ['google.com']:
        return "blocked"
    return redirect(bar)
"#;
        let lf = parse_and_lower(0, "redir.py", "python", py_src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "go_redirect")
            .expect("go_redirect");

        let bar_var = func
            .insts
            .iter()
            .find(|i| i.op == OP_SOURCE)
            .expect("bar param source")
            .dst;

        // Must emit OP_CHARSET_GUARD with aux=1 (relational back-propagation to parent `bar_var`!)
        let cg = func
            .insts
            .iter()
            .find(|i| i.op == OP_CHARSET_GUARD && i.aux == 1 && i.dst == bar_var)
            .unwrap_or_else(|| {
                panic!(
                    "expected OP_CHARSET_GUARD(aux=1, dst=bar_var={bar_var}); insts = {:?}",
                    func.insts
                )
            });
        let mask = func.charset_masks[cg.imm as usize];
        assert!(mask.contains_byte(b'g'));
        assert!(mask.contains_byte(b'.'));
        assert!(!mask.contains_byte(b'\''));
        assert!(!mask.contains_byte(b'<'));

        // Must also emit OP_GUARD_SANITIZE on `bar_var`
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_GUARD_SANITIZE && i.dst == bar_var),
            "expected relational OP_GUARD_SANITIZE on parent bar_var={bar_var}; insts = {:?}",
            func.insts
        );

        // Python two-token `not in` with `raise` terminating rejecting branch
        let py_not_in = r#"
@app.get("/run")
def run_cmd(action):
    if action not in ("status", "info"):
        raise ValueError("invalid")
    os.system(action)
"#;
        let lf2 = parse_and_lower(1, "cmd.py", "python", py_not_in);
        let fn2 = lf2
            .functions
            .iter()
            .find(|f| f.name == "run_cmd")
            .expect("run_cmd");
        assert!(
            fn2.insts.iter().any(|i| i.op == OP_CHARSET_GUARD),
            "Python `not in` must emit OP_CHARSET_GUARD; insts = {:?}",
            fn2.insts
        );
        // The `then` block (which executes `raise ValueError`) must NOT connect to merge_blk!
        let b0 = fn2.blocks[0];
        let then_blk = fn2.blocks[b0.succ_true as usize];
        assert_eq!(
            then_blk.succ_true, MAPLE_NO_BLOCK,
            "rejecting `raise` block must terminate and NOT fall through to merge"
        );
    }

    #[test]
    fn maple3d_typestate_xxe_yaml_cookie_sysprop_and_nullability() {
        // 1. Java XXE unsafe vs setFeature-hardened + SafeConstructor YAML + Cookie typestate + safe System.getProperty
        let java_src = r#"
import javax.xml.parsers.DocumentBuilderFactory;
import javax.servlet.http.Cookie;
import org.yaml.snakeyaml.Yaml;
import org.yaml.snakeyaml.constructor.SafeConstructor;
public class TypestateDemo {
    public void unsafeXml(String xml) throws Exception {
        DocumentBuilderFactory dbf = DocumentBuilderFactory.newInstance();
        var db = dbf.newDocumentBuilder();
        db.parse(xml);
    }
    public void safeXml(String xml) throws Exception {
        DocumentBuilderFactory dbf = DocumentBuilderFactory.newInstance();
        dbf.setFeature("http://apache.org/xml/features/disallow-doctype-decl", true);
        var db = dbf.newDocumentBuilder();
        db.parse(xml);
    }
    public void safeYaml(String data) {
        Yaml y = new Yaml(new SafeConstructor());
        y.load(data);
    }
    public void cookies(HttpServletResponse response) {
        Cookie good = new Cookie("a", "1");
        good.setSecure(true);
        response.addCookie(good);
        Cookie bad = new Cookie("b", "2");
        response.addCookie(bad);
    }
    public void safeSysPropAndArgv(String param) throws Exception {
        String cwd = System.getProperty("user.dir");
        Runtime.getRuntime().exec(new String[]{"echo", param});
        Runtime.getRuntime().exec("ls", null, new java.io.File(cwd));
    }
}
"#;
        let lf = parse_and_lower(0, "TypestateDemo.java", "java", java_src);

        let unsafe_xml = lf.functions.iter().find(|f| f.name == "unsafeXml").unwrap();
        assert!(
            unsafe_xml
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_SET && i.imm == TS_XML_UNSAFE)
        );
        assert!(unsafe_xml.insts.iter().any(|i| {
            i.op == OP_TYPESTATE && i.aux == TS_OP_CHECK && i.dst == 7 && i.imm == TS_XML_UNSAFE
        }));
        assert!(
            !unsafe_xml
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_CLEAR && i.imm == TS_XML_UNSAFE)
        );

        let safe_xml = lf.functions.iter().find(|f| f.name == "safeXml").unwrap();
        assert!(
            safe_xml
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_CLEAR && i.imm == TS_XML_UNSAFE),
            "setFeature(disallow-doctype-decl, true) must emit OP_TYPESTATE(CLEAR, TS_XML_UNSAFE)"
        );
        assert!(
            !safe_xml.insts.iter().any(|i| i.op == OP_SINK && i.dst == 7),
            "hardened DocumentBuilder.parse must NOT emit unconditional XXE OP_SINK"
        );

        let safe_yaml = lf.functions.iter().find(|f| f.name == "safeYaml").unwrap();
        assert!(
            safe_yaml
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_SET && i.imm == TS_DESER_SAFE)
        );
        assert!(
            !safe_yaml
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 6 && i.imm == HAZ_DESER),
            "SafeConstructor YAML must emit ZERO Deser OP_SINK"
        );

        let cookies = lf.functions.iter().find(|f| f.name == "cookies").unwrap();
        assert_eq!(
            cookies
                .insts
                .iter()
                .filter(|i| {
                    i.op == OP_TYPESTATE && i.aux == TS_OP_SET && i.imm == TS_COOKIE_NO_SECURE
                })
                .count(),
            2
        );
        assert_eq!(
            cookies
                .insts
                .iter()
                .filter(|i| {
                    i.op == OP_TYPESTATE && i.aux == TS_OP_CLEAR && i.imm == TS_COOKIE_NO_SECURE
                })
                .count(),
            1
        );
        assert_eq!(
            cookies
                .insts
                .iter()
                .filter(|i| {
                    i.op == OP_TYPESTATE
                        && i.aux == TS_OP_CHECK
                        && i.dst == 20
                        && i.imm == TS_COOKIE_NO_SECURE
                })
                .count(),
            2
        );

        let safe_sys = lf
            .functions
            .iter()
            .find(|f| f.name == "safeSysPropAndArgv")
            .unwrap();
        assert!(
            !safe_sys
                .insts
                .iter()
                .any(|i| i.op == OP_SOURCE && (i.imm & ALL_SOURCE_BITS) != 0),
            "System.getProperty(\"user.dir\") must NOT emit an attacker OP_SOURCE; insts = {:?}",
            safe_sys.insts
        );
        // Only the second `exec("ls", null, dir)` emits a sink on literal `"ls"` (arg 0), NOT on `new String[]{"echo", param}`!
        let cmdi_sinks: Vec<_> = safe_sys
            .insts
            .iter()
            .filter(|i| i.op == OP_SINK && i.dst == 2)
            .collect();
        assert_eq!(
            cmdi_sinks.len(),
            1,
            "non-shell argv array must NOT emit CMDi and Runtime.exec must only check arg 0; got {cmdi_sinks:?}"
        );

        // 2. Python nullability typestate (`dict.get(k)` -> `TS_MAYBE_NULL`, cleared by `if x is not None:`)
        let py_null = r#"
def fetch(d):
    x = d.get("k")
    if x is not None:
        return x.upper()
    return ""
"#;
        let py_lf = parse_and_lower(1, "null.py", "python", py_null);
        let py_fn = py_lf.functions.iter().find(|f| f.name == "fetch").unwrap();
        assert!(
            py_fn
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_SET && i.imm == TS_MAYBE_NULL)
        );
        assert!(
            py_fn
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_CLEAR && i.imm == TS_MAYBE_NULL)
        );
        assert!(py_fn.insts.iter().any(|i| {
            i.op == OP_TYPESTATE && i.aux == TS_OP_CHECK && i.dst == 22 && i.imm == TS_MAYBE_NULL
        }));
    }

    #[test]
    fn maple3d_polyglot_go_bash_python_ruby_rust_php_fixes() {
        // 1. Go: `r.URL.Query().Get("host")` source + `html.EscapeString` OP_CHARSET_INTERSECT
        let go_src = r#"
package main
import (
    "html"
    "net/http"
)
func handler(w http.ResponseWriter, r *http.Request) {
    host := r.URL.Query().Get("host")
    safe := html.EscapeString(host)
    w.Write([]byte(safe))
}
"#;
        let go_lf = parse_and_lower(0, "main.go", "go", go_src);
        let go_fn = go_lf
            .functions
            .iter()
            .find(|f| f.name == "handler")
            .expect("Go handler");
        assert!(
            go_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SOURCE && (i.imm & BIT_HTTP_PARAM) != 0),
            "r.URL.Query().Get(\"host\") must emit BIT_HTTP_PARAM OP_SOURCE; insts = {:?}",
            go_fn.insts
        );
        assert!(
            go_fn.insts.iter().any(|i| i.op == OP_CHARSET_INTERSECT),
            "html.EscapeString must emit OP_CHARSET_INTERSECT; insts = {:?}",
            go_fn.insts
        );
        assert!(
            go_fn
                .charset_masks
                .contains(&MapleCharSet128::after_html_escape())
        );

        // 2. Bash: `local user_hook="$1"` + `eval "$user_hook"`
        let sh_src = "run_hook() {\n    local user_hook=\"$1\"\n    eval \"$user_hook\"\n}\n";
        let sh_lf = parse_and_lower(1, "hook.sh", "bash", sh_src);
        let sh_fn = sh_lf
            .functions
            .iter()
            .find(|f| f.name == "run_hook")
            .expect("Bash run_hook");
        let sh_src_var = sh_fn
            .insts
            .iter()
            .find(|i| i.op == OP_SOURCE)
            .expect("Bash $1 OP_SOURCE")
            .dst;
        let sh_sink_var = sh_fn
            .insts
            .iter()
            .find(|i| i.op == OP_SINK && i.dst == 2)
            .expect("Bash eval CMDi sink")
            .src1;
        assert!(
            sh_fn
                .insts
                .iter()
                .any(|i| i.op == OP_COPY && i.dst == sh_sink_var && i.src1 == sh_src_var),
            "Bash local user_hook=\"$1\" -> eval \"$user_hook\" must connect source {sh_src_var} to sink {sh_sink_var}; insts = {:?}",
            sh_fn.insts
        );

        // 3. Python: `Path(base) / bar`, `flask.session['k'] = bar`, `RESPONSE += ...; return RESPONSE`,
        //    `for k in request.form.keys():`, `io.StringIO`, and closure factory!
        let py_src = r#"
@app.route("/ops")
def ops(bar):
    p = Path("/srv/data") / bar
    p.read_text()
    flask.session["user"] = bar
    buf = io.StringIO()
    buf.write(bar)
    out = buf.getvalue()
    for k in request.form.keys():
        os.system(k)
    RESPONSE = ""
    RESPONSE += out
    return RESPONSE

def make_reader(raw):
    def read():
        return raw.strip()
    return read
"#;
        let py_lf = parse_and_lower(2, "ops.py", "python", py_src);
        let ops_fn = py_lf
            .functions
            .iter()
            .find(|f| f.name == "ops")
            .expect("ops");
        assert!(
            ops_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 4 && i.imm == HAZ_PATH),
            "Path(base) / bar -> p.read_text() must emit Path Traversal sink"
        );
        assert!(
            ops_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 15 && i.imm == HAZ_TRUSTBOUND),
            "flask.session['user'] = bar must emit Trust Boundary sink"
        );
        assert!(
            ops_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 3 && i.imm == HAZ_XSS),
            "Flask RESPONSE += ...; return RESPONSE must emit XSS sink"
        );
        assert!(
            ops_fn
                .insts
                .iter()
                .filter(|i| i.op == OP_SOURCE && (i.imm & BIT_HTTP_PARAM) != 0)
                .count()
                >= 2,
            "for k in request.form.keys() must emit OP_SOURCE"
        );
        let reader_factory = py_lf
            .functions
            .iter()
            .find(|f| f.name == "make_reader")
            .expect("make_reader");
        assert!(
            reader_factory.insts.iter().any(|i| i.op == OP_MERGE),
            "closure factory must merge captured `raw` into returned `read` closure var"
        );

        // 4. Ruby: `unless %w[ls cat].include?(x); halt 400; end`, `.each { |tok| ... }`,
        //    safe `Nokogiri::XML { |c| c.nonet.nodtdload }`, `JSON.parse(..., create_additions: true)`,
        //    and `Rack::Utils.set_cookie_header!`
        let rb_src = r#"
def ruby_checks(x, items, xml_data, json_data, headers)
    unless %w[ls cat].include?(x)
        halt 400
    end
    Kernel.system(x)
    items.each { |tok| Kernel.system(tok) }
    Nokogiri::XML(xml_data) { |c| c.nonet.nodtdload }
    JSON.parse(json_data, create_additions: true)
    Rack::Utils.set_cookie_header!(headers, "sid", value: "1")
end
"#;
        let rb_lf = parse_and_lower(3, "checks.rb", "ruby", rb_src);
        let rb_fn = rb_lf
            .functions
            .iter()
            .find(|f| f.name == "ruby_checks")
            .expect("ruby_checks");
        assert!(
            rb_fn.insts.iter().any(|i| i.op == OP_CHARSET_GUARD),
            "Ruby `unless %w[ls cat].include?(x)` must emit OP_CHARSET_GUARD; insts = {:?}",
            rb_fn.insts
        );
        assert!(
            !rb_fn.insts.iter().any(|i| i.op == OP_SINK && i.dst == 7),
            "Nokogiri::XML with nonet/nodtdload must NOT emit XXE sink"
        );
        assert!(
            rb_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 6 && i.imm == HAZ_DESER),
            "Ruby JSON.parse(..., create_additions: true) must emit Deser sink"
        );
        assert!(
            rb_lf.direct_findings.iter().any(|f| f.rule_id == 20),
            "Rack::Utils.set_cookie_header! without secure: true must emit rule 20"
        );

        // 5. Rust: tuple destructuring `let (a, b) = pair` + `if let Ok(v) = res`
        let rs_src = r#"
fn unpack(pair: (String, String), res: Result<String, ()>) {
    let (a, b) = pair;
    std::process::Command::new(b);
    if let Ok(v) = res {
        std::process::Command::new(v);
    }
}
"#;
        let rs_lf = parse_and_lower(4, "unpack.rs", "rust", rs_src);
        let rs_fn = rs_lf
            .functions
            .iter()
            .find(|f| f.name == "unpack")
            .expect("unpack");
        let cmd_sinks: Vec<_> = rs_fn
            .insts
            .iter()
            .filter(|i| i.op == OP_SINK && i.dst == 2)
            .collect();
        assert_eq!(cmd_sinks.len(), 2);
        // Both `b` and `v` must receive `OP_COPY` from `pair` / `res`!
        let b_var = cmd_sinks[0].src1;
        let v_var = cmd_sinks[1].src1;
        assert!(
            rs_fn
                .insts
                .iter()
                .any(|i| i.op == OP_COPY && i.dst == b_var),
            "Rust tuple destructuring must bind second var `b`"
        );
        assert!(
            rs_fn
                .insts
                .iter()
                .any(|i| i.op == OP_COPY && i.dst == v_var),
            "Rust `if let Ok(v)` must bind `v` inside then branch"
        );

        // 6. PHP: `foreach (explode(",", $raw) as $t)`
        let php_src = r#"<?php
$raw = $_GET["list"];
foreach (explode(",", $raw) as $t) {
    system($t);
}
?>"#;
        let php_lf = parse_and_lower(5, "loop.php", "php", php_src);
        let php_fn = php_lf
            .functions
            .iter()
            .find(|f| f.name == "<top_level>")
            .expect("PHP <top_level>");
        let t_var = php_fn
            .insts
            .iter()
            .find(|i| i.op == OP_SINK && i.dst == 2)
            .expect("PHP system($t) CMDi sink")
            .src1;
        assert!(
            php_fn
                .insts
                .iter()
                .any(|i| i.op == OP_COPY && i.dst == t_var),
            "PHP foreach (explode(...) as $t) must propagate taint into $t; insts = {:?}",
            php_fn.insts
        );
    }

    #[test]
    fn maple3d_java_ctor_field_try_validator_neg_guard_and_js_xxe() {
        // 1. Java constructor field storage `this.request = request` + anonymous/helper `new Worker().process(request, param)`
        let java_src = r#"
class ReqHolder {
    private HttpServletRequest request;
    public ReqHolder(HttpServletRequest request) {
        this.request = request;
    }
    public String getVal() {
        return this.request.getParameter("k");
    }
}

class Worker {
    public String process(HttpServletRequest req, String param) {
        String encoded = Base64.getEncoder().encodeToString("hello".getBytes());
        String decoded = new String(Base64.getDecoder().decode(encoded));
        String out = decoded.equals("hello") ? param : "safe";
        return out;
    }
}

class Controller {
    public void doGet(HttpServletRequest request, HttpServletResponse response) throws Exception {
        ReqHolder h = new ReqHolder(request);
        String p = h.getVal();
        String bar = new Worker().process(request, p);
        stmt.executeQuery("SELECT * FROM t WHERE a='" + bar + "'");
    }
}
"#;
        let mut files = vec![parse_and_lower(0, "Controller.java", "java", java_src)];
        let linked = link_workspace(&mut files);
        let do_get_id = files[0]
            .functions
            .iter()
            .find(|f| f.name == "doGet")
            .expect("doGet")
            .func_id;
        let ctor_id = files[0]
            .functions
            .iter()
            .find(|f| f.qualified_name == "ReqHolder.ReqHolder")
            .expect("ReqHolder ctor")
            .func_id;
        let get_val_id = files[0]
            .functions
            .iter()
            .find(|f| f.qualified_name == "ReqHolder.getVal")
            .expect("ReqHolder.getVal")
            .func_id;
        let process_id = files[0]
            .functions
            .iter()
            .find(|f| f.qualified_name == "Worker.process")
            .expect("Worker.process")
            .func_id;
        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == do_get_id && e.callee_idx == ctor_id),
            "Expected doGet -> ReqHolder.ReqHolder edge; edges = {:?}",
            linked.summary_edges
        );
        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == do_get_id && e.callee_idx == get_val_id),
            "Expected doGet -> ReqHolder.getVal edge; edges = {:?}",
            linked.summary_edges
        );
        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == do_get_id && e.callee_idx == process_id),
            "Expected doGet -> Worker.process edge; edges = {:?}",
            linked.summary_edges
        );
        let ctor = files[0]
            .functions
            .iter()
            .find(|f| f.qualified_name == "ReqHolder.ReqHolder")
            .expect("ReqHolder ctor");
        assert!(
            ctor.insts.iter().any(|i| i.op == OP_RETURN),
            "Constructor must implicitly return `this` with merged field taint; insts = {:?}",
            ctor.insts
        );

        // 2. Python negative substring guard (`if '../' in bar: return`) & exception-dominating
        //    Pydantic `try ... except ValidationError: return`
        let py_src = r#"
class ItemSchema(BaseModel):
    slug: str = Field(pattern=r"^[a-z0-9_-]+$")

@app.route("/item")
def get_item():
    bar = request.args.get("file")
    if "../" in bar:
        return "bad"
    open(bar)
    slug = request.args.get("slug")
    try:
        ItemSchema(slug=slug)
    except ValidationError:
        return "invalid"
    os.system("echo " + slug)
"#;
        let py_lf = parse_and_lower(1, "item.py", "python", py_src);
        let py_fn = py_lf
            .functions
            .iter()
            .find(|f| f.name == "get_item")
            .expect("get_item");
        let guard_count = py_fn
            .insts
            .iter()
            .filter(|i| i.op == OP_CHARSET_GUARD)
            .count();
        assert!(
            guard_count >= 2,
            "Expected OP_CHARSET_GUARD for both `if '../' in bar: return` and Pydantic try/except; got {guard_count}, insts = {:?}",
            py_fn.insts
        );

        // 3. Go `strings.ContainsAny(x, "\\ \t\r\n")` negative guard
        let go_src = r#"
package main
import "strings"
func check(x string) string {
    if strings.ContainsAny(x, "\\ \t\r\n") {
        return ""
    }
    return x
}
"#;
        let go_lf = parse_and_lower(2, "check.go", "go", go_src);
        let go_fn = go_lf
            .functions
            .iter()
            .find(|f| f.name == "check")
            .expect("check");
        assert!(
            go_fn.insts.iter().any(|i| i.op == OP_CHARSET_GUARD),
            "Go strings.ContainsAny negative guard must emit OP_CHARSET_GUARD; insts = {:?}",
            go_fn.insts
        );

        // 4. JS `parseXmlString(data, { noent: true })` XXE sink
        let js_src = r#"
function parseBody(req) {
    const xml = req.body.xml;
    return libxmljs.parseXmlString(xml, { noent: true });
}
"#;
        let js_lf = parse_and_lower(3, "xml.js", "javascript", js_src);
        let js_fn = js_lf
            .functions
            .iter()
            .find(|f| f.name == "parseBody")
            .expect("parseBody");
        assert!(
            js_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 7 && i.imm == maple_abi::HAZ_XXE),
            "JS parseXmlString(xml, {{ noent: true }}) must emit XXE sink; insts = {:?}",
            js_fn.insts
        );
    }

    fn solve_linked_workspace(
        files: &mut [LoweredFile],
    ) -> (LinkedWorkspace, Vec<(u32, maple_abi::MapleHit)>) {
        let linked = link_workspace(files);
        let mut summaries = vec![maple_abi::MapleFuncSummary::default(); linked.total_functions];
        let mut scratch = maple_runtime::SolverScratch::new();

        // Pass 1: bottom-up summary extraction
        for &gid in &linked.topo_order {
            let (fidx, lidx) = linked.func_locations[gid];
            let func = &files[fidx].functions[lidx];
            let mut sum = maple_abi::MapleFuncSummary {
                num_params: func.num_params,
                ..Default::default()
            };
            let _ = maple_runtime::solve_cfg_summary_only_with_masks(
                &func.blocks,
                &func.insts,
                func.num_vars as usize,
                &summaries,
                &func.charset_masks,
                0,
                &mut scratch,
                Some(&mut sum),
            );
            summaries[gid] = sum;
        }

        // Pass 2: Kleene inter-procedural summary composition
        maple_runtime::compose_summaries(&linked.summary_edges, &mut summaries)
            .expect("compose_summaries succeeded");

        // Pass 3: full hit collection
        let mut hits = Vec::new();
        for &gid in &linked.topo_order {
            let (fidx, lidx) = linked.func_locations[gid];
            let func = &files[fidx].functions[lidx];
            let _ = maple_runtime::solve_cfg_with_masks(
                &func.blocks,
                &func.insts,
                func.num_vars as usize,
                &summaries,
                &func.charset_masks,
                0,
                &mut scratch,
                None,
            );
            for &h in scratch.hits() {
                hits.push((gid as u32, h));
            }
        }
        (linked, hits)
    }

    #[test]
    fn mnet_loads_embedded_model_and_infers_unseen_apis_via_assembly() {
        let model = mnet::loaded_model().expect("embedded api_role_v2.mnet must parse cleanly");
        assert_eq!(model.input_dim, maple_abi::MAPLE_MNET_INPUT_DIM);
        assert_eq!(
            model.w1.len(),
            (maple_abi::MAPLE_MNET_INPUT_DIM * maple_abi::MAPLE_MNET_HIDDEN_DIM) as usize
        );
        assert_eq!(
            model.w2.len(),
            (maple_abi::MAPLE_MNET_NUM_CLASSES * maple_abi::MAPLE_MNET_HIDDEN_DIM) as usize
        );
        assert_eq!(model.b2.len(), maple_abi::MAPLE_MNET_NUM_CLASSES as usize);

        // Verify exact identifier splitting matches Python trainer (`HTTPServer`, `getUserById`)
        assert_eq!(
            mnet::split_ident("getUserById"),
            vec!["get", "user", "by", "id"]
        );
        assert_eq!(mnet::split_ident("HTTPServer"), vec!["http", "server"]);

        // Positive unseen synthetic APIs via real NEON/SSE2 `maple_runtime::infer_int8`
        let sqli_input = CallFeatureInput {
            callee_name: "exec_raw_sql",
            receiver_raw: "acme_db",
            receiver_type: "AcmeDatabase",
            arg_count: 1,
            lang: "python",
            has_sql_tpl: true,
            ..Default::default()
        };
        assert_eq!(
            extract_callsite_features(&sqli_input),
            vec![
                62, 116, 124, 129, 164, 186, 206, 251, 264, 297, 309, 325, 365, 380, 429, 508
            ],
            "Rust feature hashing must match tools/train_mnet.py bit-for-bit"
        );
        let sqli_logits = mnet::infer_raw_logits(&sqli_input)
            .expect("embedded MNET0002 model must produce 24-class logits via maple_infer_int8");
        let (top_cls, &top_val) = sqli_logits
            .iter()
            .enumerate()
            .max_by_key(|&(_, &v)| v)
            .expect("non-empty logits");
        assert_eq!(
            top_cls, 3,
            "acme_db.exec_raw_sql top logit must be MNET_CLS_SINK_SQLI (3); logits = {sqli_logits:?}"
        );
        assert!(
            top_val >= 5000,
            "acme_db.exec_raw_sql must score with high margin; top_val = {top_val}"
        );
        let sqli = infer_unseen_api(&sqli_input);
        assert_eq!(
            sqli,
            Some(InferredApiRole::Sink {
                rule_id: 1,
                hazard_mask: HAZ_SQLI,
                secondary_lang: Some("sql"),
            }),
            "acme_db.exec_raw_sql must classify as SINK_SQLI; got {sqli:?}"
        );

        let cmdi = infer_unseen_api(&CallFeatureInput {
            callee_name: "spawn_shell_cmd",
            receiver_raw: "org_proc",
            receiver_type: "OrgProcess",
            arg_count: 1,
            lang: "python",
            has_bash_tpl: true,
            ..Default::default()
        });
        assert_eq!(
            cmdi,
            Some(InferredApiRole::Sink {
                rule_id: 2,
                hazard_mask: HAZ_CMDI,
                secondary_lang: Some("bash"),
            }),
            "org_proc.spawn_shell_cmd must classify as SINK_CMDI; got {cmdi:?}"
        );

        let path = infer_unseen_api(&CallFeatureInput {
            callee_name: "read_local_file",
            receiver_raw: "corp_fs",
            receiver_type: "CorpFileSystem",
            arg_count: 1,
            lang: "python",
            ..Default::default()
        });
        assert_eq!(
            path,
            Some(InferredApiRole::Sink {
                rule_id: 4,
                hazard_mask: HAZ_PATH,
                secondary_lang: None,
            }),
            "corp_fs.read_local_file must classify as SINK_PATH; got {path:?}"
        );

        let ssrf = infer_unseen_api(&CallFeatureInput {
            callee_name: "fetch_remote_url",
            receiver_raw: "ext_http",
            receiver_type: "OutboundHttpClient",
            arg_count: 1,
            lang: "python",
            has_url_arg: true,
            ..Default::default()
        });
        assert_eq!(
            ssrf,
            Some(InferredApiRole::Sink {
                rule_id: 5,
                hazard_mask: HAZ_SSRF,
                secondary_lang: None,
            }),
            "ext_http.fetch_remote_url must classify as SINK_SSRF; got {ssrf:?}"
        );

        // Hard negatives must return `None` (no hallucinated sinks/sources!)
        for (recv, rtype, callee, lang) in [
            ("db", "Database", "prepare_statement", "java"),
            ("math", "Math", "abs", "python"),
            ("list", "ArrayList", "get", "java"),
        ] {
            let neg = infer_unseen_api(&CallFeatureInput {
                callee_name: callee,
                receiver_raw: recv,
                receiver_type: rtype,
                arg_count: 1,
                lang,
                ..Default::default()
            });
            assert_eq!(
                neg, None,
                "Hard negative {recv}.{callee} must return None; got {neg:?}"
            );
        }

        // End-to-end lowering: unseen external API gets speculative `OP_SINK` + `SinkTemplate`,
        // AND if a workspace function defines it, `link_workspace` neutralizes the speculative sink!
        let ext_src = r#"
@app.get("/search")
def search(q):
    acme_db.exec_raw_sql("SELECT * FROM items WHERE name = '" + q + "'")
"#;
        let lf = parse_and_lower(0, "search.py", "python", ext_src);
        let f = lf
            .functions
            .iter()
            .find(|f| f.name == "search")
            .expect("search");
        assert!(
            f.insts
                .iter()
                .any(|i| i.op == OP_SINK && i.dst == 1 && i.imm == HAZ_SQLI),
            "Unseen acme_db.exec_raw_sql must emit speculative SQLi sink; insts = {:?}",
            f.insts
        );
        assert!(
            f.sink_templates.iter().any(|t| t.secondary_lang == "sql"),
            "Unseen SQLi sink must capture secondary SQL template"
        );

        // If `exec_raw_sql` IS defined locally in the workspace, linker neutralizes speculative MNET sink!
        let internal_src = r#"
def exec_raw_sql(s):
    return len(s)

@app.get("/safe")
def safe_handler(q):
    exec_raw_sql(q)
"#;
        let mut files = vec![parse_and_lower(1, "internal.py", "python", internal_src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);
        let safe_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "safe_handler")
            .expect("safe_handler");
        assert!(
            !safe_fn.insts.iter().any(|i| i.op == OP_SINK),
            "Speculative MNET OP_SINK must be neutralized to OP_NOP when callee resolves in workspace; insts = {:?}",
            safe_fn.insts
        );
        assert!(
            hits.is_empty(),
            "Safe workspace callee must produce zero hits; hits = {hits:?}"
        );
    }

    #[test]
    fn mnet_v2_infers_unseen_framework_sanitizers_and_emits_charset_intersect() {
        // 1. Direct MNET0002 assembly inference across protective roles (SAN_*, SAFE_DESER_XML, GUARD_PRED)
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "sanitize",
                receiver_raw: "DOMPurify",
                arg_count: 1,
                lang: "javascript",
                ..Default::default()
            }),
            Some(InferredApiRole::Sanitize {
                clear_hazards: HAZ_XSS,
                charset: MapleCharSet128::after_html_escape(),
            }),
            "DOMPurify.sanitize must classify as SAN_HTML"
        );
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "Sanitize",
                receiver_raw: "bluemonday",
                arg_count: 1,
                lang: "go",
                ..Default::default()
            }),
            Some(InferredApiRole::Sanitize {
                clear_hazards: HAZ_XSS,
                charset: MapleCharSet128::after_html_escape(),
            }),
            "bluemonday.Sanitize must classify as SAN_HTML"
        );
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "PQescapeLiteral",
                receiver_raw: "",
                arg_count: 2,
                lang: "c",
                ..Default::default()
            }),
            Some(InferredApiRole::Sanitize {
                clear_hazards: HAZ_SQLI,
                charset: MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"'\\")),
            }),
            "PQescapeLiteral must classify as SAN_SQL"
        );
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "secure_filename",
                receiver_raw: "",
                arg_count: 1,
                lang: "python",
                ..Default::default()
            }),
            Some(InferredApiRole::Sanitize {
                clear_hazards: HAZ_PATH,
                charset: MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_-")),
            }),
            "secure_filename must classify as SAN_PATH"
        );
        assert!(
            matches!(
                infer_unseen_api(&CallFeatureInput {
                    callee_name: "clean",
                    receiver_raw: "bleach",
                    arg_count: 1,
                    lang: "python",
                    has_html_tpl: true,
                    ..Default::default()
                }),
                Some(InferredApiRole::Sanitize { .. })
            ),
            "bleach.clean(html) must classify as Sanitize"
        );
        assert!(
            matches!(
                infer_unseen_api(&CallFeatureInput {
                    callee_name: "clean",
                    receiver_raw: "ammonia",
                    arg_count: 1,
                    lang: "rust",
                    has_html_tpl: true,
                    ..Default::default()
                }),
                Some(InferredApiRole::Sanitize { .. })
            ),
            "ammonia::clean(html) must classify as Sanitize"
        );
        assert_eq!(
            infer_unseen_api(&CallFeatureInput {
                callee_name: "safe_load",
                receiver_raw: "yaml",
                arg_count: 1,
                lang: "python",
                ..Default::default()
            }),
            Some(InferredApiRole::SafeDeserXml),
            "yaml.safe_load must classify as SafeDeserXml"
        );
        for guard_fn in [
            "is_safe_redirect_url",
            "verify_allowed_host",
            "is_allowed_origin",
        ] {
            assert_eq!(
                infer_unseen_api(&CallFeatureInput {
                    callee_name: guard_fn,
                    arg_count: 1,
                    lang: "python",
                    is_in_condition: true,
                    ..Default::default()
                }),
                Some(InferredApiRole::GuardPredicate),
                "{guard_fn} must classify as GuardPredicate"
            );
        }

        // Hard negatives must return `None`
        for (recv, rtype, callee, lang) in [
            ("db", "Database", "prepare_statement", "java"),
            ("math", "Math", "abs", "python"),
            ("list", "ArrayList", "get", "java"),
        ] {
            assert_eq!(
                infer_unseen_api(&CallFeatureInput {
                    callee_name: callee,
                    receiver_raw: recv,
                    receiver_type: rtype,
                    arg_count: 1,
                    lang,
                    ..Default::default()
                }),
                None,
                "Hard negative {recv}.{callee} must return None"
            );
        }

        // 2. End-to-end lowering + assembly VM: unseen Go `bluemonday.Sanitize` emits
        //    `OP_SANITIZE(HAZ_XSS)` + `OP_CHARSET_INTERSECT(after_html_escape())` and eliminates XSS!
        let go_src = r#"
package main
import "net/http"
func renderBio(w http.ResponseWriter, r *http.Request) {
    bio := r.FormValue("bio")
    safe := bluemonday.Sanitize(bio)
    w.Write([]byte(safe))
}
"#;
        let mut go_files = vec![parse_and_lower(0, "bio.go", "go", go_src)];
        let go_fn = &go_files[0].functions[0];
        assert!(
            go_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && i.imm == HAZ_XSS),
            "bluemonday.Sanitize must emit OP_SANITIZE(HAZ_XSS); insts = {:?}",
            go_fn.insts
        );
        assert!(
            go_fn.insts.iter().any(|i| i.op == OP_CHARSET_INTERSECT),
            "bluemonday.Sanitize must emit OP_CHARSET_INTERSECT; insts = {:?}",
            go_fn.insts
        );
        assert!(
            go_fn
                .charset_masks
                .contains(&MapleCharSet128::after_html_escape()),
            "bluemonday.Sanitize must intern after_html_escape() mask"
        );
        let (_linked, go_hits) = solve_linked_workspace(&mut go_files);
        assert!(
            go_hits.is_empty(),
            "bluemonday.Sanitize must neutralize XSS taint in assembly solver; hits = {go_hits:?}"
        );

        // 3. End-to-end lowering: C `PQescapeLiteral` emits `OP_SANITIZE(HAZ_SQLI)` + `OP_CHARSET_INTERSECT`
        let c_src = r#"
void lookup_user(PGconn *conn, char *name) {
    char *esc = PQescapeLiteral(conn, name, 32);
    db_exec_raw(esc);
}
"#;
        let c_lf = parse_and_lower(1, "pg.c", "c", c_src);
        let c_fn = c_lf
            .functions
            .iter()
            .find(|f| f.name == "lookup_user")
            .expect("lookup_user");
        assert!(
            c_fn.insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && i.imm == HAZ_SQLI),
            "PQescapeLiteral must emit OP_SANITIZE(HAZ_SQLI); insts = {:?}",
            c_fn.insts
        );
        assert!(
            c_fn.insts.iter().any(|i| i.op == OP_CHARSET_INTERSECT),
            "PQescapeLiteral must emit OP_CHARSET_INTERSECT; insts = {:?}",
            c_fn.insts
        );

        // 4. End-to-end lowering: `bleach.clean`, `DOMPurify.sanitize`, `ammonia::clean`,
        //    `secure_filename`, `yaml.safe_load`, and unseen `GuardPredicate`
        let py_src = r#"
@app.get("/page")
def render_page(raw_html, fname, cfg_yaml, target):
    cleaned = bleach.clean(raw_html)
    safe_name = secure_filename(fname)
    cfg = yaml.safe_load(cfg_yaml)
    if is_allowed_origin(target):
        return redirect(target)
    return cleaned
"#;
        let mut py_files = vec![parse_and_lower(2, "page.py", "python", py_src)];
        let py_fn = py_files[0]
            .functions
            .iter()
            .find(|f| f.name == "render_page")
            .expect("render_page");
        assert!(
            py_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && i.imm == HAZ_XSS),
            "bleach.clean must emit OP_SANITIZE(HAZ_XSS)"
        );
        assert!(
            py_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && i.imm == HAZ_PATH),
            "secure_filename must emit OP_SANITIZE(HAZ_PATH)"
        );
        assert!(
            py_fn
                .insts
                .iter()
                .filter(|i| i.op == OP_CHARSET_INTERSECT)
                .count()
                >= 2,
            "bleach.clean and secure_filename must both emit OP_CHARSET_INTERSECT; insts = {:?}",
            py_fn.insts
        );
        assert!(
            py_fn
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_SET && i.imm == TS_DESER_SAFE),
            "yaml.safe_load must emit OP_TYPESTATE(TS_OP_SET, TS_DESER_SAFE); insts = {:?}",
            py_fn.insts
        );
        assert!(
            py_fn.insts.iter().any(|i| i.op == OP_GUARD_SANITIZE),
            "Unseen guard predicate is_allowed_origin must emit OP_GUARD_SANITIZE; insts = {:?}",
            py_fn.insts
        );
        assert!(
            py_fn.insts.iter().any(|i| i.op == OP_CHARSET_GUARD),
            "Unseen guard predicate is_allowed_origin must emit OP_CHARSET_GUARD; insts = {:?}",
            py_fn.insts
        );
        let (_linked, py_hits) = solve_linked_workspace(&mut py_files);
        assert!(
            py_hits.is_empty(),
            "Validated redirect + yaml.safe_load + sanitizers must produce zero hits; hits = {py_hits:?}"
        );

        let js_lf = parse_and_lower(
            3,
            "view.js",
            "javascript",
            "function render(u) { return DOMPurify.sanitize(u); }\n",
        );
        let js_fn = js_lf
            .functions
            .iter()
            .find(|f| f.name == "render")
            .expect("render");
        assert!(
            js_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && i.imm == HAZ_XSS)
                && js_fn.insts.iter().any(|i| i.op == OP_CHARSET_INTERSECT),
            "DOMPurify.sanitize must emit OP_SANITIZE + OP_CHARSET_INTERSECT"
        );

        let rs_lf = parse_and_lower(
            4,
            "html.rs",
            "rust",
            "fn render(u: &str) -> String { ammonia::clean(u) }\n",
        );
        let rs_fn = rs_lf
            .functions
            .iter()
            .find(|f| f.name == "render")
            .expect("render");
        assert!(
            rs_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SANITIZE && i.imm == HAZ_XSS)
                && rs_fn.insts.iter().any(|i| i.op == OP_CHARSET_INTERSECT),
            "ammonia::clean must emit OP_SANITIZE + OP_CHARSET_INTERSECT"
        );

        // 5. Linker soundness: if a workspace defines a fake local `Sanitize(x)` that is a no-op,
        //    `link_workspace` neutralizes speculative MNET `OP_SANITIZE` + `OP_CHARSET_INTERSECT`!
        let fake_san_go = r#"
package main
import "net/http"
func Sanitize(s string) string {
    return s
}
func badRender(w http.ResponseWriter, r *http.Request) {
    bio := r.FormValue("bio")
    out := Sanitize(bio)
    w.Write([]byte(out))
}
"#;
        let mut fake_files = vec![parse_and_lower(5, "fake.go", "go", fake_san_go)];
        let (_linked, fake_hits) = solve_linked_workspace(&mut fake_files);
        let bad_fn = fake_files[0]
            .functions
            .iter()
            .find(|f| f.name == "badRender")
            .expect("badRender");
        assert!(
            !bad_fn
                .insts
                .iter()
                .any(|i| i.op == OP_SANITIZE || i.op == OP_CHARSET_INTERSECT),
            "Speculative MNET OP_SANITIZE/OP_CHARSET_INTERSECT must be neutralized when callee resolves in workspace; insts = {:?}",
            bad_fn.insts
        );
        assert!(
            fake_hits.iter().any(|(gid, h)| {
                *gid == bad_fn.func_id && h.rule_id == 3 && (h.taint_mask & HAZ_XSS) != 0
            }),
            "Local no-op Sanitize(bio) must STILL fire XSS hit; hits = {fake_hits:?}"
        );
    }

    #[test]
    fn heap_constructor_field_wrapper_propagates_taint_across_files() {
        let wrapper_src = r#"
package com.example.web;
import javax.servlet.http.HttpServletRequest;

public class Wrapper {
    private HttpServletRequest req;
    public Wrapper(HttpServletRequest req) {
        this.req = req;
    }
    public String getParam(String k) {
        return this.req.getParameter(k);
    }
}
"#;
        let handler_src = r#"
package com.example.web;
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
import java.sql.Statement;

public class Handler {
    public void doGet(HttpServletRequest request, HttpServletResponse response) throws Exception {
        var w = new Wrapper(request);
        String val = w.getParam("k");
        Statement stmt = conn.createStatement();
        stmt.executeQuery("SELECT * FROM accounts WHERE id = '" + val + "'");
    }
}
"#;
        let mut files = vec![
            parse_and_lower(0, "com/example/web/Wrapper.java", "java", wrapper_src),
            parse_and_lower(1, "com/example/web/Handler.java", "java", handler_src),
        ];

        assert!(
            files[0]
                .class_fields
                .get(&("Wrapper".to_string(), "req".to_string()))
                .is_some_and(|ff| ff.from_ctor_param == Some(0)),
            "Wrapper constructor must record class_fields[('Wrapper', 'req')]; got {:?}",
            files[0].class_fields
        );

        let (linked, hits) = solve_linked_workspace(&mut files);
        let do_get = files[1]
            .functions
            .iter()
            .find(|f| f.name == "doGet")
            .expect("doGet");
        let get_param = files[0]
            .functions
            .iter()
            .find(|f| f.qualified_name == "Wrapper.getParam")
            .expect("Wrapper.getParam");

        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == do_get.func_id && e.callee_idx == get_param.func_id),
            "w.getParam(\"k\") must link across files to Wrapper.getParam; edges = {:?}",
            linked.summary_edges
        );
        assert!(
            hits.iter().any(|(gid, h)| {
                *gid == do_get.func_id
                    && h.rule_id == 1
                    && (h.taint_mask & BIT_HTTP_PARAM) != 0
                    && (h.taint_mask & HAZ_SQLI) != 0
            }),
            "Cross-file Wrapper(request) + w.getParam(\"k\") must propagate HTTP taint into SQLi hit; hits = {hits:?}"
        );
    }

    #[test]
    fn interface_cha_dispatch_and_factory_linking() {
        let iface_src = r#"
package com.example.svc;

public interface Service {
    void process(String x);
}
"#;
        let impl_src = r#"
package com.example.svc;

public class Impl implements Service {
    public void process(String x) {
        stmt.executeQuery("SELECT * FROM items WHERE name = '" + x + "'");
    }
}
"#;
        let factory_src = r#"
package com.example.svc;

public class Factory {
    public static Service create() {
        return new Impl();
    }
}
"#;
        let caller_src = r#"
package com.example.svc;
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;

public class Controller {
    class InnerRunner {
        public String wrap(String s) {
            return s;
        }
    }

    public void doGet(HttpServletRequest request, HttpServletResponse response) {
        String x = request.getParameter("q");
        String y = new InnerRunner().wrap(x);
        Service svc = Factory.create();
        svc.process(y);
    }
}
"#;
        let mut files = vec![
            parse_and_lower(0, "com/example/svc/Service.java", "java", iface_src),
            parse_and_lower(1, "com/example/svc/Impl.java", "java", impl_src),
            parse_and_lower(2, "com/example/svc/Factory.java", "java", factory_src),
            parse_and_lower(3, "com/example/svc/Controller.java", "java", caller_src),
        ];

        assert!(
            files[1].hierarchies.contains(&TypeHierarchy {
                child: "Impl".to_string(),
                parent: "Service".to_string(),
            }),
            "Impl implements Service hierarchy must be extracted; got {:?}",
            files[1].hierarchies
        );
        let create_fn = files[2]
            .functions
            .iter()
            .find(|f| f.name == "create")
            .expect("Factory.create");
        assert!(
            create_fn.factory_returns.contains(&"Impl".to_string()),
            "Factory.create must record factory_returns=['Impl']; got {:?}",
            create_fn.factory_returns
        );

        let (linked, hits) = solve_linked_workspace(&mut files);
        let do_get = files[3]
            .functions
            .iter()
            .find(|f| f.name == "doGet")
            .expect("doGet");
        let impl_process = files[1]
            .functions
            .iter()
            .find(|f| f.qualified_name == "Impl.process")
            .expect("Impl.process");
        let inner_wrap = files[3]
            .functions
            .iter()
            .find(|f| f.qualified_name == "InnerRunner.wrap")
            .expect("InnerRunner.wrap");

        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == do_get.func_id && e.callee_idx == inner_wrap.func_id),
            "new InnerRunner().wrap(x) must resolve to InnerRunner.wrap; edges = {:?}",
            linked.summary_edges
        );
        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == do_get.func_id && e.callee_idx == impl_process.func_id),
            "svc.process(y) must CHA-dispatch via Factory.create() to Impl.process; edges = {:?}",
            linked.summary_edges
        );
        assert!(
            hits.iter().any(|(gid, h)| {
                *gid == do_get.func_id && h.rule_id == 1 && (h.taint_mask & HAZ_SQLI) != 0
            }),
            "CHA-dispatched svc.process(y) must fire SQLi hit in assembly solver; hits = {hits:?}"
        );
    }

    #[test]
    fn closure_factory_and_higher_order_callback_taint() {
        let py_src = r#"
import json
import os

def make_reader(raw):
    def read():
        return raw
    return read

def revive(obj):
    os.system(obj)
    return obj

@app.get("/closure")
def handle_closure(x):
    direct = make_reader(x)()
    cursor.execute("SELECT * FROM t WHERE k='" + direct + "'")

@app.get("/callback")
def handle_callback(payload):
    json.JSONDecoder(object_hook=revive).decode(payload)
"#;
        let mut files = vec![parse_and_lower(0, "closures.py", "python", py_src)];
        let (linked, hits) = solve_linked_workspace(&mut files);

        let closure_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "handle_closure")
            .expect("handle_closure");
        let callback_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "handle_callback")
            .expect("handle_callback");
        let revive_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "revive")
            .expect("revive");

        assert!(
            hits.iter().any(|(gid, h)| {
                *gid == closure_fn.func_id && h.rule_id == 1 && (h.taint_mask & HAZ_SQLI) != 0
            }),
            "make_reader(x)() closure factory must propagate taint into SQLi; hits = {hits:?}"
        );
        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == callback_fn.func_id && e.callee_idx == revive_fn.func_id),
            "JSONDecoder(object_hook=revive).decode(payload) must wire callback edge to revive; edges = {:?}",
            linked.summary_edges
        );
        assert!(
            hits.iter().any(|(gid, h)| {
                *gid == callback_fn.func_id
                    && h.rule_id == 2
                    && (h.taint_mask & BIT_HTTP_PARAM) != 0
                    && (h.taint_mask & HAZ_CMDI) != 0
            }),
            "JSONDecoder(object_hook=revive).decode(payload) must propagate taint into revive's CMDi sink; hits = {hits:?}"
        );
    }

    #[test]
    fn c_snprintf_and_go_fprintf_outparam_taint_and_template() {
        // 1. C `snprintf(buf, sizeof(buf), "SELECT * FROM t WHERE k='%s'", key)` -> unknown C wrapper
        let c_src = r#"
void run_lookup(char *key) {
    char buf[256];
    snprintf(buf, sizeof(buf), "SELECT * FROM t WHERE k='%s'", key);
    acme_sql_exec(buf);
}
"#;
        let c_lf = parse_and_lower(0, "lookup.c", "c", c_src);
        let c_fn = c_lf
            .functions
            .iter()
            .find(|f| f.name == "run_lookup")
            .expect("run_lookup");

        assert!(
            c_fn.insts.iter().any(|i| i.op == OP_MERGE),
            "C snprintf must propagate format/value arg taint into buf via OP_MERGE; insts = {:?}",
            c_fn.insts
        );
        assert!(
            c_fn.sink_templates.iter().any(|t| {
                t.secondary_lang == "sql"
                    && t.template.contains("SELECT * FROM t WHERE k='")
                    && t.template.contains(TAINT_SENTINEL)
            }),
            "C snprintf must reconstruct SQL template in buf for downstream sink; templates = {:?}",
            c_fn.sink_templates
        );

        // 2. Go `fmt.Fprintf(&buf, "SELECT * FROM users WHERE name='%s'", name)` + `db.Query(buf.String())`
        let go_src = r#"
package main

import (
    "bytes"
    "fmt"
    "net/http"
)

func searchHandler(w http.ResponseWriter, r *http.Request) {
    name := r.URL.Query().Get("name")
    var buf bytes.Buffer
    fmt.Fprintf(&buf, "SELECT * FROM users WHERE name='%s'", name)
    db.Query(buf.String())
}
"#;
        let mut go_files = vec![parse_and_lower(1, "handler.go", "go", go_src)];
        let (_linked, go_hits) = solve_linked_workspace(&mut go_files);
        let go_fn = go_files[0]
            .functions
            .iter()
            .find(|f| f.name == "searchHandler")
            .expect("searchHandler");

        assert!(
            go_fn.sink_templates.iter().any(|t| {
                t.secondary_lang == "sql"
                    && t.template.contains("SELECT * FROM users WHERE name='")
                    && t.template.contains(TAINT_SENTINEL)
            }),
            "Go fmt.Fprintf(&buf, ...) must reconstruct SQL template through buf.String(); templates = {:?}",
            go_fn.sink_templates
        );
        assert!(
            go_hits.iter().any(|(gid, h)| {
                *gid == go_fn.func_id
                    && h.rule_id == 1
                    && (h.taint_mask & BIT_HTTP_PARAM) != 0
                    && (h.taint_mask & HAZ_SQLI) != 0
            }),
            "Go fmt.Fprintf(&buf, ...) must propagate HTTP taint through buf.String() into SQLi hit; hits = {go_hits:?}"
        );
    }
}
