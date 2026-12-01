//! Direct polyglot Ironoak CST -> Maple Micro-IR (`MapleBlock[]` + `MapleInst[]`) lowerer
//! and zero-build cross-file call-graph linker.

#![forbid(unsafe_code)]

pub mod catalog;
pub mod linker;
pub mod lower;

pub use catalog::{RuleInfo, SinkSpec, all_sast_rules, rule_by_id};
pub use linker::{LinkedWorkspace, link_workspace};
pub use lower::{
    DirectFinding, FileImport, LoweredFile, LoweredFunction, PendingCallSite, SinkTemplate,
    TAINT_SENTINEL, lower_file,
};

#[cfg(test)]
mod tests {
    use ironoak::{Language, Parser};
    use maple_abi::{
        ALL_INJECTION_HAZ, ALL_SOURCE_BITS, BIN_GT, BIN_MUL, BIN_SUB, BIT_HTTP_PARAM, HAZ_CMDI,
        HAZ_PATH, HAZ_SQLI, HAZ_SSRF, HAZ_XSS, MAPLE_NO_BLOCK, OP_BRANCH_CONST, OP_CALL_SUMMARY,
        OP_CONST_BINOP, OP_COPY, OP_GUARD_SANITIZE, OP_LOAD_KEY, OP_RETURN, OP_SANITIZE, OP_SINK,
        OP_SOURCE, OP_STORE_FIELD_SUMMARY, OP_STORE_KEY, fnv1a_56, pack_const_int, param_tag_bit,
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
        assert_eq!(rules.len(), 21);
        for id in 1..=21 {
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
}
