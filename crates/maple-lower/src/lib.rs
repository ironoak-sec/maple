//! Direct polyglot Ironoak CST -> Maple Micro-IR (`MapleBlock[]` + `MapleInst[]`) lowerer
//! and zero-build cross-file call-graph linker.

#![forbid(unsafe_code)]

pub mod catalog;
pub mod charset;
pub mod linker;
pub mod lower;
pub mod mnet;
pub mod repo_context;
pub mod value_graph;

pub use catalog::{RuleInfo, SinkSpec, all_sast_rules, rule_by_id};
pub use charset::{
    charset_for_builtin_sanitizer, charset_for_removed_substring, compile_regex_charset,
};
pub use linker::{LinkedWorkspace, link_workspace};
pub use lower::{
    DirectFinding, FieldFlow, FileImport, LoweredFile, LoweredFunction, PendingCallSite,
    TypeHierarchy, lower_file, lower_file_with_properties,
};
pub use mnet::{
    CallFeatureInput, ConfigSecretFeatures, GraphContextFeatures, InferredApiRole,
    InferredConfigRole, InferredGraphRole, LoadedMnet, extract_callsite_and_graph_features,
    extract_callsite_features, extract_config_secret_features, infer_config_secret_logits,
    infer_config_secret_with_model, infer_dynamic_logits, infer_graph_role_with_model,
    infer_unseen_api, loaded_config_secret_model, loaded_v3_model, parse_mnet_dynamic_bytes,
    shannon_entropy,
};
pub use repo_context::{
    MacroGraphInfo, RepoConfigDistribution, RepoGraphContext, analyze_repo_graph_context,
};
pub use value_graph::{
    CalleeBoundaryEval, MAX_TEMPLATE_CONST_BYTES, MAX_TEMPLATE_HOLES, MAX_TEMPLATE_PARTS,
    SymbolicTemplate, TemplateHole, WorkspaceFuncs, eval_call_boundary_sinks, eval_symbolic_string,
};

#[cfg(test)]
mod tests {
    use ironoak::{Language, Parser};
    use maple_abi::{
        ALL_INJECTION_HAZ, ALL_SOURCE_BITS, BIN_EQ, BIN_GT, BIN_MUL, BIN_SUB, BIT_HTTP_BODY,
        BIT_HTTP_PARAM, HAZ_CMDI, HAZ_DESER, HAZ_LDAPI, HAZ_PATH, HAZ_SQLI, HAZ_SSRF,
        HAZ_TRUSTBOUND, HAZ_XPATHI, HAZ_XSS, MAPLE_NO_BLOCK, MapleCharSet128, OP_BRANCH_CONST,
        OP_CALL_SUMMARY, OP_CHARSET_GUARD, OP_CHARSET_INTERSECT, OP_CONST_BINOP, OP_COPY,
        OP_GUARD_SANITIZE, OP_KILL, OP_LOAD_KEY, OP_MERGE, OP_NOP, OP_RETURN, OP_SANITIZE, OP_SINK,
        OP_SOURCE, OP_STORE_FIELD_SUMMARY, OP_STORE_KEY, OP_TYPESTATE, PARAM_TAG_MASK,
        TS_COOKIE_NO_SECURE, TS_DESER_SAFE, TS_FREED, TS_MAYBE_NULL, TS_OP_CHECK, TS_OP_CLEAR,
        TS_OP_SET, TS_XML_UNSAFE, fnv1a_56, pack_const_int, pack_const_str, param_tag_bit,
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

    fn eval_sink_templates_for(lf: &LoweredFile, fn_name: &str, rule_id: u32) -> Vec<String> {
        let mut files = vec![lf.clone()];
        let _ = link_workspace(&mut files);
        let ws = WorkspaceFuncs::new(&files);
        let func = files[0]
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .expect("function found");
        func.insts
            .iter()
            .enumerate()
            .filter(|(_, i)| i.op == OP_SINK && i.dst as u32 == rule_id)
            .filter_map(|(idx, i)| {
                eval_symbolic_string(&ws, func.func_id, i.src1, idx as u32).map(|s| s.template)
            })
            .collect()
    }

    fn eval_linked_sink_templates(
        files: &[LoweredFile],
        func: &LoweredFunction,
        rule_id: u32,
    ) -> Vec<String> {
        let ws = WorkspaceFuncs::new(files);
        func.insts
            .iter()
            .enumerate()
            .filter(|(_, i)| i.op == OP_SINK && i.dst as u32 == rule_id)
            .filter_map(|(idx, i)| {
                eval_symbolic_string(&ws, func.func_id, i.src1, idx as u32).map(|s| s.template)
            })
            .collect()
    }

    fn eval_call_arg_templates(
        files: &[LoweredFile],
        func: &LoweredFunction,
        callee_substr: &str,
    ) -> Vec<String> {
        let ws = WorkspaceFuncs::new(files);
        let mut out = Vec::new();
        for cs in &func.call_sites {
            if cs.callee_raw.contains(callee_substr) || cs.method_name.contains(callee_substr) {
                for &av in &cs.arg_vars {
                    if let Some(sym) = eval_symbolic_string(&ws, func.func_id, av, cs.inst_idx) {
                        out.push(sym.template);
                    }
                }
            }
        }
        out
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

        let tpls = eval_sink_templates_for(&lf, "get_user", 1);
        assert_eq!(tpls.len(), 1);
        assert!(
            tpls[0].contains("SELECT * FROM users WHERE id = '")
                && tpls[0].contains("__MAPLE_H0__"),
            "unexpected symbolic SQL template: {}",
            tpls[0]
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
        assert_eq!(rules.len(), 38);
        for id in 1..=38 {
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
        let py_tpls = eval_sink_templates_for(&py_lf, "run", 1);
        assert!(
            py_tpls
                .iter()
                .any(|t| t.contains("SELECT * FROM accounts") && t.contains("__MAPLE_H0__")),
            "Python f-string must reconstruct SQL symbolic template via IR; tpls = {py_tpls:?}"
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
        let rs_tpls = eval_sink_templates_for(&rs_lf, "login", 1);
        assert!(
            rs_tpls
                .iter()
                .any(|t| t.contains("SELECT * FROM users WHERE name = '")
                    && t.contains("__MAPLE_H0__")),
            "Rust format! must reconstruct SQL symbolic template via IR; tpls = {rs_tpls:?}"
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
        let ts_tpls = eval_sink_templates_for(&ts_lf, "find", 1);
        assert!(
            ts_tpls
                .iter()
                .any(|t| t.contains("SELECT * FROM t") && t.contains("__MAPLE_H0__")),
            "TypeScript template string must reconstruct SQL symbolic template; tpls = {ts_tpls:?}"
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
        let kt_tpls = eval_sink_templates_for(&kt_lf, "search", 1);
        assert!(
            kt_tpls
                .iter()
                .any(|t| t.contains("SELECT * FROM orders WHERE code = '")
                    && t.contains("__MAPLE_H0__")),
            "Kotlin bare `$customerCode` must reconstruct SQL symbolic template via IR; tpls = {kt_tpls:?}"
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
        let sw_tpls = eval_sink_templates_for(&sw_lf, "handle", 1);
        assert!(
            sw_tpls
                .iter()
                .any(|t| t.contains("SELECT * FROM items") && t.contains("__MAPLE_H0__")),
            "Swift `try await sql.raw(...).all()` must emit SQLi sink + reconstruct symbolic template; insts = {:?}, tpls = {sw_tpls:?}",
            sw_fn.insts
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

        // Fix 10: Unresolved external call with embedded SQL template is reconstructible via
        // `eval_symbolic_string` at its escaping call site, while a resolved workspace call to a
        // safe local helper resolves to `safe_local_helper` and has 0 boundary sinks!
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
        let linked = link_workspace(&mut files);
        assert_eq!(linked.resolved_calls, 1);
        let report_fn = &files[0].functions[0];
        let ext_cs = report_fn
            .call_sites
            .iter()
            .find(|cs| cs.method_name == "run_custom")
            .expect("external_driver.run_custom call site");
        assert!(
            ext_cs.resolved_targets.is_empty(),
            "unresolved external call must stay unresolved"
        );
        let ws = WorkspaceFuncs::new(&files);
        let ext_sym =
            eval_symbolic_string(&ws, report_fn.func_id, ext_cs.arg_vars[0], ext_cs.inst_idx)
                .expect("reconstructed SQL template for external_driver.run_custom");
        assert!(
            ext_sym
                .template
                .contains("SELECT * FROM invoices WHERE user_id = '")
                && ext_sym.template.contains("__MAPLE_H0__"),
            "unexpected external call template: {}",
            ext_sym.template
        );
        let helper_cs = report_fn
            .call_sites
            .iter()
            .find(|cs| cs.method_name == "safe_local_helper")
            .expect("safe_local_helper call site");
        assert!(
            !helper_cs.resolved_targets.is_empty(),
            "safe_local_helper must resolve internally"
        );
        assert!(
            eval_call_boundary_sinks(&ws, report_fn.func_id, helper_cs).is_empty(),
            "safe local helper must produce 0 escaping boundary sinks"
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

        // Multi-byte "../" removal via single-pass replace is bypassable (`....//` -> `../`)
        // and MUST NOT produce a restricted charset!
        assert!(charset_for_removed_substring("../").is_none());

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

        // SOUNDNESS (Red-Team 3): `u.netloc` MUST NOT back-propagate `OP_CHARSET_GUARD` onto the
        // full URL `bar_var` (because `bar` can still carry `/?q=<script>` or `;id`), while
        // `OP_GUARD_SANITIZE` DOES clear `HAZ_SSRF | HAZ_REDIRECT` on `bar_var`!
        assert!(
            !func
                .insts
                .iter()
                .any(|i| i.op == OP_CHARSET_GUARD && i.aux == 1 && i.dst == bar_var),
            "URL host guard MUST NOT back-propagate OP_CHARSET_GUARD onto full URL `bar_var`; insts = {:?}",
            func.insts
        );
        let cg = func
            .insts
            .iter()
            .find(|i| i.op == OP_CHARSET_GUARD && i.aux == 0)
            .expect("OP_CHARSET_GUARD on u.netloc");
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

        // 2. Python negative substring guards:
        //    - `if '../' in bar: return` MUST NOT clear HAZ_PATH (leading `/` or `\` bypasses it!)
        //    - `if '/' in safe_bar or '\\' in safe_bar: return` + Pydantic `try ... except` MUST emit OP_CHARSET_GUARD
        let py_src = r#"
class ItemSchema(BaseModel):
    slug: str = Field(pattern=r"\A[a-z0-9_-]+\z")

@app.route("/item")
def get_item():
    bar = request.args.get("file")
    if "../" in bar:
        return "bad"
    open(bar)
    safe_bar = request.args.get("safe_file")
    if "/" in safe_bar or "\\" in safe_bar:
        return "bad"
    open(safe_bar)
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
            guard_count >= 3,
            "Expected OP_CHARSET_GUARD for `/`, `\\`, and Pydantic try/except (NOT `../`); got {guard_count}, insts = {:?}",
            py_fn.insts
        );
        // End-to-end: `bar` (only guarded by `"../" in bar`) MUST still have an effective
        // Path Traversal (rule 4) hit (unrestricted charset), while `safe_bar` (rejecting both
        // `/` and `\`) is eliminated by charset narrowing and Pydantic `slug` clears CMDi!
        let mut py_files = vec![py_lf];
        let (_py_linked, py_hits) = solve_linked_workspace(&mut py_files);
        let eff_path_hits: Vec<_> = py_hits
            .iter()
            .filter(|(_, h)| {
                let cs = MapleCharSet128 {
                    lo: h.charset_lo,
                    hi: h.charset_hi,
                };
                h.rule_id == 4 && (charset::hazards_cleared_by_charset(cs) & h.sink_mask) == 0
            })
            .collect();
        assert_eq!(
            eff_path_hits.len(),
            1,
            "Only `open(bar)` after weak `'../' in bar` guard must survive charset prover; all hits = {py_hits:?}"
        );
        assert!(
            py_hits.iter().all(|(_, h)| h.rule_id != 2),
            "Pydantic `slug` after try/except must clear CMDi; hits = {py_hits:?}"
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

        let v3_model = loaded_v3_model().expect("embedded api_role_v3.mnet must parse cleanly");
        assert_eq!(v3_model.input_dim, maple_abi::MAPLE_MNET_V3_INPUT_DIM);
        assert_eq!(v3_model.num_classes, maple_abi::MAPLE_MNET_V3_NUM_CLASSES);
        assert_eq!(
            v3_model.w1.len(),
            (maple_abi::MAPLE_MNET_V3_INPUT_DIM * maple_abi::MAPLE_MNET_HIDDEN_DIM) as usize
        );
        assert_eq!(
            v3_model.w2.len(),
            (maple_abi::MAPLE_MNET_V3_NUM_CLASSES * maple_abi::MAPLE_MNET_HIDDEN_DIM) as usize
        );
        assert_eq!(
            v3_model.b2.len(),
            maple_abi::MAPLE_MNET_V3_NUM_CLASSES as usize
        );

        let cfg_model =
            loaded_config_secret_model().expect("embedded config_secret_v3.mnet must parse");
        assert_eq!(cfg_model.input_dim, maple_abi::MAPLE_MNET_CFG_INPUT_DIM);
        assert_eq!(cfg_model.num_classes, maple_abi::MAPLE_MNET_CFG_NUM_CLASSES);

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
        let ext_tpls = eval_sink_templates_for(&lf, "search", 1);
        assert!(
            ext_tpls
                .iter()
                .any(|t| t.contains("SELECT * FROM items WHERE name = '")
                    && t.contains("__MAPLE_H0__")),
            "Unseen SQLi sink must reconstruct symbolic SQL template via IR; tpls = {ext_tpls:?}"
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
        let c_tpls = {
            let mut c_files = vec![c_lf.clone()];
            let _ = link_workspace(&mut c_files);
            let f = c_files[0]
                .functions
                .iter()
                .find(|f| f.name == "run_lookup")
                .expect("run_lookup");
            let mut tpls = eval_linked_sink_templates(&c_files, f, 1);
            if tpls.is_empty() {
                tpls = eval_call_arg_templates(&c_files, f, "acme_sql_exec");
            }
            tpls
        };
        assert!(
            c_tpls
                .iter()
                .any(|t| { t.contains("SELECT * FROM t WHERE k='") && t.contains("__MAPLE_H0__") }),
            "C snprintf must reconstruct SQL symbolic template in buf for downstream sink; templates = {c_tpls:?}"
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

        let go_tpls = eval_linked_sink_templates(&go_files, go_fn, 1);
        assert!(
            go_tpls.iter().any(|t| {
                t.contains("SELECT * FROM users WHERE name='") && t.contains("__MAPLE_H0__")
            }),
            "Go fmt.Fprintf(&buf, ...) must reconstruct SQL symbolic template through buf.String(); templates = {go_tpls:?}"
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

    #[test]
    fn wave2a_java_urldecoder_flowsnapshot_foreach_switch_fallthrough_deep_guard() {
        let java_src = r#"
import javax.servlet.http.*;
import java.net.URL;
import java.net.URLDecoder;
import java.sql.Statement;
import java.util.Set;

public class ServletHandlers {
    public void urlDecodeAndNullFallback(HttpServletRequest req, Statement stmt) throws Exception {
        String param = req.getParameter("q");
        if (param == null) {
            param = "";
        }
        String decoded = URLDecoder.decode(param, "UTF-8");
        String sql = "SELECT * FROM accounts WHERE name = '" + decoded + "'";
        stmt.executeQuery(sql);
    }

    public void enhancedForCookiesAndCleanCookie(HttpServletRequest req, Statement stmt) throws Exception {
        Cookie[] cookies = req.getCookies();
        String tainted = "";
        for (Cookie c : cookies) {
            tainted = c.getValue();
        }
        stmt.executeQuery("SELECT * FROM sessions WHERE sid = '" + tainted + "'");
    }

    public void cleanLocalCookieIsNotSource(Statement stmt) throws Exception {
        Cookie paramCookie = new Cookie("theme", "dark");
        String val = paramCookie.getValue();
        stmt.executeQuery("SELECT * FROM prefs WHERE theme = '" + val + "'");
    }

    public void switchFallthroughAndReceiverSink(HttpServletRequest req, Statement stmt) throws Exception {
        String param = req.getParameter("target");
        char sel = 'C';
        String bar = "";
        switch (sel) {
            case 'A':
                bar = "safe_a";
                break;
            case 'C':
            case 'D':
                bar = param;
                break;
            default:
                bar = "safe_default";
                break;
        }
        stmt.executeQuery("SELECT * FROM items WHERE code = '" + bar + "'");
        new URL(bar).openConnection();
    }

    public void deepNegatedAllowlistGuard(HttpServletRequest req, Statement stmt) throws Exception {
        String data = req.getParameter("env");
        Set<String> allowed = java.util.Set.of("staging", "prod");
        if (!allowed.contains(data)) {
            return;
        }
        stmt.executeQuery("SELECT * FROM deploys WHERE env = '" + data + "'");
    }
}
"#;
        let mut files = vec![parse_and_lower(0, "ServletHandlers.java", "java", java_src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);

        let fn_decode = files[0]
            .functions
            .iter()
            .find(|f| f.name == "urlDecodeAndNullFallback")
            .expect("urlDecodeAndNullFallback");
        let fn_for = files[0]
            .functions
            .iter()
            .find(|f| f.name == "enhancedForCookiesAndCleanCookie")
            .expect("enhancedForCookiesAndCleanCookie");
        let fn_clean_cookie = files[0]
            .functions
            .iter()
            .find(|f| f.name == "cleanLocalCookieIsNotSource")
            .expect("cleanLocalCookieIsNotSource");
        let fn_switch = files[0]
            .functions
            .iter()
            .find(|f| f.name == "switchFallthroughAndReceiverSink")
            .expect("switchFallthroughAndReceiverSink");
        let fn_guard = files[0]
            .functions
            .iter()
            .find(|f| f.name == "deepNegatedAllowlistGuard")
            .expect("deepNegatedAllowlistGuard");

        let decode_tpls = eval_linked_sink_templates(&files, fn_decode, 1);
        assert!(
            decode_tpls.iter().any(|t| {
                t.contains("SELECT * FROM accounts WHERE name = '") && t.contains("__MAPLE_H0__")
            }),
            "if (param == null) param = \"\" must NOT poison symbolic SQL template; templates = {decode_tpls:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == fn_decode.func_id && h.rule_id == 1),
            "URLDecoder.decode must propagate taint to SQLi; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == fn_for.func_id && h.rule_id == 1),
            "Java enhanced-for `for (Cookie c : cookies)` must propagate cookie taint; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(gid, h)| *gid == fn_clean_cookie.func_id && h.rule_id == 1),
            "clean local `new Cookie(\"theme\", \"dark\").getValue()` must NOT fire SQLi; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == fn_switch.func_id && h.rule_id == 1),
            "Java switch fallthrough `case 'C': case 'D': bar = param;` must propagate taint to SQLi; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == fn_switch.func_id && h.rule_id == 5),
            "0-arg receiver sink `new URL(bar).openConnection()` must fire SSRF; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(gid, h)| *gid == fn_guard.func_id && h.rule_id == 1),
            "Java deep guard `!allowed.contains(data)` with `java.util.Set.of(...)` must clear SQLi; hits = {hits:?}"
        );
    }

    #[test]
    fn wave2a_regex_unescaping_demorgan_js_url_go_map_validator_c_guards() {
        // 1. Java non-raw regex escaping + De Morgan `||` early-return
        let java_src = r#"
import javax.servlet.http.*;
import java.sql.Statement;
import java.util.Set;

public class GuardChecks {
    public void regexEscapedHostAndHyphen(HttpServletRequest req, Statement stmt) throws Exception {
        String id = req.getParameter("id");
        if (!id.matches("^[a-zA-Z0-9\\-]+$")) {
            return;
        }
        stmt.executeQuery("SELECT * FROM items WHERE id = '" + id + "'");
    }

    public void deMorganOrEarlyReturn(HttpServletRequest req, Statement stmt) throws Exception {
        String host = req.getParameter("host");
        Set<String> allowed = Set.of("api.prod.internal", "cdn.prod.internal");
        if (!allowed.contains(host) || !host.matches("^(api\\.prod\\.internal)$")) {
            return;
        }
        stmt.executeQuery("SELECT * FROM hosts WHERE name = '" + host + "'");
    }
}
"#;
        let mut java_files = vec![parse_and_lower(0, "GuardChecks.java", "java", java_src)];
        let (_jl, jhits) = solve_linked_workspace(&mut java_files);
        assert!(
            jhits.is_empty(),
            "Non-raw Java regex unescaping and De Morgan `||` early-return must clear SQLi; hits = {jhits:?}"
        );

        // 2. JS `new URL(String(data)).hostname` + De Morgan `||` + safe libxmljs/js-yaml
        let js_src = r#"
const libxmljs = require("libxmljs");
const yaml = require("js-yaml");

function handleUrlAndSafeParsers(req, res) {
    const data = req.query.url;
    const parsed = new URL(String(data));
    if (parsed.protocol !== "https:" || parsed.hostname !== "api.example.com") {
        return res.status(400).end();
    }
    fetch(data);

    const payload = req.body.doc;
    libxmljs.parseXml(payload);
    yaml.load(payload, { schema: yaml.JSON_SCHEMA });
}
"#;
        let mut js_files = vec![parse_and_lower(1, "handlers.js", "javascript", js_src)];
        let (_jsl, jshits) = solve_linked_workspace(&mut js_files);
        assert!(
            jshits.is_empty(),
            "JS `new URL(String(data))` + De Morgan `||` + safe libxmljs/js-yaml must have 0 hits; hits = {jshits:?}"
        );

        // 3. Go map allowlist (`!allowed[x]` and comma-ok `_, ok := allowed[x]`) + `validate.Var` + safe env
        let go_src = r#"
package main

import (
    "database/sql"
    "net/http"
    "os"
)

func safeGoHandlers(w http.ResponseWriter, r *http.Request, db *sql.DB, validate *Validator) {
    name := r.URL.Query().Get("file")
    allowed := map[string]bool{"config.json": true, "readme.md": true}
    if !allowed[name] {
        return
    }
    os.ReadFile(name)

    name2 := r.URL.Query().Get("file2")
    if _, ok := allowed[name2]; !ok {
        return
    }
    os.ReadFile(name2)

    id := r.URL.Query().Get("id")
    if err := validate.Var(id, "alphanum"); err != nil {
        return
    }
    db.Query("SELECT * FROM items WHERE id = '" + id + "'")

    bindDn := os.Getenv("LDAP_BIND_DN")
    db.Query("SELECT * FROM cfg WHERE dn = '" + bindDn + "'")
}
"#;
        let mut go_files = vec![parse_and_lower(2, "safe.go", "go", go_src)];
        let (_gl, ghits) = solve_linked_workspace(&mut go_files);
        assert!(
            ghits.is_empty(),
            "Go map allowlist, comma-ok, validate.Var, and static config os.Getenv must have 0 hits; hits = {ghits:?}"
        );

        // 4. C `strcmp` allowlist, POSIX `regcomp`/`regexec`, safe `libxml2`, and C++ `std::getline(std::cin, s)`
        let c_src = r#"
void safe_c_guards(void) {
    char *q = getenv("QUERY_STRING");
    if (strcmp(q, "status") != 0) {
        return;
    }
    system(q);

    char *arg = getenv("HTTP_X_ARG");
    regex_t re;
    regcomp(&re, "^[a-zA-Z0-9\\-]+$", REG_EXTENDED);
    if (regexec(&re, arg, 0, NULL, 0) != 0) {
        return;
    }
    system(arg);

    char *xml = getenv("QUERY_STRING");
    xmlReadMemory(xml, 100, NULL, NULL, 0);
}
"#;
        let mut c_files = vec![parse_and_lower(3, "guards.c", "c", c_src)];
        let (_cl, chits) = solve_linked_workspace(&mut c_files);
        assert!(
            chits.is_empty(),
            "C strcmp, regcomp/regexec with non-raw unescaping, and safe xmlReadMemory must have 0 hits; hits = {chits:?}"
        );

        let cpp_src = r#"
void read_stdin_cmd() {
    std::string line;
    std::getline(std::cin, line);
    system(line.c_str());
}
"#;
        let mut cpp_files = vec![parse_and_lower(4, "stdin.cpp", "cpp", cpp_src)];
        let (_cppl, cpphits) = solve_linked_workspace(&mut cpp_files);
        assert!(
            cpphits.iter().any(|(_, h)| h.rule_id == 2),
            "C++ std::getline(std::cin, line) must taint line into system(); hits = {cpphits:?}"
        );
    }

    #[test]
    fn wave2a_rust_await_if_match_closure_filter_tuple_headers() {
        let rust_src = r#"
async fn vulnerable_handler(req_param: String, flag: bool, maybe_val: Option<String>) {
    let chosen = if flag {
        req_param.clone()
    } else {
        String::from("default")
    };
    let sql = format!("SELECT * FROM users WHERE name = '{}'", chosen);
    sqlx::query(&sql).fetch_all(&pool).await;

    let cmd_arg = match maybe_val {
        Some(v) => v,
        None => String::from("ok"),
    };
    Command::new("sh").arg("-c").arg(cmd_arg).output().await;

    HttpResponse::build().insert_header((LOCATION, req_param.clone()));
}

async fn safe_filtered_handler(req_param: String) {
    let clean: String = req_param.chars().filter(|c| c.is_alphanumeric()).collect::<String>();
    let sql = format!("SELECT * FROM users WHERE id = '{}'", clean);
    sqlx::query(&sql).fetch_all(&pool).await;
}
"#;
        let mut files = vec![parse_and_lower(0, "handler.rs", "rust", rust_src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);

        let vuln_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "vulnerable_handler")
            .expect("vulnerable_handler");
        let safe_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "safe_filtered_handler")
            .expect("safe_filtered_handler");

        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == vuln_fn.func_id && h.rule_id == 1),
            "Rust `if` value expr + `.await` must fire SQLi; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == vuln_fn.func_id && h.rule_id == 2),
            "Rust `match` value expr + `Command::new(\"sh\").arg(\"-c\").arg(...).output().await` must fire CMDi; hits = {hits:?}\nblocks = {:?}\ninsts = {:?}",
            vuln_fn.blocks,
            vuln_fn.insts
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == vuln_fn.func_id && h.rule_id == 11),
            "Rust `HttpResponse::build().insert_header((LOCATION, x))` must fire Open Redirect (rule 11); hits = {hits:?}, insts = {:?}",
            vuln_fn.insts
        );
        assert!(
            !hits
                .iter()
                .any(|(gid, h)| *gid == safe_fn.func_id && h.rule_id == 1),
            "Rust `.chars().filter(|c| c.is_alphanumeric()).collect::<String>()` must suppress SQLi; hits = {hits:?}"
        );
    }

    #[test]
    fn wave2a_bash_printf_append_while_read_sinks_and_extended_test_guards() {
        // 1. Vulnerable Bash script exercising printf -v, +=, while read <<<, cat /dev/stdin, sqlite3, curl, exec /dev/tcp
        let bash_vuln = r#"
#!/usr/bin/env bash
printf -v query "SELECT * FROM items WHERE name='%s'" "$1"
sqlite3 app.db "$query"

url="https://example.com/"
url+="$2"
curl -s "$url"

while IFS= read -r line; do
    curl "$line"
done <<< "$QUERY_STRING"

raw=$(cat /dev/stdin)
cat "$raw"

host="$3"
exec 3<>"/dev/tcp/$host/80"
"#;
        let mut vfiles = vec![parse_and_lower(0, "vuln.sh", "bash", bash_vuln)];
        let (_vl, vhits) = solve_linked_workspace(&mut vfiles);
        let top_fn = &vfiles[0].functions[0];

        assert!(
            vhits.iter().any(|(_, h)| h.rule_id == 1),
            "Bash `printf -v` + `sqlite3` must fire SQLi; hits = {vhits:?}"
        );
        let bash_tpls = eval_linked_sink_templates(&vfiles, top_fn, 1);
        assert!(
            bash_tpls
                .iter()
                .any(|t| t.contains("SELECT * FROM items") && t.contains("__MAPLE_H0__")),
            "Bash `printf -v` + `sqlite3` must reconstruct SQL symbolic template via IR; templates = {bash_tpls:?}"
        );
        let ssrf_count = vhits.iter().filter(|(_, h)| h.rule_id == 5).count();
        assert!(
            ssrf_count >= 3,
            "Bash `+=`+curl, `while read <<< $QUERY_STRING`+curl, and `exec 3<>/dev/tcp/$host/80` must fire >=3 SSRF hits; got {ssrf_count}, hits = {vhits:?}"
        );
        assert!(
            vhits.iter().any(|(_, h)| h.rule_id == 4),
            "Bash `raw=$(cat /dev/stdin); cat \"$raw\"` must fire Path Traversal; hits = {vhits:?}"
        );

        // 2. Guarded Bash script with `[[ ! "$x" =~ $re ]]; then exit 1; fi`
        let bash_safe = r#"
#!/usr/bin/env bash
x="$1"
re='^[a-zA-Z0-9_-]+$'
if [[ ! "$x" =~ $re ]]; then
    exit 1
fi
sqlite3 app.db "SELECT * FROM items WHERE id='$x'"
"#;
        let mut sfiles = vec![parse_and_lower(1, "safe.sh", "bash", bash_safe)];
        let (_sl, shits) = solve_linked_workspace(&mut sfiles);
        assert!(
            shits.is_empty(),
            "Bash `[[ ! \"$x\" =~ $re ]]` + `exit 1` must clear SQLi; hits = {shits:?}"
        );
    }

    #[test]
    fn wave2a_sound_by_default_receiver_chain_and_linker_override() {
        let py_src = r#"
class SafeHelper:
    def clean_step(self):
        return "hardcoded_safe"

@app.get("/chain")
def chain_handler(user_input):
    # Unresolved external receiver chain must conservatively propagate taint
    transformed = user_input.custom_normalize().custom_wrap()
    cursor.execute("SELECT * FROM t WHERE k='" + transformed + "'")

@app.get("/predicates")
def predicate_handler(user_input):
    # Boolean predicate / numeric reducer must NOT propagate receiver taint
    flag = user_input.is_valid_token()
    n = user_input.byte_len()
    cursor.execute("SELECT * FROM t WHERE f=" + flag + " AND n=" + n)

@app.get("/linked")
def linked_handler(user_input):
    # Internal workspace method returning a clean constant overrides speculative OP_COPY
    h = SafeHelper()
    out = h.clean_step()
    cursor.execute("SELECT * FROM t WHERE k='" + out + "'")
"#;
        let mut files = vec![parse_and_lower(0, "chains.py", "python", py_src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);

        let chain_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "chain_handler")
            .expect("chain_handler");
        let pred_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "predicate_handler")
            .expect("predicate_handler");
        let linked_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "linked_handler")
            .expect("linked_handler");

        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == chain_fn.func_id && h.rule_id == 1),
            "Unresolved receiver chain `user_input.custom_normalize().custom_wrap()` must propagate taint to SQLi; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(gid, h)| *gid == pred_fn.func_id && h.rule_id == 1),
            "Boolean predicate / numeric reducer calls must NOT propagate receiver taint; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(gid, h)| *gid == linked_fn.func_id && h.rule_id == 1),
            "Internally resolved SafeHelper.clean_step() must override speculative OP_COPY and stay clean; hits = {hits:?}"
        );
    }

    #[test]
    fn wave2b_c_null_deref_uaf_double_free_and_cpp_delete_lambda() {
        let c_src = r#"
#include <stdlib.h>
#include <stdio.h>

struct Item { int val; };

void release_ptr(char *ptr) {
    free(ptr);
}

void null_deref_vuln(void) {
    int *p = malloc(sizeof(int));
    *p = 42;
    struct Item *it = malloc(sizeof(struct Item));
    it->val = 7;
}

void null_deref_safe(void) {
    int *p = malloc(sizeof(int));
    if (p == NULL) {
        return;
    }
    *p = 42;
    free(p);
    p = NULL;
    free(p);

    int x = 10;
    int *q = &x;
    *q = 20;

    char stack_buf[8];
    stack_buf[0] = 'a';

    char *p2 = malloc(8);
    if (!p2) {
        return;
    }
    p2[0] = 'b';
    free(p2);
}

void uaf_printf_vuln(void) {
    char *s = malloc(16);
    if (s == NULL) {
        return;
    }
    free(s);
    printf("%s", s);
}

void interproc_uaf_vuln(void) {
    char *buf = malloc(16);
    if (buf == NULL) {
        return;
    }
    release_ptr(buf);
    *buf = 'z';
}

void interproc_double_free_vuln(void) {
    char *buf = malloc(16);
    if (buf == NULL) {
        return;
    }
    release_ptr(buf);
    free(buf);
}
"#;
        let mut c_files = vec![parse_and_lower(0, "mem.c", "c", c_src)];
        let (_cl, c_hits) = solve_linked_workspace(&mut c_files);

        let fn_null_v = c_files[0]
            .functions
            .iter()
            .find(|f| f.name == "null_deref_vuln")
            .expect("null_deref_vuln");
        let fn_null_s = c_files[0]
            .functions
            .iter()
            .find(|f| f.name == "null_deref_safe")
            .expect("null_deref_safe");
        let fn_uaf = c_files[0]
            .functions
            .iter()
            .find(|f| f.name == "interproc_uaf_vuln")
            .expect("interproc_uaf_vuln");
        let fn_df = c_files[0]
            .functions
            .iter()
            .find(|f| f.name == "interproc_double_free_vuln")
            .expect("interproc_double_free_vuln");
        let fn_uaf_printf = c_files[0]
            .functions
            .iter()
            .find(|f| f.name == "uaf_printf_vuln")
            .expect("uaf_printf_vuln");

        let null_hits = c_hits
            .iter()
            .filter(|(gid, h)| *gid == fn_null_v.func_id && h.rule_id == 22)
            .count();
        assert!(
            null_hits >= 2,
            "C malloc + `*p = 42` and `it->val = 7` must fire >=2 CWE-476 null-deref hits; got {null_hits}, hits = {c_hits:?}"
        );
        assert!(
            !c_hits.iter().any(|(gid, _)| *gid == fn_null_s.func_id),
            "Guarded null check, `free(p); p = NULL; free(p)`, `&x`, and stack array must produce 0 hits; hits = {c_hits:?}"
        );
        assert!(
            c_hits
                .iter()
                .any(|(gid, h)| *gid == fn_uaf.func_id && h.rule_id == 23),
            "Inter-procedural `release_ptr(buf)` + `*buf = 'z'` must fire CWE-416 UAF (rule 23); hits = {c_hits:?}"
        );
        assert!(
            c_hits
                .iter()
                .any(|(gid, h)| *gid == fn_df.func_id && h.rule_id == 24),
            "Inter-procedural `release_ptr(buf)` + `free(buf)` must fire CWE-415 Double-Free (rule 24); hits = {c_hits:?}"
        );
        assert!(
            c_hits
                .iter()
                .any(|(gid, h)| *gid == fn_uaf_printf.func_id && h.rule_id == 23),
            "Passing freed pointer `s` to `printf(\"%s\", s)` must fire CWE-416 UAF (rule 23); hits = {c_hits:?}"
        );

        let cpp_src = r#"
#include <cstdlib>

void cpp_delete_and_lambda(int argc, char **argv) {
    int *p = new int(5);
    delete p;
    *p = 9;

    char *cmd = getenv("QUERY_STRING");
    auto runner = [&]() {
        system(cmd);
    };
    runner();
}
"#;
        let mut cpp_files = vec![parse_and_lower(1, "mem.cpp", "cpp", cpp_src)];
        let (_cppl, cpp_hits) = solve_linked_workspace(&mut cpp_files);
        assert!(
            cpp_hits.iter().any(|(_, h)| h.rule_id == 23),
            "C++ `delete p; *p = 9;` must fire CWE-416 UAF (rule 23); hits = {cpp_hits:?}"
        );
        assert!(
            cpp_hits.iter().any(|(_, h)| h.rule_id == 2),
            "C++ lambda capturing tainted `cmd` into `system(cmd)` must fire CMDi (rule 2); hits = {cpp_hits:?}"
        );
    }

    #[test]
    fn wave2b_c_format_string_buffer_overflow_oob_loop_and_div_by_zero() {
        let c_src = r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void fmt_and_overflow_vuln(int argc, char **argv) {
    printf(argv[1]);

    char buf[16];
    gets(buf);
    scanf("%s", buf);
    strcpy(buf, argv[1]);

    int arr[5];
    for (int i = 0; i <= 5; i++) {
        arr[i] = i;
    }
    int sum = 0;
    for (int j = 0; j <= 5; j++) {
        sum += arr[j];
    }

    int a = atoi("-42");
    int b = 22;
    int denom = a + 20 + b;
    int res = 17 / denom;
}

void fmt_and_overflow_safe(int argc, char **argv, int flag) {
    printf("%s", argv[1]);
    const char *fmt = flag ? "%d" : "%u";
    printf(fmt, argc);

    char buf[16];
    scanf("%15s", buf);
    if (strlen(argv[1]) >= sizeof(buf)) {
        return;
    }
    strcpy(buf, argv[1]);

    int n = atoi(argv[1]);
    if (n < 0 || n > sizeof(buf)) {
        return;
    }
    memcpy(buf, argv[1], n);

    int arr[5];
    for (int i = 0; i < 5; i++) {
        arr[i] = i;
    }

    int a = atoi("-42");
    int safe_res = 17 / (a + 20 + 23);
}
"#;
        let mut files = vec![parse_and_lower(0, "checks.c", "c", c_src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);

        let fn_v = files[0]
            .functions
            .iter()
            .find(|f| f.name == "fmt_and_overflow_vuln")
            .expect("fmt_and_overflow_vuln");
        let fn_s = files[0]
            .functions
            .iter()
            .find(|f| f.name == "fmt_and_overflow_safe")
            .expect("fmt_and_overflow_safe");

        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == fn_v.func_id && h.rule_id == 25),
            "C `printf(argv[1])` must fire CWE-134 Format String (rule 25); hits = {hits:?}"
        );
        let bof_count = hits
            .iter()
            .filter(|(gid, h)| *gid == fn_v.func_id && h.rule_id == 26)
            .count();
        assert!(
            bof_count >= 4,
            "C `gets`, `scanf(\"%s\")`, `strcpy(buf, argv[1])`, and `for (i <= 5) arr[i] = i` must fire >=4 rule 26 hits; got {bof_count}, hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == fn_v.func_id && h.rule_id == 27),
            "C `for (j <= 5) sum += arr[j]` must fire CWE-125 OOB Read (rule 27); hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == fn_v.func_id && h.rule_id == 28),
            "C `atoi(\"-42\") + 20 + 22` division must fold to 0 and fire CWE-369 Div-by-Zero (rule 28); hits = {hits:?}"
        );
        assert!(
            !hits.iter().any(|(gid, _)| *gid == fn_s.func_id),
            "Safe printf, bounded scanf/strcpy/memcpy, `i < 5` loop, and nonzero division must have 0 hits; hits = {hits:?}"
        );
    }

    #[test]
    fn wave2b_kotlin_guards_trailing_lambda_xml_apply_argv_and_path_canon() {
        let kt_src = r#"
import java.io.File
import java.sql.Connection
import javax.xml.parsers.DocumentBuilderFactory

class KotlinHandlers {
    @GetMapping("/require-safe")
    fun requireSafe(host: String) {
        val hostRe = Regex("^[a-zA-Z0-9-]+$")
        require(hostRe.matches(host))
        Runtime.getRuntime().exec(arrayOf("/bin/sh", "-c", "ping $host"))
    }

    @GetMapping("/use-sqli")
    fun useSqli(conn: Connection, q: String) {
        conn.createStatement().use { st ->
            st.executeQuery("SELECT * FROM items WHERE name = '$q'")
        }
    }

    @GetMapping("/xxe-safe")
    fun xxeSafe(xml: String) {
        val dbf = DocumentBuilderFactory.newInstance().apply {
            setFeature("http://apache.org/xml/features/disallow-doctype-decl", true)
        }
        dbf.newDocumentBuilder().parse(xml)
    }

    @GetMapping("/xxe-vuln")
    fun xxeVuln(xml: String) {
        val dbf = DocumentBuilderFactory.newInstance()
        dbf.newDocumentBuilder().parse(xml)
    }

    @GetMapping("/argv-vuln")
    fun argvVuln(host: String) {
        Runtime.getRuntime().exec(arrayOf("/bin/sh", "-c", "ping $host"))
    }

    @GetMapping("/argv-safe")
    fun argvSafe(host: String) {
        Runtime.getRuntime().exec(arrayOf("/bin/echo", host))
    }

    @GetMapping("/path-safe")
    fun pathSafe(userPath: String) {
        val baseDir = File("/var/app/uploads")
        val candidate = File(baseDir, userPath).canonicalFile
        if (!candidate.path.startsWith(baseDir.canonicalPath + File.separator)) {
            return@pathSafe
        }
        candidate.readText()
    }

    @GetMapping("/path-prefix-bypass")
    fun pathPrefixBypass(userPath: String) {
        val baseDir = File("/var/app/uploads")
        val candidate = File(baseDir, userPath).canonicalFile
        if (!candidate.path.startsWith(baseDir.canonicalPath)) {
            return@pathPrefixBypass
        }
        candidate.readText()
    }

    @GetMapping("/path-vuln")
    fun pathVuln(userPath: String) {
        val baseDir = File("/var/app/uploads")
        val candidate = File(baseDir, userPath).canonicalFile
        candidate.readText()
    }
}
"#;
        let mut files = vec![parse_and_lower(0, "KotlinHandlers.kt", "kotlin", kt_src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);

        let by_name = |name: &str| {
            files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing fn {name}"))
                .func_id
        };

        assert!(
            !hits.iter().any(|(gid, _)| *gid == by_name("requireSafe")),
            "Kotlin `require(hostRe.matches(host))` must clear CMDi; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == by_name("useSqli") && h.rule_id == 1),
            "Kotlin `conn.createStatement().use {{ st -> st.executeQuery(...) }}` must fire SQLi (rule 1); hits = {hits:?}"
        );
        assert!(
            !hits.iter().any(|(gid, _)| *gid == by_name("xxeSafe")),
            "Kotlin `DocumentBuilderFactory.newInstance().apply {{ setFeature(...) }}` must clear TS_XML_UNSAFE; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == by_name("xxeVuln") && h.rule_id == 7),
            "Kotlin unhardened `DocumentBuilderFactory.newInstance()` must fire XXE (rule 7); hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == by_name("argvVuln") && h.rule_id == 2),
            "Kotlin `Runtime.getRuntime().exec(arrayOf(\"/bin/sh\", \"-c\", ...))` must fire CMDi (rule 2); hits = {hits:?}"
        );
        assert!(
            !hits.iter().any(|(gid, _)| *gid == by_name("argvSafe")),
            "Kotlin `Runtime.getRuntime().exec(arrayOf(\"/bin/echo\", host))` must be suppressed; hits = {hits:?}"
        );
        assert!(
            !hits.iter().any(|(gid, _)| *gid == by_name("pathSafe")),
            "Kotlin `File(baseDir, userPath).canonicalFile` + `startsWith(base + File.separator)` guard + `return@label` must have 0 hits; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == by_name("pathPrefixBypass") && h.rule_id == 4),
            "Kotlin `startsWith(baseDir.canonicalPath)` WITHOUT trailing separator must STILL fire Path Traversal (prefix-boundary bypass); hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == by_name("pathVuln") && h.rule_id == 4),
            "Kotlin unguarded `File(baseDir, userPath).canonicalFile.readText()` must fire Path Traversal (rule 4); hits = {hits:?}"
        );
    }

    #[test]
    fn wave2b_swift_guard_let_sqlkit_process_and_ruby_uri_validator() {
        let swift_src = r#"
import Foundation

func ssrfSafe(req: Request) async throws {
    let rawUrl = req.query["url"]
    let allowed = ["api.example.com", "cdn.example.com"]
    guard let url = URL(string: rawUrl), let host = url.host, allowed.contains(host) else {
        throw Abort(.badRequest)
    }
    let (data, _) = try await URLSession.shared.data(from: url)
}

func ssrfVuln(req: Request) async throws {
    let rawUrl = req.query["url"]
    guard let url = URL(string: rawUrl) else {
        throw Abort(.badRequest)
    }
    let (data, _) = try await URLSession.shared.data(from: url)
}

func pathGuardSafe(req: Request) throws {
    let name = req.query["file"]
    let base = "/var/app/uploads/"
    let candidate = URL(fileURLWithPath: base).appendingPathComponent(name).standardizedFileURL
    guard candidate.path.hasPrefix(base) else {
        throw Abort(.forbidden)
    }
    let _ = try Data(contentsOf: candidate)
}

func pathPrefixBypassVuln(req: Request) throws {
    let name = req.query["file"]
    let base = "/var/app/uploads"
    let candidate = URL(fileURLWithPath: base).appendingPathComponent(name).standardizedFileURL
    guard candidate.path.hasPrefix(base) else {
        throw Abort(.forbidden)
    }
    let _ = try Data(contentsOf: candidate)
}

func sqlkitSafe(req: Request, sql: SQLDatabase) async throws {
    let email = req.query["email"]
    let _ = try await sql.raw("SELECT * FROM users WHERE email = \(bind: email)").all()
}

func sqlkitVuln(req: Request, sql: SQLDatabase) async throws {
    let email = req.query["email"]
    let _ = try await sql.raw("SELECT * FROM users WHERE email = '\(unsafeRaw: email)'").all()
}

func processNonShellSafe(req: Request) throws {
    let size = req.query["size"]
    let proc = Process()
    proc.executableURL = URL(fileURLWithPath: "/usr/bin/sips")
    proc.arguments = ["-Z", size, "/tmp/img.png"]
    try proc.run()
}

func processShellVuln(req: Request) throws {
    let target = req.query["target"]
    let proc = Process()
    proc.executableURL = URL(fileURLWithPath: "/bin/sh")
    proc.arguments = ["-c", "ls \(target)"]
    try proc.run()
}

func regexGuardSafe(req: Request, sql: SQLDatabase) async throws {
    let slug = req.query["slug"]
    guard slug.range(of: "^[a-zA-Z0-9_-]+$", options: .regularExpression) != nil else {
        throw Abort(.badRequest)
    }
    let _ = try await sql.raw("SELECT * FROM posts WHERE slug = '\(unsafeRaw: slug)'").all()
}
"#;
        let mut s_files = vec![parse_and_lower(0, "Handlers.swift", "swift", swift_src)];
        let (_sl, s_hits) = solve_linked_workspace(&mut s_files);

        let s_by_name = |name: &str| {
            s_files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing swift fn {name}"))
                .func_id
        };

        assert!(
            !s_hits.iter().any(|(gid, _)| *gid == s_by_name("ssrfSafe")),
            "Swift `guard let url = URL(string: rawUrl), let host = url.host, allowed.contains(host)` must clear SSRF; hits = {s_hits:?}"
        );
        assert!(
            s_hits
                .iter()
                .any(|(gid, h)| *gid == s_by_name("ssrfVuln") && h.rule_id == 5),
            "Swift unguarded `guard let url = URL(string: rawUrl)` -> `URLSession.shared.data(from: url)` must fire SSRF (rule 5); hits = {s_hits:?}"
        );
        assert!(
            !s_hits
                .iter()
                .any(|(gid, _)| *gid == s_by_name("pathGuardSafe")),
            "Swift `guard candidate.path.hasPrefix(\"/var/app/uploads/\")` must clear Path Traversal; hits = {s_hits:?}"
        );
        assert!(
            s_hits
                .iter()
                .any(|(gid, h)| *gid == s_by_name("pathPrefixBypassVuln") && h.rule_id == 4),
            "Swift `guard candidate.path.hasPrefix(\"/var/app/uploads\")` WITHOUT trailing `/` must STILL fire Path Traversal; hits = {s_hits:?}"
        );
        assert!(
            !s_hits
                .iter()
                .any(|(gid, _)| *gid == s_by_name("sqlkitSafe")),
            "Swift SQLKit `\\(bind: email)` must be clean (0 SQLi hits); hits = {s_hits:?}"
        );
        assert!(
            s_hits
                .iter()
                .any(|(gid, h)| *gid == s_by_name("sqlkitVuln") && h.rule_id == 1),
            "Swift SQLKit `\\(unsafeRaw: email)` must fire SQLi (rule 1); hits = {s_hits:?}"
        );
        assert!(
            !s_hits
                .iter()
                .any(|(gid, _)| *gid == s_by_name("processNonShellSafe")),
            "Swift `Process()` with non-shell `/usr/bin/sips` must NOT fire CMDi; hits = {s_hits:?}"
        );
        assert!(
            s_hits
                .iter()
                .any(|(gid, h)| *gid == s_by_name("processShellVuln") && h.rule_id == 2),
            "Swift `Process()` with `/bin/sh -c` must fire CMDi (rule 2); hits = {s_hits:?}"
        );
        assert!(
            !s_hits
                .iter()
                .any(|(gid, _)| *gid == s_by_name("regexGuardSafe")),
            "Swift `guard slug.range(of: \"^[a-zA-Z0-9_-]+$\", options: .regularExpression) != nil` must clear SQLi; hits = {s_hits:?}"
        );

        let ruby_src = r#"
get '/fetch' do
  data = params["url"]
  uri = URI.parse(data)
  host = uri.host
  unless host =~ /\A(api\.example\.com|cdn\.example\.com)\z/
    halt 400
  end
  Net::HTTP.get(uri)
end

class QueryValidator
  validates :field, format: { with: /\A[a-z0-9_-]+\z/ }
end

get '/validated' do
  data = params["q"]
  validator = QueryValidator.new
  validator.field = data
  unless validator.valid?
    halt 400
  end
  system(data)
end
"#;
        let mut r_files = vec![parse_and_lower(1, "app.rb", "ruby", ruby_src)];
        let (_rl, r_hits) = solve_linked_workspace(&mut r_files);
        assert!(
            r_hits.is_empty(),
            "Ruby `URI.parse(data).host =~ /\\A...\\z/` and `validator.field = data; unless validator.valid?` must clear SSRF/CMDi; hits = {r_hits:?}"
        );
    }

    #[test]
    fn wave3_same_file_inline_new_class_linking_no_cross_file_ambiguity() {
        let file_a = r#"
package com.app.web;
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
import java.sql.Statement;

public class AlphaHandler {
    public void doPost(HttpServletRequest request, HttpServletResponse response, Statement stmt) throws Exception {
        String param = request.getParameter("q");
        String bar = new Helper().transform(request, param);
        stmt.executeQuery("SELECT * FROM items WHERE name = '" + bar + "'");
    }

    private class Helper {
        public String transform(HttpServletRequest req, String s) {
            return s;
        }
    }
}
"#;
        let file_b = r#"
package com.app.web;
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
import java.sql.Statement;

public class BetaHandler {
    public void doPost(HttpServletRequest request, HttpServletResponse response, Statement stmt) throws Exception {
        String param = request.getParameter("q");
        String bar = new Helper().transform(request, param);
        stmt.executeQuery("SELECT * FROM items WHERE name = '" + bar + "'");
    }

    private class Helper {
        public String transform(HttpServletRequest req, String s) {
            return "static_safe_value";
        }
    }
}
"#;
        let mut files = vec![
            parse_and_lower(0, "com/app/web/AlphaHandler.java", "java", file_a),
            parse_and_lower(1, "com/app/web/BetaHandler.java", "java", file_b),
        ];
        let (linked, hits) = solve_linked_workspace(&mut files);

        let a_post = files[0]
            .functions
            .iter()
            .find(|f| f.name == "doPost")
            .unwrap()
            .func_id;
        let a_helper = files[0]
            .functions
            .iter()
            .find(|f| f.name == "transform" && f.class_name.as_deref() == Some("Helper"))
            .unwrap()
            .func_id;
        let b_post = files[1]
            .functions
            .iter()
            .find(|f| f.name == "doPost")
            .unwrap()
            .func_id;
        let b_helper = files[1]
            .functions
            .iter()
            .find(|f| f.name == "transform" && f.class_name.as_deref() == Some("Helper"))
            .unwrap()
            .func_id;

        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == a_post && e.callee_idx == a_helper),
            "AlphaHandler.doPost must link to AlphaHandler's own Helper.transform; edges = {:?}",
            linked.summary_edges
        );
        assert!(
            linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == b_post && e.callee_idx == b_helper),
            "BetaHandler.doPost must link to BetaHandler's own Helper.transform; edges = {:?}",
            linked.summary_edges
        );
        assert!(
            !linked
                .summary_edges
                .iter()
                .any(|e| e.caller_idx == a_post && e.callee_idx == b_helper),
            "AlphaHandler must NEVER link cross-file to BetaHandler's Helper.transform"
        );
        assert!(
            hits.iter().any(|(gid, h)| *gid == a_post && h.rule_id == 1),
            "AlphaHandler must fire SQLi (rule 1) through new Helper().transform; hits = {hits:?}"
        );
        assert!(
            !hits.iter().any(|(gid, _)| *gid == b_post),
            "BetaHandler (returning static_safe_value) must have 0 hits; hits = {hits:?}"
        );
    }

    #[test]
    fn wave3_desanitizing_decoders_restore_exact_taint_and_keep_constants_clean() {
        let java_src = r#"
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
import java.net.URLEncoder;
import java.net.URLDecoder;
import org.apache.commons.codec.binary.Base64;

public class CodecHandlers {
    public void doPost(HttpServletRequest request, HttpServletResponse response) throws Exception {
        String param = request.getParameter("p");
        String b64 = new String(Base64.encodeBase64(param.getBytes()));
        String decoded = new String(Base64.decodeBase64(b64.getBytes()));
        response.getWriter().println(decoded);
    }

    public void doGet(HttpServletRequest request, HttpServletResponse response) throws Exception {
        String param = request.getParameter("p");
        String viaHelper = new Helper().roundtrip(request, param);
        response.getWriter().println(viaHelper);
    }

    public void doPut(HttpServletRequest request, HttpServletResponse response) throws Exception {
        String clean = new String(Base64.decodeBase64(Base64.encodeBase64("safe_lit".getBytes())));
        response.getWriter().println(clean);
    }

    public void doDelete(HttpServletRequest request, HttpServletResponse response) throws Exception {
        String param = request.getParameter("p");
        String enc = URLEncoder.encode(param, "UTF-8");
        String dec = URLDecoder.decode(enc, "UTF-8");
        response.getWriter().println(dec);
    }

    private class Helper {
        public String roundtrip(HttpServletRequest req, String s) {
            byte[] enc = Base64.encodeBase64(s.getBytes());
            return new String(Base64.decodeBase64(enc));
        }
    }
}
"#;
        let mut jfiles = vec![parse_and_lower(0, "CodecHandlers.java", "java", java_src)];
        let (_jl, jhits) = solve_linked_workspace(&mut jfiles);
        let j_by = |name: &str| {
            jfiles[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap()
                .func_id
        };
        assert!(
            jhits
                .iter()
                .any(|(gid, h)| *gid == j_by("doPost") && h.rule_id == 3),
            "Base64.decodeBase64(Base64.encodeBase64(param)) must restore XSS taint; hits = {jhits:?}"
        );
        assert!(
            jhits
                .iter()
                .any(|(gid, h)| *gid == j_by("doGet") && h.rule_id == 3),
            "Helper Base64 roundtrip must preserve param_tag_bit and fire XSS; hits = {jhits:?}"
        );
        assert!(
            !jhits.iter().any(|(gid, _)| *gid == j_by("doPut")),
            "Decoding a hardcoded clean constant must produce 0 hits; hits = {jhits:?}"
        );
        assert!(
            jhits
                .iter()
                .any(|(gid, h)| *gid == j_by("doDelete") && h.rule_id == 3),
            "URLDecoder.decode(URLEncoder.encode(param)) must restore XSS taint; hits = {jhits:?}"
        );

        let py_src = r#"
import html

@app.route("/unescape")
def unescape_vuln(raw):
    escaped = html.escape(raw)
    unescaped = html.unescape(escaped)
    return make_response(unescaped)

@app.route("/escaped_only")
def escaped_safe(raw):
    escaped = html.escape(raw)
    return make_response(escaped)
"#;
        let mut pfiles = vec![parse_and_lower(1, "codec.py", "python", py_src)];
        let (_pl, phits) = solve_linked_workspace(&mut pfiles);
        let p_by = |name: &str| {
            pfiles[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap()
                .func_id
        };
        assert!(
            phits
                .iter()
                .any(|(gid, h)| *gid == p_by("unescape_vuln") && h.rule_id == 3),
            "html.unescape(html.escape(raw)) must fire XSS; hits = {phits:?}"
        );
        assert!(
            !phits.iter().any(|(gid, _)| *gid == p_by("escaped_safe")),
            "html.escape(raw) alone must stay clean; hits = {phits:?}"
        );
    }

    #[test]
    fn wave3_java_query_string_exec_env_format_properties_collections_and_file() {
        let java_src = r#"
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
import java.io.File;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.Locale;
import java.util.Properties;

public class JavaFeatures {
    private static final String BASE_DIR = "/var/app/data";

    public void doPost(HttpServletRequest request, HttpServletResponse response) throws Exception {
        String qs = request.getQueryString();
        String sub = qs.substring(qs.indexOf("=") + 1);
        StringBuilder sb = new StringBuilder("prefix_");
        sb.append(sub);
        String built = sb.toString();

        // 1. Runtime.exec with tainted envp
        String[] args = { "echo", "hello" };
        String[] argsEnv = { "FOO=" + built };
        Runtime.getRuntime().exec(args, argsEnv);

        // 2. PrintWriter.format with Locale + Object[]
        Object[] obj = { "a", built };
        response.getWriter().format(Locale.US, "Formatted: %1$s %2$s", obj);

        // 3. java.util.Properties key-sensitive taint
        Properties props = new Properties();
        props.setProperty("taintedKey", built);
        props.setProperty("safeKey", "clean.txt");
        String pBad = props.getProperty("taintedKey");

        // 4. new File(dir, tainted) followed by exists() (not chained with canonicalFile)
        File target = new File(BASE_DIR, pBad);
        if (target.exists()) {
            response.getWriter().println("ok");
        }
    }

    public void doGet(HttpServletRequest request, HttpServletResponse response) throws Exception {
        String param = request.getParameter("k");
        // Safe Runtime.exec (1-arg non-shell argv) + safe Properties key + guarded canonicalFile
        Runtime.getRuntime().exec(new String[]{"/bin/echo", param});
        Properties props = new Properties();
        props.setProperty("taintedKey", param);
        props.setProperty("safeKey", "clean.txt");
        String pSafe = props.getProperty("safeKey");
        response.getWriter().println(pSafe);

        File canon = new File(BASE_DIR, param).getCanonicalFile();
        if (!canon.getPath().startsWith(BASE_DIR + File.separator)) {
            return;
        }
        new java.io.FileInputStream(canon);
    }

    public void doPut(HttpServletRequest request, HttpServletResponse response) throws Exception {
        String param = request.getParameter("v");
        String fromList = new Helper().viaList(request, param);
        String fromMap = new Helper().viaMap(request, param);
        response.getWriter().println(fromList);
        response.getWriter().println(fromMap);
    }

    private class Helper {
        public String viaList(HttpServletRequest req, String s) {
            ArrayList<String> list = new ArrayList<>();
            list.add("safe");
            list.add(s);
            return list.get(1);
        }

        public String viaMap(HttpServletRequest req, String s) {
            HashMap<String, String> m = new HashMap<>();
            m.put("k", s);
            return m.get("k");
        }
    }
}
"#;
        let mut files = vec![parse_and_lower(0, "JavaFeatures.java", "java", java_src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);
        let by = |name: &str| {
            files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap()
                .func_id
        };

        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == by("doPost") && h.rule_id == 2),
            "Runtime.exec(args, argsEnv) with tainted envp must fire CMDi (rule 2); hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == by("doPost") && h.rule_id == 3),
            "PrintWriter.format(Locale.US, fmt, obj) must fire XSS (rule 3); hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(gid, h)| *gid == by("doPost") && h.rule_id == 4),
            "new File(BASE_DIR, tainted) + exists() must fire Path Traversal (rule 4); hits = {hits:?}"
        );
        assert!(
            !hits.iter().any(|(gid, _)| *gid == by("doGet")),
            "1-arg non-shell Runtime.exec, safe Properties key, and guarded canonicalFile must have 0 hits; hits = {hits:?}"
        );
        let put_xss: Vec<_> = hits
            .iter()
            .filter(|(gid, h)| *gid == by("doPut") && h.rule_id == 3)
            .collect();
        assert_eq!(
            put_xss.len(),
            2,
            "ArrayList and HashMap inside helper methods must both propagate param_tag_bit taint to doPut; hits = {hits:?}"
        );
    }

    #[test]
    fn wave3_polyglot_python_php_go_rust_cpp_bash_general_fixes() {
        // 1. Python: urllib.request.Request + '{}'.format(x) -> urlopen
        let py_src = r#"
import urllib.request

@app.route("/fetch")
def py_ssrf(target):
    url = 'https://internal.local/{}'.format(target)
    req = urllib.request.Request(url, headers={"User-Agent": "agent"})
    return urllib.request.urlopen(req)
"#;
        let mut py_files = vec![parse_and_lower(0, "fetch.py", "python", py_src)];
        let (_l, py_hits) = solve_linked_workspace(&mut py_files);
        assert!(
            py_hits.iter().any(|(_, h)| h.rule_id == 5),
            "Python urllib.request.Request + format must fire SSRF (rule 5); hits = {py_hits:?}"
        );

        // 2. PHP: explode/implode + (string)/(int) casts + file_get_contents SSRF vs Path Traversal
        let php_src = r#"<?php
function php_vuln_casts_and_ssrf() {
    $raw = $_GET['q'];
    $parts = explode(",", $raw);
    $joined = implode("-", $parts);
    $strVal = (string)$joined;
    $intVal = (int)$joined;
    mysqli_query($conn, "SELECT * FROM t WHERE a = '" . $strVal . "'");
    mysqli_query($conn, "SELECT * FROM t WHERE id = " . $intVal);
    $url = "https://example.org/api?q=" . $strVal;
    file_get_contents($url);
    $filePath = "/var/data/" . $strVal;
    file_get_contents($filePath);
}
"#;
        let mut php_files = vec![parse_and_lower(1, "app.php", "php", php_src)];
        let (_l, php_hits) = solve_linked_workspace(&mut php_files);
        assert_eq!(
            php_hits.iter().filter(|(_, h)| h.rule_id == 1).count(),
            1,
            "PHP (string) cast must fire SQLi while (int) cast must sanitize; hits = {php_hits:?}"
        );
        assert!(
            php_hits.iter().any(|(_, h)| h.rule_id == 5),
            "PHP file_get_contents($url) with https:// URL must fire SSRF (rule 5); hits = {php_hits:?}"
        );
        assert!(
            php_hits.iter().any(|(_, h)| h.rule_id == 4),
            "PHP file_get_contents($filePath) with path must fire Path Traversal (rule 4); hits = {php_hits:?}"
        );

        // 3. Go: func_literal closure + io.ReadAll(c.Request.Body)
        let go_src = r#"
package main

import (
    "io"
    "strings"
    "os/exec"
    "github.com/gin-gonic/gin"
)

func handleBody(c *gin.Context) {
    rawBytes, _ := io.ReadAll(c.Request.Body)
    rawBody := string(rawBytes)
    capture := func() string {
        return strings.TrimSpace(rawBody)
    }
    data := capture()
    exec.Command("sh", "-c", data).Run()
}
"#;
        let mut go_files = vec![parse_and_lower(2, "handler.go", "go", go_src)];
        let (_l, go_hits) = solve_linked_workspace(&mut go_files);
        assert!(
            go_hits.iter().any(|(_, h)| h.rule_id == 2),
            "Go io.ReadAll(c.Request.Body) + func literal closure must fire CMDi (rule 2); hits = {go_hits:?}"
        );

        // 4. Rust: tuple destructuring `let (a, b) = (tainted, "safe");` + TcpStream::connect + Client::post
        let rust_src = r#"
use std::net::TcpStream;

#[get("/proxy")]
async fn rust_ssrf(target: Query<String>, client: reqwest::Client) {
    let (bad_addr, safe_addr) = (target, "127.0.0.1:8080");
    let _ = TcpStream::connect(bad_addr);
    let _ = TcpStream::connect(safe_addr);
    let _ = client.post(bad_addr).send().await;
}
"#;
        let mut rs_files = vec![parse_and_lower(3, "proxy.rs", "rust", rust_src)];
        let (_l, rs_hits) = solve_linked_workspace(&mut rs_files);
        let rs_ssrf_count = rs_hits.iter().filter(|(_, h)| h.rule_id == 5).count();
        assert_eq!(
            rs_ssrf_count, 2,
            "Rust tuple destructuring must fire SSRF on bad_addr (TcpStream::connect + client.post) and NOT on safe_addr; hits = {rs_hits:?}"
        );

        // 5. C++: std::fgets out-param + C++17 `if (std::FILE *_fp = std::fopen(...))`
        let cpp_src = r#"
#include <cstdio>
#include <cstdlib>

int main(int argc, char **argv) {
    char buf[256];
    if (std::FILE *_fp = std::fopen(argv[1], "r")) {
        std::fgets(buf, sizeof(buf), _fp);
        std::system(buf);
    }
    return 0;
}
"#;
        let mut cpp_files = vec![parse_and_lower(4, "reader.cpp", "cpp", cpp_src)];
        let (_l, cpp_hits) = solve_linked_workspace(&mut cpp_files);
        assert!(
            cpp_hits.iter().any(|(_, h)| h.rule_id == 4),
            "C++ `if (std::FILE *_fp = std::fopen(argv[1], \"r\"))` must fire Path Traversal (rule 4); hits = {cpp_hits:?}"
        );
        assert!(
            cpp_hits.iter().any(|(_, h)| h.rule_id == 2),
            "C++ `std::fgets(buf, ...)` -> `std::system(buf)` must fire CMDi (rule 2); hits = {cpp_hits:?}"
        );
        assert!(
            catalog::classify_out_param_call_with_args(
                "cpp",
                "std::fgets",
                "fgets",
                &["buf".to_string(), "64".to_string(), "fp".to_string()]
            )
            .is_some(),
            "classify_out_param_call_with_args must strip leading std:: on std::fgets"
        );
        assert!(
            catalog::classify_out_param_call_with_args(
                "cpp",
                "std::sscanf",
                "sscanf",
                &["src".to_string(), "\"%s\"".to_string(), "dst".to_string()]
            )
            .is_some(),
            "classify_out_param_call_with_args must strip leading std:: on std::sscanf"
        );

        // 6. Bash: stdin filter pipeline + nested helper function `data=$(make_reader)`
        let bash_vuln = r#"#!/usr/bin/env bash
handle_req() {
    local _captured
    _captured=$(tr -d '\r' | grep '^url=' | cut -d= -f2)
    make_reader() {
        printf "%s" "$_captured" | sed 's/ //g'
    }
    local data
    data=$(make_reader)
    curl "$data"
}
"#;
        let mut sh_vfiles = vec![parse_and_lower(5, "vuln_pipe.sh", "bash", bash_vuln)];
        let (_l, sh_vhits) = solve_linked_workspace(&mut sh_vfiles);
        assert!(
            sh_vhits.iter().any(|(_, h)| h.rule_id == 5),
            "Bash stdin pipeline + nested make_reader() helper must fire SSRF (rule 5); hits = {sh_vhits:?}"
        );

        let bash_safe = r#"#!/usr/bin/env bash
handle_clean() {
    local _captured="https://static.example.com/health"
    local host
    host=$(cat /etc/hostname)
    make_reader() {
        printf "%s" "$_captured"
    }
    local data
    data=$(make_reader)
    curl "$data"
    echo "$host"
}
"#;
        let mut sh_sfiles = vec![parse_and_lower(6, "safe_pipe.sh", "bash", bash_safe)];
        let (_l, sh_shits) = solve_linked_workspace(&mut sh_sfiles);
        assert!(
            sh_shits.is_empty(),
            "Bash clean constant through nested make_reader() and `cat /etc/hostname` must have 0 hits; hits = {sh_shits:?}"
        );
    }

    #[test]
    fn linker_preserves_speculative_sinks_for_bodiless_extern_and_ambient_prototypes() {
        // 1. TypeScript ambient `declare function` prototype with HTML template arg:
        //    linker must leave it unresolved (0 resolved calls) so speculative HTML sink is NOT NOPed!
        let ts_src = r#"
declare function mountFragment(markup: string): void;

export function renderCard(req: any, res: any) {
    const bio = req.query.bio;
    const html = "<div class='card'>" + bio + "</div>";
    mountFragment(html);
}
"#;
        let mut ts_files = vec![parse_and_lower(0, "card.ts", "typescript", ts_src)];
        let ts_linked = link_workspace(&mut ts_files);
        assert_eq!(
            ts_linked.resolved_calls, 0,
            "bodiless TS ambient `declare function` must NOT resolve as an internal workspace call"
        );
        let render_fn = ts_files[0]
            .functions
            .iter()
            .find(|f| f.name == "renderCard")
            .expect("renderCard lowered");
        assert!(
            render_fn
                .call_sites
                .iter()
                .any(|cs| cs.method_name == "mountFragment" && cs.resolved_targets.is_empty()),
            "bodiless TS `declare function mountFragment` must stay unresolved; call_sites = {:?}",
            render_fn.call_sites
        );
        let ts_tpls = eval_call_arg_templates(&ts_files, render_fn, "mountFragment");
        assert!(
            ts_tpls
                .iter()
                .any(|t| t.contains("<div class='card'>__MAPLE_H0__</div>")),
            "bodiless TS `declare function` call site must reconstruct HTML template via IR; tpls = {ts_tpls:?}"
        );

        // 2. Rust `extern "C" { fn raw_sql_bridge(...); }` with SQL template arg + `as_ptr()`:
        //    linker must leave `raw_sql_bridge` unresolved so demand-driven IR evaluation reconstructs it!
        let rs_src = r#"
extern "C" {
    fn raw_sql_bridge(q: *const u8);
}

#[actix_web::get("/lookup")]
pub fn lookup(name: String) {
    let sql = format!("SELECT * FROM records WHERE name = '{}'", name);
    let ptr = sql.as_ptr();
    raw_sql_bridge(ptr);
}
"#;
        let mut rs_files = vec![parse_and_lower(1, "bridge.rs", "rust", rs_src)];
        let (rs_linked, _rs_hits) = solve_linked_workspace(&mut rs_files);
        assert_eq!(
            rs_linked.resolved_calls, 0,
            "bodiless Rust `extern \"C\"` prototype must NOT resolve as an internal workspace call"
        );
        let lookup_fn = rs_files[0]
            .functions
            .iter()
            .find(|f| f.name == "lookup")
            .expect("lookup lowered");
        assert!(
            lookup_fn
                .call_sites
                .iter()
                .any(|cs| cs.method_name == "raw_sql_bridge" && cs.resolved_targets.is_empty()),
            "bodiless Rust `extern \"C\"` call site must stay unresolved; call_sites = {:?}",
            lookup_fn.call_sites
        );
        let rs_tpls = eval_call_arg_templates(&rs_files, lookup_fn, "raw_sql_bridge");
        assert!(
            rs_tpls
                .iter()
                .any(|t| t.contains("SELECT * FROM records WHERE name = '__MAPLE_H0__'")),
            "Rust `as_ptr()` + bodiless `extern \"C\"` must reconstruct SQL template via IR; tpls = {rs_tpls:?}"
        );
    }

    #[test]
    fn polyglot_end_to_end_go_safe_argv_php_laravel_and_python_flask() {
        // 1. Go `exec.Command("ls", userArg)` -> 0 CMDi hits; `exec.Command("sh", "-c", userArg)` -> CMDi hit
        let go_src = r#"
package main
import (
    "net/http"
    "os/exec"
)
func safeExec(w http.ResponseWriter, r *http.Request) {
    arg := r.FormValue("path")
    exec.Command("ls", arg).Run()
}
func unsafeExec(w http.ResponseWriter, r *http.Request) {
    cmd := r.FormValue("cmd")
    exec.Command("sh", "-c", cmd).Run()
}
"#;
        let mut go_files = vec![parse_and_lower(0, "exec.go", "go", go_src)];
        let (_l, go_hits) = solve_linked_workspace(&mut go_files);
        let safe_id = go_files[0]
            .functions
            .iter()
            .find(|f| f.name == "safeExec")
            .unwrap()
            .func_id;
        let unsafe_id = go_files[0]
            .functions
            .iter()
            .find(|f| f.name == "unsafeExec")
            .unwrap()
            .func_id;
        assert!(
            !go_hits
                .iter()
                .any(|(gid, h)| *gid == safe_id && h.rule_id == 2),
            "Go `exec.Command(\"ls\", arg)` must have 0 CMDi FPs; hits = {go_hits:?}"
        );
        assert!(
            go_hits
                .iter()
                .any(|(gid, h)| *gid == unsafe_id && h.rule_id == 2),
            "Go `exec.Command(\"sh\", \"-c\", cmd)` must fire CMDi; hits = {go_hits:?}"
        );

        // 2. PHP Laravel `$request->input('id')` -> `DB::select(...)` fires SQLi
        let php_src = r#"<?php
function findUser($request) {
    $id = $request->input('id');
    return DB::select("SELECT * FROM accounts WHERE id = " . $id);
}
"#;
        let mut php_files = vec![parse_and_lower(1, "ctrl.php", "php", php_src)];
        let (_l, php_hits) = solve_linked_workspace(&mut php_files);
        assert!(
            php_hits.iter().any(|(_, h)| h.rule_id == 1),
            "PHP `$request->input` -> `DB::select` must fire SQLi; hits = {php_hits:?}"
        );

        // 3. Python Flask `make_response("ok", 200, {"X-Tag": user})` has no XSS on headers,
        //    and hardened `resp.set_cookie("sid", val, secure=True)` emits neither rule 20 nor MNET rule 12.
        let py_src = r#"
@app.get("/set")
def set_session(user_val):
    resp = make_response("ok", 200, {"X-Tag": user_val})
    resp.set_cookie("sid", user_val, secure=True, httponly=True)
    return resp
"#;
        let mut py_files = vec![parse_and_lower(2, "app.py", "python", py_src)];
        let (_l, py_hits) = solve_linked_workspace(&mut py_files);
        assert!(
            py_files[0].direct_findings.is_empty(),
            "hardened `resp.set_cookie(..., secure=True)` must have 0 direct findings; got {:?}",
            py_files[0].direct_findings
        );
        assert!(
            !py_hits
                .iter()
                .any(|(_, h)| h.rule_id == 3 || h.rule_id == 12),
            "Flask `make_response(\"ok\", 200, hdrs)` and `set_cookie` must not false-positive XSS/HeaderI; hits = {py_hits:?}"
        );
    }

    #[test]
    fn csharp_statement_expr_params_using_try_and_property_sinks() {
        let src = r#"
using System;
using System.IO;
using System.Data.SqlClient;
using System.DirectoryServices;

public class AccountController {
    [HttpGet("/search")]
    public void Search(string userInput, out string status) {
        status = "ok";
        try {
            SqlCommand cmd = new SqlCommand();
            cmd.CommandText = "SELECT * FROM users WHERE name = '";
            cmd.CommandText += userInput;
            cmd.CommandText += "'";
            cmd.ExecuteNonQuery();

            DirectorySearcher ds = new DirectorySearcher();
            ds.Filter = "(cn=" + userInput + ")";
            ds.FindOne();

            using (StreamReader sr = new StreamReader(userInput)) {
                string line = sr.ReadLine();
            }
        } catch (Exception ex) {
            status = ex.Message;
        } finally {
            status = "done";
        }
    }
}
"#;
        let mut files = vec![parse_and_lower(0, "AccountController.cs", "csharp", src)];
        let search_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "Search")
            .expect("C# Search method lowered");
        assert!(
            search_fn.param_names.iter().any(|p| p == "userInput"),
            "C# parameter_list must extract `userInput`, got {:?}",
            search_fn.param_names
        );
        assert!(
            search_fn.param_names.iter().any(|p| p == "status"),
            "C# out parameter `status` must be extracted, got {:?}",
            search_fn.param_names
        );
        let (_linked, hits) = solve_linked_workspace(&mut files);
        assert!(
            hits.iter().any(|(_, h)| h.rule_id == 1),
            "C# `cmd.CommandText += userInput; cmd.ExecuteNonQuery()` must fire SQLi (rule 1); hits = {hits:?}"
        );
        assert!(
            hits.iter().any(|(_, h)| h.rule_id == 8),
            "C# `ds.Filter = ... + userInput; ds.FindOne()` must fire LDAPi (rule 8); hits = {hits:?}"
        );
        assert!(
            hits.iter().any(|(_, h)| h.rule_id == 4),
            "C# `using (StreamReader sr = new StreamReader(userInput))` must fire Path Traversal (rule 4); hits = {hits:?}"
        );
    }

    #[test]
    fn tagless_php_only_backticks_include_numeric_coercion_preg_match_and_filter_var() {
        let src = r#"
function backtick_cmdi() {
    $arg = $_GET['cmd'];
    $out = `ls $arg`;
    return $out;
}
function backtick_source_sqli($db) {
    $data = `cat /tmp/data.txt`;
    mysqli_query($db, "SELECT * FROM items WHERE name = '{$data}'");
}
function include_lfi() {
    $page = $_GET['page'];
    include $page;
}
function numeric_coercion_safe($db) {
    $a = $_GET['a'];
    $a += 0;
    mysqli_query($db, "SELECT * FROM t WHERE id = " . $a);

    $b = $_GET['b'];
    settype($b, "int");
    mysqli_query($db, "SELECT * FROM t WHERE id = " . $b);
}
function preg_match_safe_vs_unsafe($db) {
    $safe_re = "/^[0-9]*$/";
    $x = $_GET['x'];
    if (preg_match($safe_re, $x) == 1) {
        mysqli_query($db, "SELECT * FROM t WHERE id = " . $x);
    }
    $y = $_GET['y'];
    if (!preg_match($safe_re, $y)) {
        return;
    }
    mysqli_query($db, "SELECT * FROM t WHERE id = " . $y);
}
function preg_match_wildcard_vuln($db) {
    $wild_re = "/^.*$/";
    $z = $_GET['z'];
    if (preg_match($wild_re, $z) === 1) {
        mysqli_query($db, "SELECT * FROM t WHERE id = " . $z);
    }
}
function filter_var_int_safe_vs_email_vuln($db) {
    $id = filter_var($_GET['id'], FILTER_SANITIZE_NUMBER_INT);
    mysqli_query($db, "SELECT * FROM t WHERE id = " . $id);
}
function filter_var_email_still_sqli($db) {
    $em = filter_var($_GET['email'], FILTER_SANITIZE_EMAIL);
    mysqli_query($db, "SELECT * FROM t WHERE email = '$em'");
}
"#;
        let mut files = vec![parse_and_lower(0, "handler.php", "php_only", src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);

        let fid = |name: &str| {
            files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing php_only fn {name}"))
                .func_id
        };

        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("backtick_cmdi") && h.rule_id == 2),
            "PHP backticks with interpolated `$arg` must fire CMDi (rule 2); hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("backtick_source_sqli") && h.rule_id == 1),
            "PHP static backticks source + `{{$data}}` interpolation must fire SQLi (rule 1); hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("include_lfi") && (h.rule_id == 4 || h.rule_id == 10)),
            "PHP `include $page` must fire Path/CodeI sink; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("numeric_coercion_safe") && h.rule_id == 1),
            "PHP `$a += 0` and `settype($b, \"int\")` must clear SQLi; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("preg_match_safe_vs_unsafe") && h.rule_id == 1),
            "PHP `preg_match($safe_re, $x)` with `/^[0-9]*$/` must clear SQLi; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("preg_match_wildcard_vuln") && h.rule_id == 1),
            "PHP `preg_match($wild_re, $z)` with `/^.*$/` must STILL fire SQLi; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("filter_var_int_safe_vs_email_vuln") && h.rule_id == 1),
            "PHP `filter_var(..., FILTER_SANITIZE_NUMBER_INT)` must clear SQLi; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("filter_var_email_still_sqli") && h.rule_id == 1),
            "PHP `filter_var(..., FILTER_SANITIZE_EMAIL)` must STILL fire SQLi; hits = {hits:?}"
        );
    }

    #[test]
    fn python_empty_list_pathlib_div_format_subscript_and_char_denylist_guard() {
        let src = r#"
import pathlib

@app.get("/list_safe")
def list_pop_safe(user_in):
    lst = []
    lst.append("safe_cmd")
    lst.append(user_in)
    item = lst.pop(0)
    os.system(item)

@app.get("/list_vuln")
def list_pop_vuln(user_in):
    lst = []
    lst.append("safe_cmd")
    lst.append(user_in)
    lst.pop(0)
    item = lst[0]
    os.system(item)

@app.get("/path_div")
def pathlib_div_vuln(user_in):
    p = pathlib.Path("/var/data") / user_in
    return p.read_text()

@app.get("/fmt_safe")
def format_subscript_safe(user_in):
    d = {"good": "safe", "bad": user_in}
    q = "SELECT * FROM t WHERE x = '{0[good]}'".format(d)
    cursor.execute(q)

@app.get("/fmt_vuln")
def format_subscript_vuln(user_in):
    d = {"good": "safe", "bad": user_in}
    q = "SELECT * FROM t WHERE x = '{0[bad]}'".format(d)
    cursor.execute(q)

@app.get("/deny")
def char_denylist_guard(bar):
    if "'" in bar:
        return "blocked"
    cursor.execute("SELECT * FROM t WHERE x = '" + bar + "'")
"#;
        let mut files = vec![parse_and_lower(0, "py_ceil.py", "python", src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);
        let fid = |name: &str| {
            files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing py fn {name}"))
                .func_id
        };

        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("list_pop_safe") && h.rule_id == 2),
            "Empty list `lst = []` + `.append('safe')` + `.pop(0)` must be safe; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("list_pop_vuln") && h.rule_id == 2),
            "Empty list `lst = []` + `.pop(0)` + `lst[0]` must propagate tainted element; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("pathlib_div_vuln") && h.rule_id == 4),
            "`pathlib.Path('/var/data') / user_in` -> `.read_text()` must fire Path Traversal; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("format_subscript_safe") && h.rule_id == 1),
            "`'{{0[good]}}'.format(d)` must keep key-sensitive safe entry clean; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("format_subscript_vuln") && h.rule_id == 1),
            "`'{{0[bad]}}'.format(d)` must fire SQLi on tainted key; hits = {hits:?}"
        );
        let deny_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "char_denylist_guard")
            .unwrap();
        assert!(
            deny_fn.insts.iter().any(|i| i.op == OP_CHARSET_GUARD),
            "Python `if \"'\" in bar: return` must emit OP_CHARSET_GUARD on fallthrough"
        );
        let excluded_single_quote = deny_fn
            .charset_masks
            .iter()
            .any(|cs| !cs.contains_byte(b'\'') && cs.contains_byte(b'a'));
        assert!(
            excluded_single_quote,
            "OP_CHARSET_GUARD mask must exclude `'` while keeping safe ASCII chars; masks = {:?}",
            deny_fn.charset_masks
        );
    }

    #[test]
    fn java_static_properties_resolution_and_resolved_safe_getter_neutralization() {
        let mut props = std::collections::HashMap::new();
        props.insert("hash.alg".to_string(), "MD5".to_string());
        props.insert("impl.cls".to_string(), "SafeWorker".to_string());

        let java_src = r#"
import java.util.Properties;
import java.security.MessageDigest;
import javax.crypto.Cipher;

class SafeHolder {
    private String raw;
    public SafeHolder(String raw) { this.raw = raw; }
    public String getConstant() { return "safe_const"; }
}

public class Service {
    public void run(javax.servlet.http.HttpServletRequest req, java.sql.Statement stmt) throws Exception {
        Properties props = new Properties();
        String alg = props.getProperty("hash.alg");
        MessageDigest.getInstance(alg);

        String cipherAlg = props.getProperty("missing.key", "DES/ECB/PKCS5Padding");
        Cipher.getInstance(cipherAlg);

        String param = req.getParameter("q");
        SafeHolder h = new SafeHolder(param);
        String clean = h.getConstant();
        stmt.executeQuery("SELECT * FROM t WHERE x = '" + clean + "'");
    }
}
"#;
        let lang = Language::by_name("java").unwrap();
        let mut parser = Parser::new(lang);
        let tree = parser.parse(java_src).unwrap();
        let lf = lower_file_with_properties(0, "Service.java", "java", &tree, Some(&props));

        assert!(
            lf.direct_findings.iter().any(|f| f.rule_id == 17),
            "Static `.properties` lookup `props.getProperty(\"hash.alg\")` -> `MD5` must fire weak-hash (17); findings = {:?}",
            lf.direct_findings
        );
        assert!(
            lf.direct_findings.iter().any(|f| f.rule_id == 16),
            "`props.getProperty(\"missing.key\", \"DES/ECB/PKCS5Padding\")` fallback must fire weak-cipher (16); findings = {:?}",
            lf.direct_findings
        );

        let mut files = vec![lf];
        let (_linked, hits) = solve_linked_workspace(&mut files);
        assert!(
            !hits.iter().any(|(_, h)| h.rule_id == 1),
            "Resolved safe getter `h.getConstant()` returning `\"safe_const\"` must neutralize speculative OP_MERGE -> 0 SQLi FP; hits = {hits:?}"
        );

        // Also test Python ConfigParser static `.ini` resolution + `globals()[cls_name]()` dispatch
        let py_src = r#"
import configparser

class SafeWorker:
    def process(self, x):
        return "fixed"

@app.get("/dispatch")
def dispatch(user_in):
    cfg = configparser.ConfigParser()
    cls_name = cfg.get("impl", "cls")
    worker = globals()[cls_name]()
    out = worker.process(user_in)
    os.system(out)
"#;
        let mut py_props = std::collections::HashMap::new();
        py_props.insert("impl.cls".to_string(), "SafeWorker".to_string());
        let py_lang = Language::by_name("python").unwrap();
        let mut py_parser = Parser::new(py_lang);
        let py_tree = py_parser.parse(py_src).unwrap();
        let py_lf =
            lower_file_with_properties(1, "dispatch.py", "python", &py_tree, Some(&py_props));
        let dispatch_fn = py_lf
            .functions
            .iter()
            .find(|f| f.name == "dispatch")
            .unwrap();
        assert!(
            dispatch_fn
                .call_sites
                .iter()
                .any(|cs| cs.callee_raw == "SafeWorker"),
            "Python `cfg.get('impl','cls')` + `globals()[cls_name]()` must resolve call site to `SafeWorker`; call_sites = {:?}",
            dispatch_fn.call_sites
        );
    }

    #[test]
    fn switch_constant_case_charset_guard_polyglot() {
        let go_src = r#"
package main
import (
    "net/http"
    "os/exec"
)
func runMode(w http.ResponseWriter, r *http.Request) {
    mode := r.URL.Query().Get("mode")
    switch mode {
    case "fast", "full":
        exec.Command("sh", "-c", "tool --mode " + mode).Run()
    default:
        exec.Command("sh", "-c", "tool --mode " + mode).Run()
    }
}
"#;
        let mut files = vec![parse_and_lower(0, "mode.go", "go", go_src)];
        let run_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "runMode")
            .unwrap();
        assert!(
            run_fn.insts.iter().any(|i| i.op == OP_CHARSET_GUARD),
            "Go `case \"fast\", \"full\":` must emit OP_CHARSET_GUARD on scrutinee"
        );
        let has_fast_full_mask = run_fn.charset_masks.iter().any(|cs| {
            cs.contains_byte(b'f')
                && cs.contains_byte(b'a')
                && cs.contains_byte(b'u')
                && !cs.contains_byte(b';')
                && !cs.contains_byte(b'|')
        });
        assert!(
            has_fast_full_mask,
            "Go `case \"fast\", \"full\":` must compute exact byte union charset; masks = {:?}",
            run_fn.charset_masks
        );
        let (_linked, hits) = solve_linked_workspace(&mut files);
        let cmdi_hits: Vec<_> = hits.iter().filter(|(_, h)| h.rule_id == 2).collect();
        assert_eq!(
            cmdi_hits.len(),
            1,
            "Only `default:` arm should fire CMDi (constant `case \"fast\", \"full\":` arm proven safe); hits = {cmdi_hits:?}"
        );
    }

    #[test]
    fn c_precision_addr_of_null_deref_free_deref_ctype_loop_macros_and_sprintf() {
        let c_src = r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>

#define BUF_CAP 8
#define DOUBLE(n) ((n) * 2)

void swap_ptrs(char **a, char **b) {
    char *t = *a;
    *a = *b;
    *b = t;
}

void safe_free_deref(char **pp) {
    free(*pp);
    *pp = NULL;
}

int is_safe_ident(const char *s) {
    for (int i = 0; s[i] != '\0'; i++) {
        if (!isalpha((unsigned char)s[i]) && !isdigit((unsigned char)s[i])) {
            return 0;
        }
    }
    return 1;
}

int noop_validate(const char *s) {
    return 1;
}

void precision_safe_patterns(int argc, char **argv) {
    char *p = malloc(16);
    if (!p) return;
    free(p);
    swap_ptrs(&p, &argv[0]);
    *p = 'a';

    int nullptr = 42;
    int z = nullptr + 1;

    char *u = argv[1];
    for (int i = 0; u[i]; i++) {
        if (!isalpha((unsigned char)u[i]) && !isdigit((unsigned char)u[i])) {
            return;
        }
    }
    system(u);

    char *v = argv[2];
    if (!is_safe_ident(v)) {
        return;
    }
    system(v);

    char cleared[64];
    strcpy(cleared, argv[1]);
    cleared[0] = '\0';
    system(cleared);

    char numbuf[32];
    snprintf(numbuf, sizeof(numbuf), "echo %d", argv[1]);
    system(numbuf);
}

void unverified_local_validate_still_vuln(int argc, char **argv) {
    char *s = argv[1];
    if (!noop_validate(s)) {
        return;
    }
    system(s);
}

void macro_buf_overflow_vuln(void) {
    char buf[BUF_CAP];
    sprintf(buf, "%s", "this_string_is_definitely_longer_than_eight_bytes");
}

void memset_uaf_vuln(void) {
    char *p = malloc(16);
    if (!p) return;
    free(p);
    memset(p, 0, 16);
}
"#;
        let mut files = vec![parse_and_lower(0, "prec.c", "c", c_src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);
        let fid = |name: &str| {
            files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing C fn {name}"))
                .func_id
        };

        assert!(
            !hits.iter().any(|(g, _)| *g == fid("safe_free_deref")),
            "`free(*pp); *pp = NULL;` must have 0 hits; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("precision_safe_patterns")
                    && matches!(h.rule_id, 2 | 22 | 23 | 24)),
            "C `&p` clear, `nullptr` var shadowing, `<ctype.h>` loop & helper guards, `s[0]='\\0'`, and `%d` snprintf must produce 0 CMDi/Null/UAF/DF FPs; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("unverified_local_validate_still_vuln") && h.rule_id == 2),
            "Local no-op `noop_validate(s)` must NOT suppress real CMDi (rule 2); hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("macro_buf_overflow_vuln") && h.rule_id == 26),
            "`#define BUF_CAP 8` + `sprintf(buf, \"%s\", long_lit)` must fire buffer overflow (rule 26); hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("memset_uaf_vuln") && h.rule_id == 23),
            "`free(p); memset(p, 0, 16);` must fire UAF (rule 23); hits = {hits:?}"
        );
    }

    #[test]
    fn c_static_analysis_rules_29_to_38_tp_and_tn() {
        let c_src = r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>

void leak_vuln(void) {
    char *p = malloc(32);
    if (!p) return;
    p[0] = 'x';
}

char *leak_safe_returned(void) {
    char *p = malloc(32);
    if (!p) return NULL;
    p[0] = 'x';
    return p;
}

void leak_safe_freed(void) {
    char *p = malloc(32);
    if (!p) return;
    p[0] = 'x';
    free(p);
}

void offset_free_vuln(void) {
    char *p = malloc(32);
    if (!p) return;
    p++;
    free(p);
}

void offset_free_safe(void) {
    char *base = malloc(32);
    if (!base) return;
    char *cur = base + 4;
    *cur = 'a';
    free(base);
}

void int_overflow_vuln(void) {
    int a = INT_MAX + 1;
    int b = atoi("2147483648");
    printf("%d %d\n", a, b);
}

void int_overflow_safe(void) {
    int a = 10 + 20;
    printf("%d\n", a);
}

void inf_loop_const_vuln(int x) {
    while (1) {
        x++;
    }
}

void inf_loop_unsigned_vuln(void) {
    unsigned int u = 10;
    while (u >= 0) {
        u--;
    }
}

void loop_safe_break(int x) {
    while (1) {
        if (x > 10) break;
        x++;
    }
    int i = 10;
    while (i >= 0) {
        i--;
    }
}

int uncontrolled_rec_vuln(int n) {
    return uncontrolled_rec_vuln(n - 1);
}

int factorial_safe(int n) {
    if (n <= 1) return 1;
    return n * factorial_safe(n - 1);
}

void wrong_ret_check_vuln(const char *s) {
    FILE *f = fopen("a.txt", "r");
    if (f < 0) {
        return;
    }
    size_t len = strlen(s);
    if (len < 0) {
        return;
    }
}

void right_ret_check_safe(const char *a, const char *b) {
    FILE *f = fopen("a.txt", "r");
    if (f == NULL) {
        return;
    }
    if (strcmp(a, b) < 0) {
        return;
    }
}

int uninit_var_vuln(void) {
    int x;
    return x + 1;
}

int uninit_var_safe(int cond) {
    int a;
    scanf("%d", &a);
    int b;
    if (cond) {
        b = 1;
    } else {
        b = 2;
    }
    return a + b;
}

void desc_loop_div_zero_and_oob_vuln(void) {
    int arr[4] = {1, 2, 3, 4};
    int len = sizeof(arr) / sizeof(arr[0]);
    int acc = 0;
    for (int i = len - 1; i >= 0; --i) {
        acc += 100 / i;
        acc += arr[i - 1];
    }
    printf("%d\n", acc);
}
"#;
        let mut files = vec![parse_and_lower(0, "rules.c", "c", c_src)];
        let (_linked, hits) = solve_linked_workspace(&mut files);
        let fid = |name: &str| {
            files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing C fn {name}"))
                .func_id
        };
        let has_direct = |fn_name: &str, rule_id: u32| {
            files[0]
                .direct_findings
                .iter()
                .any(|f| f.function_name == fn_name && f.rule_id == rule_id)
        };

        // CWE-401 Memory Leak (rule 29)
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("leak_vuln") && h.rule_id == 29),
            "CWE-401 leak_vuln must fire rule 29; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("leak_safe_returned") && h.rule_id == 29),
            "CWE-401 returned pointer must NOT fire rule 29; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("leak_safe_freed") && h.rule_id == 29),
            "CWE-401 freed pointer must NOT fire rule 29; hits = {hits:?}"
        );

        // CWE-761 Free of Offset Pointer (rule 30)
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("offset_free_vuln") && h.rule_id == 30),
            "CWE-761 `p++; free(p);` must fire rule 30; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("offset_free_safe") && h.rule_id == 30),
            "CWE-761 `cur = base + 4; free(base);` must NOT fire rule 30; hits = {hits:?}"
        );

        // CWE-190 Signed 32-bit Integer Overflow (rule 31)
        assert!(
            hits.iter()
                .filter(|(g, h)| *g == fid("int_overflow_vuln") && h.rule_id == 31)
                .count()
                >= 2,
            "CWE-190 `INT_MAX + 1` and `atoi(\"2147483648\")` must fire >=2 rule 31 hits; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("int_overflow_safe") && h.rule_id == 31),
            "CWE-190 safe small-constant arithmetic must NOT fire rule 31; hits = {hits:?}"
        );

        // CWE-835 Infinite Loop (rule 32)
        assert!(
            has_direct("inf_loop_const_vuln", 32),
            "CWE-835 `while (1)` without break must fire rule 32; direct = {:?}",
            files[0].direct_findings
        );
        assert!(
            has_direct("inf_loop_unsigned_vuln", 32),
            "CWE-835 `unsigned int u; while (u >= 0)` must fire rule 32; direct = {:?}",
            files[0].direct_findings
        );
        assert!(
            !has_direct("loop_safe_break", 32),
            "Safe `while (1) {{ break; }}` and signed `while (i >= 0)` must NOT fire rule 32"
        );

        // CWE-674 Uncontrolled Recursion (rule 33)
        assert!(
            has_direct("uncontrolled_rec_vuln", 33),
            "CWE-674 unconditional self-recursion must fire rule 33; direct = {:?}",
            files[0].direct_findings
        );
        assert!(
            !has_direct("factorial_safe", 33),
            "Standard `factorial` with `if (n <= 1) return 1;` must NOT fire rule 33"
        );

        // CWE-253 Incorrect Check of Function Return Value (rule 34)
        assert!(
            files[0]
                .direct_findings
                .iter()
                .filter(|f| f.function_name == "wrong_ret_check_vuln" && f.rule_id == 34)
                .count()
                >= 2,
            "CWE-253 `fopen < 0` and `strlen < 0` must fire >=2 rule 34 findings; direct = {:?}",
            files[0].direct_findings
        );
        assert!(
            !has_direct("right_ret_check_safe", 34),
            "`fopen == NULL` and `strcmp < 0` must NOT fire rule 34"
        );

        // CWE-457 Use of Uninitialized Variable (rule 38)
        assert!(
            has_direct("uninit_var_vuln", 38),
            "CWE-457 `int x; return x + 1;` must fire rule 38; direct = {:?}",
            files[0].direct_findings
        );
        assert!(
            !has_direct("uninit_var_safe", 38),
            "`scanf(&a)` and `if/else` initialized `b` must NOT fire rule 38"
        );

        // Descending loop div-by-zero (28) + off-by-one OOB read (27) + `sizeof(arr)/sizeof(arr[0])`
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("desc_loop_div_zero_and_oob_vuln") && h.rule_id == 28),
            "Descending `for (int i = len - 1; i >= 0; --i)` `100 / i` must fire rule 28; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("desc_loop_div_zero_and_oob_vuln") && h.rule_id == 27),
            "Descending `for (int i = len - 1; i >= 0; --i)` `arr[i - 1]` must fire rule 27; hits = {hits:?}"
        );
    }

    #[test]
    fn configparser_fallback_and_getattr_concrete_type_linking() {
        let py_src = r#"
import configparser
import sqlite3

class SafeWorker:
    def process(self, val):
        return "fixed"

class UnsafeWorker:
    def process(self, val):
        return val

def handle_from_ini(request):
    uid = request.args.get("uid")
    cfg = configparser.ConfigParser()
    cname = cfg.get("Service", "WorkerClass", fallback="UnsafeWorker")
    cobj = getattr(mod, cname)
    worker = cobj()
    out = worker.process(uid)
    conn = sqlite3.connect(":memory:")
    conn.execute("SELECT * FROM items WHERE id = '" + out + "'")

def handle_from_fallback(request):
    uid = request.args.get("uid")
    cfg = configparser.ConfigParser()
    cname = cfg.get("Missing", "NoSuchKey", fallback="SafeWorker")
    cobj = getattr(mod, cname)
    worker = cobj()
    out = worker.process(uid)
    conn = sqlite3.connect(":memory:")
    conn.execute("SELECT * FROM items WHERE id = '" + out + "'")

def handle_unsafe_fallback(request):
    uid = request.args.get("uid")
    cfg = configparser.ConfigParser()
    cname = cfg.get("Missing", "NoSuchKey", fallback="UnsafeWorker")
    cobj = getattr(mod, cname)
    worker = cobj()
    out = worker.process(uid)
    conn = sqlite3.connect(":memory:")
    conn.execute("SELECT * FROM items WHERE id = '" + out + "'")
"#;
        let mut props = std::collections::HashMap::new();
        props.insert("service.workerclass".to_string(), "SafeWorker".to_string());
        let lang = Language::by_name("python").unwrap();
        let mut parser = Parser::new(lang);
        let tree = parser.parse(py_src).unwrap();
        let mut files = vec![lower_file_with_properties(
            0,
            "worker.py",
            "python",
            &tree,
            Some(&props),
        )];
        let (linked, hits) = solve_linked_workspace(&mut files);
        let fid = |name: &str| {
            linked
                .func_locations
                .iter()
                .position(|&(fi, fn_i)| files[fi].functions[fn_i].name == name)
                .unwrap() as u32
        };
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("handle_from_ini") && h.rule_id == 1),
            "Case-insensitive `.ini` lookup resolving `SafeWorker` via `getattr` must NOT fire SQLi; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("handle_from_fallback") && h.rule_id == 1),
            "Keyword `fallback='SafeWorker'` resolving via `getattr` must NOT fire SQLi; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("handle_unsafe_fallback") && h.rule_id == 1),
            "Keyword `fallback='UnsafeWorker'` resolving via `getattr` MUST fire SQLi; hits = {hits:?}"
        );
    }

    #[test]
    fn single_quoted_breakout_charset_and_python_minidom_make_parser() {
        let py_src = r#"
import xml.dom.minidom
import xml.sax
from xml.sax.handler import feature_external_ges
from lxml import etree

def xpath_single_quote_guarded(request):
    user = request.args.get("u")
    if "'" in user:
        return
    q = f"//account[@name='{user}']"
    tree = etree.fromstring("<root/>")
    tree.xpath(q)

def xpath_single_quote_unguarded(request):
    user = request.args.get("u")
    q = f"//account[@name='{user}']"
    tree = etree.fromstring("<root/>")
    tree.xpath(q)

def xpath_unquoted_guarded_quote_only(request):
    user = request.args.get("u")
    if "'" in user:
        return
    q = f"//account[@id={user}]"
    tree = etree.fromstring("<root/>")
    tree.xpath(q)

def codei_single_quote_guarded(request):
    user = request.args.get("u")
    if "'" in user or "\\" in user:
        return
    expr = f"lookup('{user}')"
    eval(expr)

def codei_single_quote_unguarded(request):
    user = request.args.get("u")
    expr = f"lookup('{user}')"
    eval(expr)

def xml_safe_make_parser(request):
    payload = request.data
    parser = xml.sax.make_parser()
    return xml.dom.minidom.parseString(payload, parser)

def xml_unsafe_reenabled_parser(request):
    payload = request.data
    parser = xml.sax.make_parser()
    parser.setFeature(feature_external_ges, True)
    return xml.dom.minidom.parseString(payload, parser)
"#;
        let mut files = vec![parse_and_lower(0, "xml_xpath.py", "python", py_src)];
        let (linked, hits) = solve_linked_workspace(&mut files);
        let fid = |name: &str| {
            linked
                .func_locations
                .iter()
                .position(|&(fi, fn_i)| files[fi].functions[fn_i].name == name)
                .unwrap() as u32
        };
        let xpath_guarded_fn = &files[0].functions[fid("xpath_single_quote_guarded") as usize];
        let xpath_guarded_hit = hits
            .iter()
            .find(|(g, h)| *g == xpath_guarded_fn.func_id && h.rule_id == 9)
            .expect(
                "raw solver records XPath hit with narrowed charset for on-demand verification",
            );
        let xpath_guarded_cs = MapleCharSet128 {
            lo: xpath_guarded_hit.1.charset_lo,
            hi: xpath_guarded_hit.1.charset_hi,
        };
        assert!(
            !xpath_guarded_cs.is_empty() && !xpath_guarded_cs.contains_byte(b'\''),
            "Single-quoted XPath guarded by `if \"'\" in user: return` must exclude `'` in hit charset; cs = {xpath_guarded_cs:?}"
        );
        let xpath_guarded_tpls = eval_linked_sink_templates(&files, xpath_guarded_fn, 9);
        assert!(
            xpath_guarded_tpls
                .iter()
                .any(|t| t == "//account[@name='__MAPLE_H0__']"),
            "Single-quoted XPath must reconstruct exact quoted slot template via IR; tpls = {xpath_guarded_tpls:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("xpath_single_quote_unguarded") && h.rule_id == 9),
            "Unguarded single-quoted XPath must fire rule 9; hits = {hits:?}"
        );
        let xpath_unquoted_fn =
            &files[0].functions[fid("xpath_unquoted_guarded_quote_only") as usize];
        assert!(
            hits.iter()
                .any(|(g, h)| *g == xpath_unquoted_fn.func_id && h.rule_id == 9),
            "Unquoted XPath slot with only `'` blocked must still fire rule 9; hits = {hits:?}"
        );
        let xpath_unquoted_tpls = eval_linked_sink_templates(&files, xpath_unquoted_fn, 9);
        assert!(
            xpath_unquoted_tpls
                .iter()
                .any(|t| t == "//account[@id=__MAPLE_H0__]"),
            "Unquoted XPath must reconstruct unquoted slot template via IR; tpls = {xpath_unquoted_tpls:?}"
        );
        let codei_guarded_fn = &files[0].functions[fid("codei_single_quote_guarded") as usize];
        let codei_guarded_hit = hits
            .iter()
            .find(|(g, h)| *g == codei_guarded_fn.func_id && h.rule_id == 10)
            .expect("raw solver records CodeI hit with narrowed charset for differential Python AST proof");
        let codei_guarded_cs = MapleCharSet128 {
            lo: codei_guarded_hit.1.charset_lo,
            hi: codei_guarded_hit.1.charset_hi,
        };
        assert!(
            !codei_guarded_cs.is_empty()
                && !codei_guarded_cs.contains_byte(b'\'')
                && !codei_guarded_cs.contains_byte(b'\\'),
            "Single-quoted eval guarded by `'` and `\\` exclusion must narrow hit charset; cs = {codei_guarded_cs:?}"
        );
        let codei_guarded_tpls = eval_linked_sink_templates(&files, codei_guarded_fn, 10);
        assert!(
            codei_guarded_tpls
                .iter()
                .any(|t| t == "lookup('__MAPLE_H0__')"),
            "Single-quoted eval must reconstruct exact quoted slot template via IR; tpls = {codei_guarded_tpls:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("codei_single_quote_unguarded") && h.rule_id == 10),
            "Unguarded single-quoted eval must fire rule 10; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("xml_safe_make_parser") && h.rule_id == 7),
            "Python `minidom.parseString(data, make_parser())` must NOT fire XXE; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("xml_unsafe_reenabled_parser") && h.rule_id == 7),
            "Re-enabling `feature_external_ges` on `make_parser()` must fire XXE; hits = {hits:?}"
        );
    }

    #[test]
    fn const_value_allowlist_maps_php_proc_open_csharp_params_and_rust_template_fwd() {
        // 1. PHP constant-value map lookup + array-form proc_open TN vs shell-form TP
        let php_src = r#"<?php
$allowed = ['a' => 'alpha.txt', 'b' => 'beta.txt'];
$k = $_GET['id'];
$chosen = $allowed[$k] ?? $allowed['a'];
file_get_contents($chosen);

$arg = $_GET['arg'];
proc_open(['ls', '-l', $arg], [], $pipes);
proc_open(['sh', '-c', $arg], [], $pipes);
"#;
        let mut php_files = vec![parse_and_lower(0, "map_proc.php", "php", php_src)];
        let (_, php_hits) = solve_linked_workspace(&mut php_files);
        assert!(
            !php_hits.iter().any(|(_, h)| h.rule_id == 4),
            "PHP constant-value map `$allowed[$k]` must NOT fire Path Traversal; hits = {php_hits:?}"
        );
        let cmdi_hits: Vec<_> = php_hits.iter().filter(|(_, h)| h.rule_id == 2).collect();
        assert_eq!(
            cmdi_hits.len(),
            1,
            "PHP array-form `proc_open(['ls', ...])` must be safe, while `proc_open(['sh', '-c', ...])` fires once; hits = {php_hits:?}"
        );

        // 2. Python constant-value dict `.get(user_key, '/home')` TN
        let py_src = r#"
def route_redirect(request):
    routes = {"home": "/home", "docs": "/docs"}
    k = request.args.get("dest")
    target = routes.get(k, "/home")
    return redirect(target)
"#;
        let mut py_files = vec![parse_and_lower(0, "routes.py", "python", py_src)];
        let (_, py_hits) = solve_linked_workspace(&mut py_files);
        assert!(
            !py_hits.iter().any(|(_, h)| h.rule_id == 11),
            "Python constant-value `routes.get(k, '/home')` must NOT fire Open Redirect; hits = {py_hits:?}"
        );

        // 3. C# `cmd.Parameters.AddWithValue` must NOT taint `cmd`
        let cs_src = r#"
using System.Data.SqlClient;
public class Repo {
    public void FindUser(HttpRequest req) {
        var uid = req.Query["uid"];
        var cmd = new SqlCommand("SELECT * FROM users WHERE id = @uid", conn);
        cmd.Parameters.AddWithValue("@uid", uid);
        cmd.ExecuteReader();
    }
}
"#;
        let mut cs_files = vec![parse_and_lower(0, "Repo.cs", "csharp", cs_src)];
        let (_, cs_hits) = solve_linked_workspace(&mut cs_files);
        assert!(
            !cs_hits.iter().any(|(_, h)| h.rule_id == 1),
            "C# parameterized `cmd.Parameters.AddWithValue` must NOT fire SQLi; hits = {cs_hits:?}"
        );

        // 4. Rust `.as_ptr()` / `.as_bytes()` SQL template forwarding into extern bridge
        let rs_src = r#"
extern "C" {
    fn raw_sql_bridge(ptr: *const u8, len: usize);
}
pub fn query_user(uid: &str) {
    let q = format!("SELECT * FROM accounts WHERE id = '{}'", uid);
    unsafe {
        raw_sql_bridge(q.as_ptr(), q.len());
    }
}
"#;
        let rs_file = parse_and_lower(0, "bridge.rs", "rust", rs_src);
        let mut rs_files = vec![rs_file];
        let _ = link_workspace(&mut rs_files);
        let qfn = rs_files[0]
            .functions
            .iter()
            .find(|f| f.name == "query_user")
            .unwrap();
        let bridge_tpls = eval_call_arg_templates(&rs_files, qfn, "raw_sql_bridge");
        assert!(
            bridge_tpls
                .iter()
                .any(|t| t.contains("SELECT * FROM accounts") && t.contains("__MAPLE_H0__")),
            "Rust `q.as_ptr()` must forward SQL symbolic template to extern call; templates = {bridge_tpls:?}"
        );
    }

    #[test]
    fn go_math_rand_cookie_and_bash_direct_and_sanitizers() {
        // 1. Go `math/rand` TP vs `crypto/rand` TN + `&http.Cookie{}` missing Secure TP vs Secure: true TN
        let go_bad = r#"
package main
import (
    "math/rand"
    "net/http"
)
func handler(w http.ResponseWriter, r *http.Request) {
    _ = rand.Intn(1000)
    c := &http.Cookie{ Name: "sid", Value: "abc" }
    http.SetCookie(w, c)
}
"#;
        let go_good = r#"
package main
import (
    "crypto/rand"
    "net/http"
)
func handler(w http.ResponseWriter, r *http.Request) {
    buf := make([]byte, 16)
    _, _ = rand.Read(buf)
    c := &http.Cookie{ Name: "sid", Value: "abc", Secure: true }
    http.SetCookie(w, c)
}
"#;
        let lf_bad = parse_and_lower(0, "bad.go", "go", go_bad);
        let lf_good = parse_and_lower(1, "good.go", "go", go_good);
        assert!(
            lf_bad.direct_findings.iter().any(|f| f.rule_id == 18),
            "Go `math/rand` import + `rand.Intn` must fire rule 18; direct = {:?}",
            lf_bad.direct_findings
        );
        assert!(
            lf_bad.direct_findings.iter().any(|f| f.rule_id == 20),
            "Go `&http.Cookie` missing `Secure: true` must fire rule 20; direct = {:?}",
            lf_bad.direct_findings
        );
        assert!(
            !lf_good.direct_findings.iter().any(|f| f.rule_id == 18),
            "Go `crypto/rand` must NOT fire rule 18; direct = {:?}",
            lf_good.direct_findings
        );
        assert!(
            !lf_good.direct_findings.iter().any(|f| f.rule_id == 20),
            "Go `&http.Cookie` with `Secure: true` must NOT fire rule 20; direct = {:?}",
            lf_good.direct_findings
        );

        // 2. Bash direct checks (`chmod 777`, `curl -k`, `md5sum`, `openssl enc -des-ecb`, `token=$RANDOM`)
        //    and `basename -- "$data"` Path sanitizer + `xmllint` / `ldapsearch` sinks
        let sh_src = r#"#!/bin/bash
read -r data
chmod 777 /var/data/app.cfg
chmod 0644 /var/data/safe.cfg
curl -k https://internal.example.com/status
md5sum /var/data/app.cfg
openssl enc -des-ecb -in a -out b
session_token=$RANDOM
safe_name=$(basename -- "$data")
cat "/var/data/$safe_name"
xmllint --xpath "$data" /var/data/doc.xml
ldapsearch -x "(uid=$data)"
"#;
        let mut sh_files = vec![parse_and_lower(0, "deploy.sh", "bash", sh_src)];
        let (_, sh_hits) = solve_linked_workspace(&mut sh_files);
        let sh_direct = &sh_files[0].direct_findings;
        assert!(
            sh_direct.iter().any(|f| f.rule_id == 35),
            "chmod 777 must fire rule 35; direct = {sh_direct:?}"
        );
        assert_eq!(
            sh_direct.iter().filter(|f| f.rule_id == 35).count(),
            1,
            "chmod 0644 must NOT fire rule 35; direct = {sh_direct:?}"
        );
        assert!(
            sh_direct.iter().any(|f| f.rule_id == 19),
            "curl -k must fire rule 19; direct = {sh_direct:?}"
        );
        assert!(
            sh_direct.iter().any(|f| f.rule_id == 17),
            "md5sum must fire rule 17; direct = {sh_direct:?}"
        );
        assert!(
            sh_direct.iter().any(|f| f.rule_id == 16),
            "openssl enc -des-ecb must fire rule 16; direct = {sh_direct:?}"
        );
        assert!(
            sh_direct.iter().any(|f| f.rule_id == 18),
            "session_token=$RANDOM must fire rule 18; direct = {sh_direct:?}"
        );
        assert!(
            !sh_hits.iter().any(|(_, h)| h.rule_id == 4),
            "`basename -- \"$data\"` must sanitize Path Traversal; hits = {sh_hits:?}"
        );
        assert!(
            sh_hits.iter().any(|(_, h)| h.rule_id == 9),
            "`xmllint --xpath \"$data\"` must fire XPathI (rule 9); hits = {sh_hits:?}"
        );
        assert!(
            sh_hits.iter().any(|(_, h)| h.rule_id == 8),
            "`ldapsearch -x \"(uid=$data)\"` must fire LDAPi (rule 8); hits = {sh_hits:?}"
        );
    }

    #[test]
    fn cross_language_closures_queues_and_polyglot_nullability() {
        // 1. PHP `function () use ($x)` closure + `array_shift($q)` queue
        let php_src = r#"<?php
$raw = $_GET['q'];
$thunk = function () use ($raw) { return $raw; };
$v = $thunk();
system($v);

$q = [];
array_push($q, $raw);
$item = array_shift($q);
system($item);

$rec = $db->first();
echo $rec->name;
$safeRec = $db->first();
echo $safeRec?->name;
"#;
        let mut php_files = vec![parse_and_lower(0, "closure.php", "php", php_src)];
        let (_, php_hits) = solve_linked_workspace(&mut php_files);
        assert!(
            php_hits.iter().filter(|(_, h)| h.rule_id == 2).count() >= 2,
            "PHP `use ($raw)` closure and `array_shift($q)` must both fire CMDi; hits = {php_hits:?}"
        );
        assert_eq!(
            php_hits.iter().filter(|(_, h)| h.rule_id == 22).count(),
            1,
            "PHP `->first()->name` must fire rule 22 once while `?->` must NOT fire; hits = {php_hits:?}"
        );

        // 2. Rust `move ||` closure + `pop_front()` + `map.get(&k).unwrap()` TP vs `is_some()` TN
        let rs_src = r#"
use std::collections::{HashMap, VecDeque};
use std::process::Command;

pub fn closure_and_queue(raw: &str) {
    let f = move || raw.to_string();
    let v = f();
    Command::new("sh").arg("-c").arg(v).status();

    let mut q = VecDeque::new();
    q.push_back(raw);
    let item = q.pop_front();
    Command::new("sh").arg("-c").arg(item).status();
}

pub fn null_unwrap_vuln(m: &HashMap<String, String>, k: &str) -> String {
    let v = m.get(k);
    v.unwrap().to_string()
}

pub fn null_unwrap_safe(m: &HashMap<String, String>, k: &str) -> String {
    let v = m.get(k);
    if v.is_some() {
        return v.unwrap().to_string();
    }
    String::new()
}
"#;
        let mut rs_files = vec![parse_and_lower(0, "closures.rs", "rust", rs_src)];
        let (rs_linked, rs_hits) = solve_linked_workspace(&mut rs_files);
        let rs_fid = |name: &str| {
            rs_linked
                .func_locations
                .iter()
                .position(|&(fi, fn_i)| rs_files[fi].functions[fn_i].name == name)
                .unwrap() as u32
        };
        assert!(
            rs_hits
                .iter()
                .filter(|(g, h)| *g == rs_fid("closure_and_queue") && h.rule_id == 2)
                .count()
                >= 2,
            "Rust `move ||` closure and `pop_front()` must propagate taint to CMDi; hits = {rs_hits:?}; insts = {:?}",
            rs_files[0].functions[0].insts
        );
        assert!(
            rs_hits
                .iter()
                .any(|(g, h)| *g == rs_fid("null_unwrap_vuln") && h.rule_id == 22),
            "Rust unguarded `m.get(k).unwrap()` must fire rule 22; hits = {rs_hits:?}"
        );
        assert!(
            !rs_hits
                .iter()
                .any(|(g, h)| *g == rs_fid("null_unwrap_safe") && h.rule_id == 22),
            "Rust `if v.is_some() {{ v.unwrap() }}` must NOT fire rule 22; hits = {rs_hits:?}"
        );

        // 3. Ruby `->(v) { ... }.call(x)` + `q.shift`
        let rb_src = r#"
def handle(params)
  raw = params["cmd"]
  out = ->(v) { v }.call(raw)
  system(out)
  q = []
  q.push(raw)
  item = q.shift()
  system(item)
end
"#;
        let mut rb_files = vec![parse_and_lower(0, "closures.rb", "ruby", rb_src)];
        let (_, rb_hits) = solve_linked_workspace(&mut rb_files);
        assert!(
            rb_hits.iter().filter(|(_, h)| h.rule_id == 2).count() >= 2,
            "Ruby `->(v) {{ v }}.call(raw)` and `q.shift()` must propagate taint to CMDi; hits = {rb_hits:?}"
        );

        // 4. C++ `[&_raw]() { return _raw; }` lambda capture
        let cpp_src = r#"
#include <cstdlib>
void run_cmd(char *argv[]) {
    const char *_raw = argv[1];
    auto fn = [&_raw]() { return _raw; };
    const char *out = fn();
    std::system(out);
}
"#;
        let mut cpp_files = vec![parse_and_lower(0, "lam.cpp", "cpp", cpp_src)];
        let (_, cpp_hits) = solve_linked_workspace(&mut cpp_files);
        assert!(
            cpp_hits.iter().any(|(_, h)| h.rule_id == 2),
            "C++ `[&_raw]()` lambda capture invocation must propagate taint to `std::system`; hits = {cpp_hits:?}"
        );

        // 5. JS getter object + curried arrow function + `str.match(re)[1]` nullability
        let js_src = r#"
const cp = require('child_process');
function handler(req, res) {
    const x = req.query.x;
    const holder = { get value() { return x; } };
    cp.execSync(holder.value);
    const curried = a => b => a + b;
    cp.execSync(curried(x)("ok"));
    const m = x.match(/(\d+)/);
    return m[1];
}
"#;
        let mut js_files = vec![parse_and_lower(0, "getter.js", "javascript", js_src)];
        let (_, js_hits) = solve_linked_workspace(&mut js_files);
        assert!(
            js_hits.iter().filter(|(_, h)| h.rule_id == 2).count() >= 2,
            "JS getter object and curried arrow `f(x)(y)` must propagate taint; hits = {js_hits:?}"
        );
        assert!(
            js_hits.iter().any(|(_, h)| h.rule_id == 22),
            "JS unguarded `x.match(...)[1]` must fire null-deref (rule 22); hits = {js_hits:?}"
        );

        // 6. Java 1-arg `map.get(k)` null deref TP vs `if (v != null)` TN
        let java_src = r#"
import java.util.Map;
public class NullCheck {
    public int bad(Map<String, String> m, String k) {
        String v = m.get(k);
        return v.length();
    }
    public int good(Map<String, String> m, String k) {
        String v = m.get(k);
        if (v != null) {
            return v.length();
        }
        return 0;
    }
}
"#;
        let mut java_files = vec![parse_and_lower(0, "NullCheck.java", "java", java_src)];
        let (j_linked, j_hits) = solve_linked_workspace(&mut java_files);
        let j_fid = |name: &str| {
            j_linked
                .func_locations
                .iter()
                .position(|&(fi, fn_i)| java_files[fi].functions[fn_i].name == name)
                .unwrap() as u32
        };
        assert!(
            j_hits
                .iter()
                .any(|(g, h)| *g == j_fid("bad") && h.rule_id == 22),
            "Java unguarded `map.get(k).length()` must fire rule 22; hits = {j_hits:?}"
        );
        assert!(
            !j_hits
                .iter()
                .any(|(g, h)| *g == j_fid("good") && h.rule_id == 22),
            "Java `if (v != null)` must clear rule 22; hits = {j_hits:?}"
        );
    }

    #[test]
    fn general_guard_fp_fixes_across_languages() {
        // 1. C fallback-reassignment + bitmask clamping `& 7` TN vs `& 15` TP
        let c_src = r#"
#include <stdlib.h>
#include <string.h>

void fallback_safe(char *argv[]) {
    const char *data = argv[1];
    if (strcmp(data, "alpha") != 0 && strcmp(data, "beta") != 0)
        data = "alpha";
    system(data);
}

int bitmask_safe(char *argv[]) {
    int table[8] = {0};
    int idx = atoi(argv[1]) & 7;
    return table[idx];
}

int bitmask_oob(char *argv[]) {
    int table[8] = {0};
    int idx = atoi(argv[1]) & 15;
    return table[idx];
}
"#;
        let mut c_files = vec![parse_and_lower(0, "guards.c", "c", c_src)];
        let (c_linked, c_hits) = solve_linked_workspace(&mut c_files);
        let c_fid = |name: &str| {
            c_linked
                .func_locations
                .iter()
                .position(|&(fi, fn_i)| c_files[fi].functions[fn_i].name == name)
                .unwrap() as u32
        };
        assert!(
            !c_hits
                .iter()
                .any(|(g, h)| *g == c_fid("fallback_safe") && h.rule_id == 2),
            "C fallback-reassignment `if (strcmp != 0 && strcmp != 0) data = \"alpha\"` must be safe; hits = {c_hits:?}"
        );
        assert!(
            !c_hits
                .iter()
                .any(|(g, h)| *g == c_fid("bitmask_safe") && h.rule_id == 27),
            "C bitmask `atoi(argv[1]) & 7` into `table[8]` must NOT fire CWE-125; hits = {c_hits:?}"
        );
        assert!(
            c_hits
                .iter()
                .any(|(g, h)| *g == c_fid("bitmask_oob") && h.rule_id == 27),
            "C bitmask `atoi(argv[1]) & 15` into `table[8]` MUST fire CWE-125; hits = {c_hits:?}"
        );

        // 2. C++ `std::regex_match(x, re) ? x : "default"` ternary guard TN
        let cpp_src = r#"
#include <regex>
#include <cstdlib>
void regex_ternary_safe(char *argv[]) {
    std::string x = argv[1];
    std::regex re("^[a-z0-9]+$");
    std::string safe = std::regex_match(x, re) ? x : "default";
    std::system(safe.c_str());
}
"#;
        let mut cpp_files = vec![parse_and_lower(0, "re_guard.cpp", "cpp", cpp_src)];
        let (_, cpp_hits) = solve_linked_workspace(&mut cpp_files);
        assert!(
            !cpp_hits.iter().any(|(_, h)| h.rule_id == 2),
            "C++ `std::regex_match(x, re) ? x : \"default\"` must be proven safe; hits = {cpp_hits:?}"
        );

        // 3. JS `/regex/.test(String(data))` + `Set.has(data)` with `throw new Error(...)` + chained HTML `.replace`
        let js_src = r#"
const cp = require('child_process');
const ALLOWED = new Set(["status", "uptime"]);

function setThrowGuard(req, res) {
    const data = req.query.cmd;
    if (!ALLOWED.has(String(data))) {
        throw new Error("forbidden");
    }
    cp.execSync(data);
}

function regexThrowGuard(req, res) {
    const data = req.query.cmd;
    if (!/^[a-z0-9]+$/.test(String(data))) {
        throw new Error("invalid");
    }
    cp.execSync(data);
}

function chainedHtmlEscape(req, res) {
    const raw = req.query.msg;
    const escaped = raw
        .replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace("\"", "&quot;");
    res.send(escaped);
}
"#;
        let mut js_files = vec![parse_and_lower(0, "guards.js", "javascript", js_src)];
        let (_, js_hits) = solve_linked_workspace(&mut js_files);
        assert!(
            js_hits.is_empty(),
            "JS Set.has/regex.test(String(data)) with `throw` and chained HTML `.replace` must produce 0 hits; hits = {js_hits:?}"
        );

        // 4. PHP `preg_match`/`in_array` unwrapping `(string)$data`
        //    Note: PHP PCRE `/^[a-z]+$/` without `/D` allows trailing `\n` (CMDi bypass!),
        //    whereas `/^[a-z]+$/D` (PCRE_DOLLAR_ENDONLY) strictly excludes `\n` and clears CMDi!
        let php_src = r#"<?php
$allowed = ['info', 'version'];
$data = $_GET['cmd'];
if (!preg_match('/^[a-z]+$/D', (string)$data)) {
    return;
}
system($data);

$data2 = $_GET['op'];
if (!in_array((string)$data2, $allowed, true)) {
    return;
}
system($data2);
"#;
        let mut php_files = vec![parse_and_lower(0, "php_guards.php", "php", php_src)];
        let (_, php_hits) = solve_linked_workspace(&mut php_files);
        assert!(
            !php_hits.iter().any(|(_, h)| h.rule_id == 2),
            "PHP `preg_match`/`in_array` unwrapping `(string)$data` must suppress CMDi; hits = {php_hits:?}"
        );

        // 5. Python `re.fullmatch(pat, str(data))` + `jsonschema.validate` in `try...except`
        let py_src = r#"
import re, os, jsonschema

def py_fullmatch_str(request):
    data = request.args.get("cmd")
    if not re.fullmatch(r"[a-z0-9]+", str(data)):
        return
    os.system(data)

def py_jsonschema_try(request):
    data = request.args.get("id")
    schema = {"type": "integer", "pattern": "^[0-9]+$"}
    try:
        jsonschema.validate(data, schema)
    except Exception:
        return
    os.system(data)
"#;
        let mut py_files = vec![parse_and_lower(0, "py_guards.py", "python", py_src)];
        let (_, py_hits) = solve_linked_workspace(&mut py_files);
        assert!(
            !py_hits.iter().any(|(_, h)| h.rule_id == 2),
            "Python `re.fullmatch(..., str(data))` and `jsonschema.validate` in `try...except` must be safe; hits = {py_hits:?}"
        );
    }

    #[test]
    fn kotlin_and_swift_flat_lowerer_precision_and_rules() {
        // 1. Kotlin: class field initializer, expr `if` guard, `Int`/`UUID` narrowing, `Exception` log TN,
        //    `TransformerFactory` XXE, `cookie.secure = false`, `X509TrustManager` + `HostnameVerifier`,
        //    `JWT.decode`, timing-unsafe `==`, ReDoS `(a+)+`, cleartext `http://` + `Authorization`.
        let kt_src = r#"
class SecurityController {
    val apiSecret = "superSecretKotlinApiKey9999999999"
    val safePattern = Regex("^[a-z0-9]+$")
    val allowed = setOf("alpha", "beta")

    @GetMapping("/safe")
    fun safeEndpoint(id: Int, tokenId: java.util.UUID, err: RuntimeException, raw: String) {
        stmt.executeQuery("SELECT * FROM items WHERE id = " + id + " AND tid = '" + tokenId + "'")
        logger.info(err)
        val safe1 = if (safePattern.matches(raw)) raw else "default"
        val safe2 = if (raw in allowed) raw else "default"
        Runtime.getRuntime().exec(safe1)
        Runtime.getRuntime().exec(safe2)
    }

    @GetMapping("/vuln")
    fun vulnEndpoint(raw: String, hmacHeader: String, expectedHmac: String) {
        val tf = TransformerFactory.newInstance()
        val tr = tf.newTransformer()
        tr.transform(src, res)

        val cookie = Cookie("sid", raw)
        cookie.secure = false

        val decoded = JWT.decode(raw)
        if (hmacHeader == expectedHmac) {
            return
        }

        val evilRe = Regex("(a+)+$")
        evilRe.matches(raw)

        val req = Request.Builder()
            .url("http://api.example.com/v1/secret")
            .header("Authorization", "Bearer " + raw)
    }

    fun checkServerTrusted(chain: Array<X509Certificate>, authType: String) {}
    val hv = HostnameVerifier { _, _ -> true }
}
"#;
        let mut kt_files = vec![parse_and_lower(
            0,
            "SecurityController.kt",
            "kotlin",
            kt_src,
        )];
        let (kt_linked, kt_hits) = solve_linked_workspace(&mut kt_files);
        let kt_fid = |name: &str| {
            kt_linked
                .func_locations
                .iter()
                .position(|&(fi, fn_i)| kt_files[fi].functions[fn_i].name == name)
                .unwrap() as u32
        };
        let kt_direct = &kt_files[0].direct_findings;

        // Precision TNs on `safeEndpoint`:
        assert!(
            !kt_hits
                .iter()
                .any(|(g, h)| *g == kt_fid("safeEndpoint") && matches!(h.rule_id, 1 | 2 | 13)),
            "Kotlin Int/UUID narrowing, Exception log exclusion, and expr `if` guards must produce 0 SQLi/CMDi/LogI hits; hits = {kt_hits:?}"
        );
        // Recall TPs on `vulnEndpoint` + class field + TLS bypass:
        assert!(
            kt_direct.iter().any(|f| f.rule_id == 21),
            "Kotlin class-level field secret must fire rule 21; direct = {kt_direct:?}"
        );
        assert!(
            kt_hits
                .iter()
                .any(|(g, h)| *g == kt_fid("vulnEndpoint") && h.rule_id == 7),
            "Kotlin unhardened `TransformerFactory.newTransformer().transform()` must fire XXE (rule 7); hits = {kt_hits:?}"
        );
        assert!(
            kt_direct.iter().any(|f| f.rule_id == 20),
            "Kotlin `cookie.secure = false` must fire rule 20; direct = {kt_direct:?}"
        );
        assert!(
            kt_direct.iter().filter(|f| f.rule_id == 19).count() >= 3,
            "Kotlin empty `checkServerTrusted`, `HostnameVerifier {{ true }}`, and `JWT.decode` must fire rule 19; direct = {kt_direct:?}"
        );
        assert!(
            kt_direct.iter().any(|f| f.rule_id == 16),
            "Kotlin timing-unsafe `hmacHeader == expectedHmac` must fire rule 16; direct = {kt_direct:?}"
        );
        assert!(
            kt_hits
                .iter()
                .any(|(g, h)| *g == kt_fid("vulnEndpoint") && h.rule_id == 37),
            "Kotlin ReDoS `Regex(\"(a+)+$\").matches(raw)` must fire rule 37; hits = {kt_hits:?}"
        );
        assert!(
            kt_direct.iter().any(|f| f.rule_id == 36),
            "Kotlin cleartext `http://` + `Authorization` header must fire rule 36; direct = {kt_direct:?}"
        );

        // 2. Swift: class field secret, ternary guard, `Int`/`UUID` narrowing, `setValue(..., forHTTPHeaderField:)`
        //    not polluting SSRF, `Data(contentsOf: URL(string: tainted))` SSRF (rule 5),
        //    `requiresSecureCoding = false` (rule 6), cleartext `http://` + `Authorization` (rule 36) vs localhost TN.
        let sw_src = r#"
struct ApiService {
    let apiKey = "superSecretSwiftApiKey1234567890"
    let allowed = ["safe1", "safe2"]

    func safeHandler(req: Request, count: Int, id: UUID) {
        let raw = req.query["q"]
        let safe = allowed.contains(raw) ? raw : "default"
        let proc = Process()
        proc.launchPath = "/bin/sh"
        proc.arguments = ["-c", safe]
        proc.launch()

        let baseUrl = URL(string: "https://api.example.com/v1")!
        var r = URLRequest(url: baseUrl)
        r.setValue(raw, forHTTPHeaderField: "X-Trace-Id")
        let _ = Data(contentsOf: r)

        let localUrl = URL(string: "http://localhost:8080/health")!
        var lr = URLRequest(url: localUrl)
        lr.setValue("Bearer tok", forHTTPHeaderField: "Authorization")
    }

    func vulnHandler(req: Request) {
        let target = req.query["url"]
        let u = URL(string: target)!
        let _ = try Data(contentsOf: u)

        let unarchiver = NSKeyedUnarchiver(forReadingWith: blob)
        unarchiver.requiresSecureCoding = false

        let httpUrl = URL(string: "http://remote.example.com/api")!
        var hr = URLRequest(url: httpUrl)
        hr.setValue("Bearer secret", forHTTPHeaderField: "Authorization")
    }
}
"#;
        let mut sw_files = vec![parse_and_lower(0, "ApiService.swift", "swift", sw_src)];
        let (sw_linked, sw_hits) = solve_linked_workspace(&mut sw_files);
        let sw_fid = |name: &str| {
            sw_linked
                .func_locations
                .iter()
                .position(|&(fi, fn_i)| sw_files[fi].functions[fn_i].name == name)
                .unwrap() as u32
        };
        let sw_direct = &sw_files[0].direct_findings;

        assert!(
            !sw_hits
                .iter()
                .any(|(g, h)| *g == sw_fid("safeHandler") && matches!(h.rule_id, 2 | 5)),
            "Swift ternary guard and `setValue(..., forHTTPHeaderField:)` must NOT fire CMDi/SSRF; hits = {sw_hits:?}"
        );
        assert!(
            sw_direct.iter().any(|f| f.rule_id == 21),
            "Swift struct-level field secret must fire rule 21; direct = {sw_direct:?}"
        );
        assert!(
            sw_hits
                .iter()
                .any(|(g, h)| *g == sw_fid("vulnHandler") && h.rule_id == 5),
            "Swift `Data(contentsOf: URL(string: target))` must fire SSRF (rule 5); hits = {sw_hits:?}"
        );
        assert!(
            sw_direct.iter().any(|f| f.rule_id == 6),
            "Swift `unarchiver.requiresSecureCoding = false` must fire Deser (rule 6); direct = {sw_direct:?}"
        );
        assert_eq!(
            sw_direct.iter().filter(|f| f.rule_id == 36).count(),
            1,
            "Swift cleartext `http://remote.example.com` + `Authorization` must fire rule 36 once (excluding localhost); direct = {sw_direct:?}"
        );
    }

    #[test]
    fn csharp_infra_params_and_sqlcommand_constructor_precision() {
        let cs_src = r#"
using System.Data.SqlClient;
using System.Threading;
using Microsoft.Extensions.Logging;

public class UserRepository {
    [HttpGet]
    public void SafeLookup(SqlConnection dbConn, ILogger<UserRepository>? logger, CancellationToken ct, string userId) {
        var cmd = new SqlCommand("SELECT * FROM users WHERE id = @id", dbConn);
        cmd.Parameters.AddWithValue("@id", userId);
        cmd.ExecuteReader();
    }

    [HttpGet]
    public void UnsafeLookup(SqlConnection dbConn, string userId) {
        var cmd = new SqlCommand("SELECT * FROM users WHERE id = '" + userId + "'", dbConn);
        cmd.ExecuteReader();
    }
}
"#;
        let mut files = vec![parse_and_lower(0, "UserRepository.cs", "csharp", cs_src)];
        let (linked, hits) = solve_linked_workspace(&mut files);
        let fid = |name: &str| {
            linked
                .func_locations
                .iter()
                .position(|&(fi, fn_i)| files[fi].functions[fn_i].name == name)
                .unwrap() as u32
        };

        assert!(
            !hits.iter().any(|(g, _)| *g == fid("SafeLookup")),
            "C# parameterized `new SqlCommand(\"... @id\", dbConn)` with trusted infra params must produce ZERO findings; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("UnsafeLookup") && h.rule_id == 1),
            "C# concatenated `new SqlCommand(\"SELECT ... \" + userId, dbConn)` must fire SQLi (rule 1); hits = {hits:?}"
        );
    }

    #[test]
    fn php_filter_sanitize_full_special_chars_xss_vs_xpath_precision() {
        let php_src = r#"<?php
function safe_html_out() {
    $raw = $_GET['name'];
    $clean = filter_var($raw, FILTER_SANITIZE_FULL_SPECIAL_CHARS);
    echo $clean;
}

function unsafe_xpath_after_html_filter($doc) {
    $raw = $_GET['id'];
    $clean = filter_var($raw, FILTER_SANITIZE_FULL_SPECIAL_CHARS);
    $xp = new DOMXPath($doc);
    $query = sprintf("//u[@id='%s']", $clean);
    return $xp->query($query);
}

function safe_xpath_after_int_filter($doc) {
    $raw = $_GET['id'];
    $clean = filter_var($raw, FILTER_VALIDATE_INT);
    $xp = new DOMXPath($doc);
    $query = sprintf("//u[@id='%s']", $clean);
    return $xp->query($query);
}
?>"#;
        let mut files = vec![parse_and_lower(0, "handler.php", "php", php_src)];
        let (linked, hits) = solve_linked_workspace(&mut files);
        let fid = |name: &str| {
            linked
                .func_locations
                .iter()
                .position(|&(fi, fn_i)| files[fi].functions[fn_i].name == name)
                .unwrap() as u32
        };

        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("safe_html_out") && h.rule_id == 3),
            "PHP `FILTER_SANITIZE_FULL_SPECIAL_CHARS` must clear XSS (rule 3); hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("unsafe_xpath_after_html_filter") && h.rule_id == 9),
            "PHP `FILTER_SANITIZE_FULL_SPECIAL_CHARS` must STILL fire XPathI (rule 9) on single-quoted `sprintf(\"//u[@id='%s']\", $clean)`; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("safe_xpath_after_int_filter") && h.rule_id == 9),
            "PHP `FILTER_VALIDATE_INT` must still clear XPathI (rule 9); hits = {hits:?}"
        );
    }

    #[test]
    fn python_local_imports_make_response_tuple_and_eval_string_literal_guard() {
        let py_src = r#"
from flask import Flask, request, make_response

app = Flask(__name__)

@app.route("/lazy")
def lazy_route():
    import pkg.helper
    from pkg.tools import fmt
    return fmt(pkg.helper.get_msg())

@app.route("/hdr-safe")
def tuple_header_only_tainted():
    user = request.args.get("h")
    return make_response(("ok", {"X-H": user}))

@app.route("/body-unsafe")
def tuple_body_tainted():
    user = request.args.get("b")
    return make_response((user, {"X-H": "ok"}))

@app.route("/eval-safe-sq")
def eval_guarded_single_quote():
    s = request.args.get("expr")
    if not s.startswith("'") or not s.endswith("'") or "'" in s[1:-1]:
        return "invalid"
    return str(eval(s))

@app.route("/eval-safe-dq")
def eval_guarded_double_quote():
    s = request.args.get("expr")
    if not s.startswith('"') or not s.endswith('"') or '"' in s[1:-1]:
        raise ValueError("invalid")
    return str(eval(s))

@app.route("/eval-safe-escaped-sq")
def eval_guarded_escaped_single_quote():
    s = request.args.get("expr")
    if not s.startswith('\'') or not s.endswith('\'') or '\'' in s[1:-1]:
        return "invalid"
    return str(eval(s))

@app.route("/eval-unsafe-incomplete")
def eval_incomplete_guard():
    s = request.args.get("expr")
    if not s.startswith("'") or not s.endswith("'"):
        return "invalid"
    return str(eval(s))

@app.route("/eval-unsafe-no-exit")
def eval_non_exiting_guard():
    s = request.args.get("expr")
    if not s.startswith("'") or not s.endswith("'") or "'" in s[1:-1]:
        pass
    return str(eval(s))
"#;
        let lowered = parse_and_lower(0, "app.py", "python", py_src);
        assert!(
            lowered
                .imports
                .iter()
                .any(|i| i.module_path == "pkg.helper"),
            "Python function-local `import pkg.helper` must be recorded in `file.imports`; imports = {:?}",
            lowered.imports
        );
        assert!(
            lowered.imports.iter().any(|i| i.module_path == "pkg.tools"),
            "Python function-local `from pkg.tools import fmt` must be recorded in `file.imports`; imports = {:?}",
            lowered.imports
        );

        let mut files = vec![lowered];
        let (linked, hits) = solve_linked_workspace(&mut files);
        let fid = |name: &str| {
            linked
                .func_locations
                .iter()
                .position(|&(fi, fn_i)| files[fi].functions[fn_i].name == name)
                .unwrap() as u32
        };

        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("tuple_header_only_tainted") && h.rule_id == 3),
            "Flask `make_response((\"ok\", {{'X-H': tainted}}))` must produce 0 XSS findings; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("tuple_body_tainted") && h.rule_id == 3),
            "Flask `make_response((tainted, {{'X-H': 'ok'}}))` must fire XSS (rule 3); hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("eval_guarded_single_quote") && h.rule_id == 10),
            "Python single-quoted string-literal guard with `return` must clear `eval(s)` CodeI; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("eval_guarded_double_quote") && h.rule_id == 10),
            "Python double-quoted string-literal guard with `raise` must clear `eval(s)` CodeI; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("eval_guarded_escaped_single_quote") && h.rule_id == 10),
            "Python escaped-single-quote guard must clear `eval(s)` CodeI; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("eval_incomplete_guard") && h.rule_id == 10),
            "Incomplete guard missing interior quote check must still fire `eval(s)` CodeI; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("eval_non_exiting_guard") && h.rule_id == 10),
            "Non-exiting guard (`pass`) must still fire `eval(s)` CodeI; hits = {hits:?}"
        );
    }

    #[test]
    fn c_const_int_expr_long_nonconst_no_exponential_blowup() {
        let src = r#"
void process(int *a, int n) {
    for (int i = n - 1 + 2 - 3 + 4 - 5 + 6 - 7 + 8 - 9 + 10 - 11 + 12 - 13 + 14 - 15 + 16 - 17; i >= 0; --i) {
        a[i] = i;
    }
}
"#;
        let start = std::time::Instant::now();
        let lowered = parse_and_lower(0, "loop_expr.c", "c", src);
        assert!(
            !lowered.functions.is_empty(),
            "C function should lower cleanly"
        );
        assert!(
            start.elapsed() < std::time::Duration::from_secs(1),
            "long non-constant C expression in loop must lower in milliseconds, took {:?}",
            start.elapsed()
        );
    }

    #[test]
    fn mnet_v3_graph_buckets_exact_indices() {
        let call = CallFeatureInput {
            callee_name: "verify_invariant",
            receiver_raw: "engine",
            receiver_type: "Engine",
            arg_count: 1,
            lang: "c",
            ..Default::default()
        };

        // Without repo graph context, buckets 512..768 MUST all be absent and 0..512 bit-identical.
        let iso = extract_callsite_and_graph_features(&call, None);
        assert_eq!(iso, extract_callsite_features(&call));
        assert!(iso.iter().all(|&b| b < 512));

        // 1. Assertion macro + null-cmp arg + tiny body + recursive + branch + loop
        let g_assert = GraphContextFeatures {
            in_degree: 32,
            out_degree: 8,
            ret_used_sites: 12,
            null_checked_sites: 11, // 91.7% >= 0.85
            in_condition_ratio: 0.75,
            const_arg_ratio: 0.90,
            tainted_arg_ratio: 0.75,
            has_body: true,
            is_macro_def: true,
            body_has_noreturn_on_param_guard: true,
            body_has_direct_sink: false,
            body_has_external_source: false,
            body_has_loop: true,
            body_has_branch: true,
            body_inst_count: 6,
            is_recursive: true,
            has_http_caller: false,
            has_internal_caller: true,
            is_method_on_class: true,
            returns_bool_or_void: true,
            call_has_null_cmp_arg: true,
            clears_single_quote: true,
            clears_double_quote: true,
            clears_angle_brackets: true,
            clears_shell_meta: true,
            clears_path_sep: true,
            clears_crlf: true,
            clears_non_alnum: true,
            param_to_ret_taint_preserved: true,
            param_to_ret_sanitized: true,
            param_typestate_out_set: true,
            body_has_regex_or_replace: true,
            body_has_alloc_ret: true,
        };
        let feats = extract_callsite_and_graph_features(&call, Some(&g_assert));
        let has = |b: u16| feats.binary_search(&b).is_ok();
        for &expected in &[
            512, 514, 515, 516, 517, 518, 519, // in_degree >= 1..32
            521, 522, 523, // out_degree >= 1..8
            524, 525, 526, 529, 530, 531, 532, // ret_used + null_check >= 0.25..0.85
            533, 534, 535, // in_condition >= 0.25..0.75
            536, 537, 538, 539, // const_arg >= 0.25..0.90
            541, 542, 543, // tainted_arg >= 0.25..0.75
            544, 545, 546, 549, 550, 551, 554, 556, 557, 558, 559, // body CFG + macro
            560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, // lattice
            572, 573, 577, 580, 581, 582, 583, 584, 585, 586, // pairwise
        ] {
            assert!(has(expected), "missing expected graph bucket {expected}");
        }
        for &absent in &[
            513, 520, 527, 528, 540, 547, 548, 552, 553, 555, 574, 575, 578, 579,
        ] {
            assert!(!has(absent), "unexpected graph bucket {absent} set");
        }

        // 2. Internal framework sink wrapper + zero null-checks + medium body
        let g_wrapper = GraphContextFeatures {
            in_degree: 4,
            out_degree: 0,
            ret_used_sites: 8,
            null_checked_sites: 0,
            const_arg_ratio: 0.80,
            tainted_arg_ratio: 0.0,
            has_body: true,
            body_has_direct_sink: true,
            body_has_external_source: false,
            body_inst_count: 20,
            has_http_caller: false,
            has_internal_caller: true,
            is_method_on_class: true,
            ..Default::default()
        };
        let fw = extract_callsite_and_graph_features(&call, Some(&g_wrapper));
        for &b in &[
            512, 514, 515, 516, 520, 524, 525, 527, 528, 540, 547, 552, 556, 557, 574, 575, 576,
            578, 579, 591,
        ] {
            assert!(
                fw.binary_search(&b).is_ok(),
                "missing wrapper bucket {b}; got {fw:?}"
            );
        }
        assert!(fw.binary_search(&588).is_err());
        assert!(fw.binary_search(&589).is_err());

        // 3. Large HTTP-reachable sink + direct external source + dead class method (in_degree==0)
        let g_http = GraphContextFeatures {
            in_degree: 0,
            has_body: true,
            body_has_direct_sink: true,
            body_has_external_source: true,
            body_inst_count: 55,
            has_http_caller: true,
            has_internal_caller: false,
            is_method_on_class: true,
            ..Default::default()
        };
        let fh = extract_callsite_and_graph_features(&call, Some(&g_http));
        for &b in &[513, 547, 548, 553, 555, 587, 588, 589] {
            assert!(fh.binary_search(&b).is_ok(), "missing http bucket {b}");
        }
        assert!(fh.binary_search(&590).is_err());

        let g_unreferenced_method = GraphContextFeatures {
            in_degree: 0,
            has_body: true,
            body_has_direct_sink: true,
            body_has_external_source: false,
            is_method_on_class: true,
            ..Default::default()
        };
        let fu = extract_callsite_and_graph_features(&call, Some(&g_unreferenced_method));
        assert!(fu.binary_search(&590).is_ok(), "expected bucket 590");
    }

    #[test]
    fn mnet_v3_config_secret_buckets_exact_indices() {
        // 1. Enum keyword in high-frequency uppercase repo column
        let enum_stats = ConfigSecretFeatures {
            repo_key_freq: 25,
            repo_all_upper_ratio: 0.96,
            repo_mean_entropy: 2.3,
            repo_std_entropy: 0.2,
            entropy_zscore: 0.1,
            repo_unique_ratio: 0.20,
        };
        let enum_feats =
            extract_config_secret_features(&["mode"], &["schema"], "STRICT_MODE", &enum_stats);
        let has_enum = |b: u16| enum_feats.binary_search(&b).is_ok();
        let expected_kt = (mnet::fnv1a_32(b"kt:mode") % 128) as u16;
        let expected_ks = (mnet::fnv1a_32(b"ks:schema") % 128) as u16;
        assert!(has_enum(expected_kt));
        assert!(has_enum(expected_ks));
        for &b in &[
            129, 130, 131, 137, 138, 139, 142, 143, 144, 145, 149, 150, 152, 154, 157, 166, 169,
            175, 176,
        ] {
            assert!(has_enum(b), "missing enum bucket {b}; feats={enum_feats:?}");
        }

        // 2. High-entropy prefixed secret token outlier
        let secret_stats = ConfigSecretFeatures {
            repo_key_freq: 10,
            repo_all_upper_ratio: 0.1,
            repo_mean_entropy: 2.2,
            repo_std_entropy: 0.4,
            entropy_zscore: 3.8,
            repo_unique_ratio: 0.90,
        };
        let tok_val = "tok_live_9aB3cD4eF5gH6iJ7kL8mN9oP0qR1sT2u";
        let sec_feats =
            extract_config_secret_features(&["api", "token"], &["auth"], tok_val, &secret_stats);
        let has_sec = |b: u16| sec_feats.binary_search(&b).is_ok();
        for &b in &[
            129, 130, 131, 132, 133, 134, // entropy >= 4.5
            137, 138, // freq >= 5
            145, 146, 147, 148, 151, // zscore >= 3.5 + unique >= 0.85
            154, 155, 156, 157, 158, 160, 161,
            165, // mixed case+digit, token shape, prefix delim, compound key
            169, 170, 171, 172, 173, // len >= 32
            177, 178, 179, 181, // pairwise secret interactions
        ] {
            assert!(has_sec(b), "missing secret bucket {b}; feats={sec_feats:?}");
        }

        // 3. Template / env-var placeholder, PEM header, hex string, single dictionary word
        let single_stats = ConfigSecretFeatures {
            repo_key_freq: 1,
            repo_unique_ratio: 1.0,
            ..Default::default()
        };
        let tpl_feats = extract_config_secret_features(
            &["api", "key"],
            &[],
            "${API_SECRET_KEY}",
            &single_stats,
        );
        assert!(tpl_feats.binary_search(&136).is_ok());
        assert!(tpl_feats.binary_search(&162).is_ok());
        assert!(tpl_feats.binary_search(&178).is_err());

        let pem_feats = extract_config_secret_features(
            &["private", "key"],
            &[],
            "-----BEGIN RSA PRIVATE KEY-----\nMIIEowIBAAKCAQEAn...",
            &single_stats,
        );
        assert!(pem_feats.binary_search(&167).is_ok());
        assert!(pem_feats.binary_search(&182).is_ok());
        assert!(pem_feats.binary_search(&174).is_ok()); // len >= 48

        let hex_feats = extract_config_secret_features(
            &["signing", "key"],
            &[],
            "0123456789abcdef0123456789abcdef",
            &single_stats,
        );
        assert!(hex_feats.binary_search(&159).is_ok());
        assert!(hex_feats.binary_search(&183).is_ok());

        let dict_feats = extract_config_secret_features(&["key"], &[], "example", &single_stats);
        assert!(dict_feats.binary_search(&164).is_ok());
        assert!(dict_feats.binary_search(&168).is_ok()); // len < 8
        assert!(dict_feats.binary_search(&180).is_ok());
    }

    #[test]
    fn repo_context_discovers_assertion_macro_orm_wrapper_and_null_contracts() {
        // 1. C workspace with synthetic noreturn assertion macro + nullable (90%) vs nonnull (0%) callees
        let c_src = r#"
#include <stdlib.h>
#define my_check(e) ((e)?(void)0:(fail_now(),abort()))

void fail_now(void) {
    abort();
}

int *find_maybe(int k) {
    if (k > 0) return (int*)malloc(sizeof(int));
    return NULL;
}

int *always_ready(int k) {
    return (int*)malloc(sizeof(int));
}

int caller_checked_sites(int k) {
    int sum = 0;
    int *a = find_maybe(k); if (a != NULL) { sum += *a; }
    int *b = find_maybe(k); if (b != NULL) { sum += *b; }
    int *c = find_maybe(k); if (c != NULL) { sum += *c; }
    int *d = find_maybe(k); if (d != NULL) { sum += *d; }
    int *e = find_maybe(k); if (e != NULL) { sum += *e; }
    int *f = find_maybe(k); if (f != NULL) { sum += *f; }
    int *g = find_maybe(k); if (g != NULL) { sum += *g; }
    int *h = find_maybe(k); if (h != NULL) { sum += *h; }
    int *i = find_maybe(k); if (i != NULL) { sum += *i; }
    int *j = find_maybe(k); sum += *j;

    int *u0 = always_ready(k); sum += *u0;
    int *u1 = always_ready(k); sum += *u1;
    int *u2 = always_ready(k); sum += *u2;
    int *u3 = always_ready(k); sum += *u3;
    int *u4 = always_ready(k); sum += *u4;
    int *u5 = always_ready(k); sum += *u5;
    int *u6 = always_ready(k); sum += *u6;
    int *u7 = always_ready(k); sum += *u7;

    my_check(a != NULL);
    my_check(b != NULL);
    my_check(c != NULL);
    return sum;
}
"#;
        let mut c_files = vec![parse_and_lower(0, "core.c", "c", c_src)];
        let c_linked = link_workspace(&mut c_files);
        let c_summaries = vec![maple_abi::MapleFuncSummary::default(); c_linked.total_functions];
        let c_ctx = analyze_repo_graph_context(&c_files, &c_linked, &c_summaries, &[c_src]);

        // Verify synthetic noreturn assertion macro auto-discovery (zero hardcoded macro names!)
        let macro_f = c_ctx
            .features_for_macro("my_check")
            .expect("must discover #define my_check");
        assert!(macro_f.is_macro_def);
        assert!(macro_f.has_body);
        assert!(macro_f.body_has_noreturn_on_param_guard);
        assert!(macro_f.call_has_null_cmp_arg);
        assert_eq!(macro_f.in_degree, 3);
        let macro_buckets = extract_callsite_and_graph_features(
            &CallFeatureInput {
                callee_name: "my_check",
                lang: "c",
                arg_count: 1,
                ..Default::default()
            },
            Some(macro_f),
        );
        for &b in &[512, 545, 546, 559, 572, 573, 586] {
            assert!(
                macro_buckets.binary_search(&b).is_ok(),
                "expected macro assertion bucket {b} in {macro_buckets:?}"
            );
        }

        // Verify 90% null-checked callee vs 0% null-checked callee
        let find_gid = c_files[0]
            .functions
            .iter()
            .find(|f| f.name == "find_maybe")
            .unwrap()
            .func_id;
        let always_gid = c_files[0]
            .functions
            .iter()
            .find(|f| f.name == "always_ready")
            .unwrap()
            .func_id;
        let find_f = c_ctx.features_for_func(find_gid).unwrap();
        let always_f = c_ctx.features_for_func(always_gid).unwrap();
        assert_eq!(find_f.ret_used_sites, 10);
        assert_eq!(find_f.null_checked_sites, 9);
        assert_eq!(always_f.ret_used_sites, 8);
        assert_eq!(always_f.null_checked_sites, 0);

        let find_buckets =
            extract_callsite_and_graph_features(&CallFeatureInput::default(), Some(find_f));
        assert!(find_buckets.binary_search(&531).is_ok()); // >= 0.70
        assert!(find_buckets.binary_search(&532).is_ok()); // >= 0.85
        assert!(find_buckets.binary_search(&577).is_ok()); // nullable contract interaction

        let always_buckets =
            extract_callsite_and_graph_features(&CallFeatureInput::default(), Some(always_f));
        assert!(always_buckets.binary_search(&527).is_ok()); // == 0.0
        assert!(always_buckets.binary_search(&528).is_ok()); // < 0.15
        assert!(always_buckets.binary_search(&578).is_ok());
        assert!(always_buckets.binary_search(&579).is_ok()); // nonnull contract interaction

        // 2. Python internal storage/ORM sink wrapper (in_degree >= 2, !has_http_caller) vs HTTP-reachable sink + Pass 1 sanitizer charset
        let py_src = r#"
import html

class StorageDriver:
    def run_internal_sql(self, expr):
        q = "SELECT * FROM items WHERE k = " + expr
        cursor.execute(q)

    def caller_alpha(self):
        self.run_internal_sql("alpha")

    def caller_beta(self):
        self.run_internal_sql("beta")

    def run_http_sql(self, expr):
        q = "SELECT * FROM items WHERE k = " + expr
        cursor.execute(q)

    def clean_markup(self, s):
        return html.escape(s)

@app.get("/search")
def route_search(q):
    drv = StorageDriver()
    drv.run_http_sql(q)
"#;
        let mut py_files = vec![parse_and_lower(0, "storage.py", "python", py_src)];
        let py_linked = link_workspace(&mut py_files);
        let mut py_summaries =
            vec![maple_abi::MapleFuncSummary::default(); py_linked.total_functions];
        let mut scratch = maple_runtime::SolverScratch::new();
        for &gid in &py_linked.topo_order {
            let (fi, li) = py_linked.func_locations[gid];
            let f = &py_files[fi].functions[li];
            if !f.blocks.is_empty() && f.num_vars > 0 {
                let mut out_sum = maple_abi::MapleFuncSummary::default();
                let _ = maple_runtime::solve_cfg_summary_only_with_masks(
                    &f.blocks,
                    &f.insts,
                    f.num_vars as usize,
                    &py_summaries,
                    &f.charset_masks,
                    64,
                    &mut scratch,
                    Some(&mut out_sum),
                );
                py_summaries[gid] = out_sum;
            }
        }
        let py_ctx = analyze_repo_graph_context(&py_files, &py_linked, &py_summaries, &[py_src]);

        let internal_gid = py_files[0]
            .functions
            .iter()
            .find(|f| f.name == "run_internal_sql")
            .unwrap()
            .func_id;
        let http_gid = py_files[0]
            .functions
            .iter()
            .find(|f| f.name == "run_http_sql")
            .unwrap()
            .func_id;
        let clean_gid = py_files[0]
            .functions
            .iter()
            .find(|f| f.name == "clean_markup")
            .unwrap()
            .func_id;

        let internal_f = py_ctx.features_for_func(internal_gid).unwrap();
        assert!(internal_f.body_has_direct_sink);
        assert!(internal_f.in_degree >= 2);
        assert!(internal_f.has_internal_caller);
        assert!(!internal_f.has_http_caller);
        assert!(!internal_f.body_has_external_source);
        assert!(internal_f.is_method_on_class);
        assert_eq!(internal_f.tainted_arg_ratio, 0.0);
        let internal_buckets =
            extract_callsite_and_graph_features(&CallFeatureInput::default(), Some(internal_f));
        assert!(internal_buckets.binary_search(&574).is_ok());
        assert!(internal_buckets.binary_search(&575).is_ok());
        assert!(internal_buckets.binary_search(&576).is_ok());

        let http_f = py_ctx.features_for_func(http_gid).unwrap();
        assert!(http_f.body_has_direct_sink);
        assert!(http_f.has_http_caller);
        let http_buckets =
            extract_callsite_and_graph_features(&CallFeatureInput::default(), Some(http_f));
        assert!(http_buckets.binary_search(&589).is_ok());
        assert!(http_buckets.binary_search(&574).is_err());

        let clean_f = py_ctx.features_for_func(clean_gid).unwrap();
        assert!(clean_f.clears_angle_brackets);
        assert!(clean_f.clears_single_quote);
        assert!(clean_f.param_to_ret_sanitized);
        let clean_buckets =
            extract_callsite_and_graph_features(&CallFeatureInput::default(), Some(clean_f));
        assert!(clean_buckets.binary_search(&560).is_ok());
        assert!(clean_buckets.binary_search(&562).is_ok());
        assert!(clean_buckets.binary_search(&568).is_ok());
        assert!(clean_buckets.binary_search(&580).is_ok());
    }

    #[test]
    fn repo_config_distribution_entropy_zscore_and_enum_vs_outlier() {
        assert!((shannon_entropy("aaaa") - 0.0).abs() < 1e-9);
        assert!((shannon_entropy("ab") - 1.0).abs() < 1e-9);
        assert!((shannon_entropy("abcd") - 2.0).abs() < 1e-9);

        let mut dist = RepoConfigDistribution::new();
        let enum_values = ["ALPHA_ONE", "BETA_TWO", "GAMMA_MODE", "DELTA_OPT"];
        for i in 0..20 {
            dist.add_observation("token", enum_values[i % enum_values.len()]);
        }
        let outlier = "a9X2kLm8Qp4Zr7Wv1Bn5Ct6Dy3Ef0Gh";
        dist.add_observation("token", outlier);

        assert_eq!(dist.key_count("TOKEN"), 21);
        assert_eq!(dist.total_observations(), 21);

        let enum_stats = dist.stats_for("token", "ALPHA_ONE");
        assert_eq!(enum_stats.repo_key_freq, 21);
        assert!(enum_stats.repo_all_upper_ratio >= 0.95);
        assert!(enum_stats.repo_unique_ratio <= 0.30);
        assert!(enum_stats.entropy_zscore <= 0.5);

        let outlier_stats = dist.stats_for("token", outlier);
        assert!(
            outlier_stats.entropy_zscore >= 3.5,
            "expected >= 3.5 sigma outlier, got z={}",
            outlier_stats.entropy_zscore
        );

        let enum_feats = extract_config_secret_features(&["token"], &[], "ALPHA_ONE", &enum_stats);
        assert!(enum_feats.binary_search(&144).is_ok()); // all_upper >= 0.95
        assert!(enum_feats.binary_search(&149).is_ok()); // zscore <= 0.5
        assert!(enum_feats.binary_search(&150).is_ok()); // unique_ratio <= 0.30
        assert!(enum_feats.binary_search(&175).is_ok()); // enum interaction

        let outlier_feats =
            extract_config_secret_features(&["token"], &[], outlier, &outlier_stats);
        assert!(outlier_feats.binary_search(&148).is_ok()); // zscore >= 3.5
        assert!(outlier_feats.binary_search(&158).is_ok()); // mixed case + digit
        assert!(outlier_feats.binary_search(&177).is_ok());
        assert!(outlier_feats.binary_search(&179).is_ok());
    }

    #[test]
    fn mnet_v3_assembly_infer_int8_768x32x28_and_256x32x3() {
        // 1. Synthetic MNET0003 Graph + Structural model (768 -> 32 -> 28)
        let input_dim = maple_abi::MAPLE_MNET_V3_INPUT_DIM as usize;
        let hidden_dim = maple_abi::MAPLE_MNET_HIDDEN_DIM as usize;
        let num_classes = maple_abi::MAPLE_MNET_V3_NUM_CLASSES as usize;

        let mut w1 = vec![0i8; input_dim * hidden_dim];
        let b1 = [0i32; maple_abi::MAPLE_MNET_HIDDEN_DIM as usize];
        let mut w2 = vec![0i8; num_classes * hidden_dim];
        let b2 = vec![0i32; num_classes];

        // Wire dedicated hidden units 0..4 to our 4 new graph buckets -> 4 new classes (24..28)
        w1[572 * hidden_dim] = 100; // bucket 572 -> h[0] -> AssertionGuard (24)
        w2[maple_abi::MNET_CLS_ASSERTION_GUARD * hidden_dim] = 50;

        w1[574 * hidden_dim + 1] = 100; // bucket 574 -> h[1] -> FrameworkSinkWrapper (25)
        w2[maple_abi::MNET_CLS_FRAMEWORK_SINK_WRAPPER * hidden_dim + 1] = 50;

        w1[577 * hidden_dim + 2] = 100; // bucket 577 -> h[2] -> NullableContract (26)
        w2[maple_abi::MNET_CLS_NULLABLE_CONTRACT * hidden_dim + 2] = 50;

        w1[579 * hidden_dim + 3] = 100; // bucket 579 -> h[3] -> NonnullContract (27)
        w2[maple_abi::MNET_CLS_NONNULL_CONTRACT * hidden_dim + 3] = 50;

        let blob = mnet::serialize_mnet_v3_bytes(
            maple_abi::MAPLE_MNET_V3_INPUT_DIM,
            maple_abi::MAPLE_MNET_V3_NUM_CLASSES,
            0,
            &w1,
            &b1,
            &w2,
            &b2,
        )
        .expect("serialize MNET0003 768->32->28");
        let model = parse_mnet_dynamic_bytes(&blob).expect("parse MNET0003 768->32->28");
        assert_eq!(model.input_dim, 768);
        assert_eq!(model.num_classes, 28);

        let dummy_call = CallFeatureInput {
            callee_name: "opaque_fn",
            lang: "c",
            ..Default::default()
        };

        let r_assert = infer_graph_role_with_model(
            &model,
            &dummy_call,
            Some(&GraphContextFeatures {
                in_degree: 2,
                is_macro_def: true,
                body_has_noreturn_on_param_guard: true,
                ..Default::default()
            }),
        );
        assert_eq!(r_assert, Some(InferredGraphRole::AssertionGuard));

        let r_wrap = infer_graph_role_with_model(
            &model,
            &dummy_call,
            Some(&GraphContextFeatures {
                in_degree: 3,
                has_internal_caller: true,
                body_has_direct_sink: true,
                ..Default::default()
            }),
        );
        assert_eq!(r_wrap, Some(InferredGraphRole::FrameworkSinkWrapper));

        let r_null = infer_graph_role_with_model(
            &model,
            &dummy_call,
            Some(&GraphContextFeatures {
                ret_used_sites: 10,
                null_checked_sites: 9,
                ..Default::default()
            }),
        );
        assert_eq!(r_null, Some(InferredGraphRole::NullableContract));

        let r_nonnull = infer_graph_role_with_model(
            &model,
            &dummy_call,
            Some(&GraphContextFeatures {
                ret_used_sites: 10,
                null_checked_sites: 0,
                ..Default::default()
            }),
        );
        assert_eq!(r_nonnull, Some(InferredGraphRole::NonnullContract));

        // 2. Synthetic MNET0003 Config/Secret model (256 -> 32 -> 3)
        let cfg_in = maple_abi::MAPLE_MNET_CFG_INPUT_DIM as usize;
        let cfg_cls = maple_abi::MAPLE_MNET_CFG_NUM_CLASSES as usize;
        let mut cw1 = vec![0i8; cfg_in * hidden_dim];
        let cb1 = [0i32; maple_abi::MAPLE_MNET_HIDDEN_DIM as usize];
        let mut cw2 = vec![0i8; cfg_cls * hidden_dim];
        let cb2 = vec![0i32; cfg_cls];

        cw1[175 * hidden_dim] = 80; // enum interaction -> BENIGN_SCHEMA (0)
        cw2[maple_abi::MNET_CFG_BENIGN_SCHEMA * hidden_dim] = 40;

        cw1[179 * hidden_dim + 1] = 80; // outlier secret interaction -> HARDCODED_SECRET (1)
        cw2[maple_abi::MNET_CFG_HARDCODED_SECRET * hidden_dim + 1] = 40;

        cw1[162 * hidden_dim + 2] = 80; // template/env marker -> PLACEHOLDER_REF (2)
        cw2[maple_abi::MNET_CFG_PLACEHOLDER_REF * hidden_dim + 2] = 40;

        let cfg_blob = mnet::serialize_mnet_v3_bytes(
            maple_abi::MAPLE_MNET_CFG_INPUT_DIM,
            maple_abi::MAPLE_MNET_CFG_NUM_CLASSES,
            0,
            &cw1,
            &cb1,
            &cw2,
            &cb2,
        )
        .expect("serialize MNET0003 256->32->3");
        let cfg_model = parse_mnet_dynamic_bytes(&cfg_blob).expect("parse MNET0003 256->32->3");
        assert_eq!(cfg_model.input_dim, 256);
        assert_eq!(cfg_model.num_classes, 3);

        assert_eq!(
            infer_config_secret_with_model(&cfg_model, &[175]),
            Some(InferredConfigRole::BenignSchema)
        );
        assert_eq!(
            infer_config_secret_with_model(&cfg_model, &[179]),
            Some(InferredConfigRole::HardcodedSecret)
        );
        assert_eq!(
            infer_config_secret_with_model(&cfg_model, &[162]),
            Some(InferredConfigRole::PlaceholderRef)
        );
        let raw_cfg = infer_config_secret_logits(&cfg_model, &[179]).expect("3 logits");
        assert_eq!(raw_cfg, [0, 3200, 0]);
    }

    #[test]
    fn value_graph_python_fstring_two_holes_exact_order() {
        let src = r#"
@app.get("/users")
def list_users(org, name):
    q = f"SELECT * FROM users WHERE org = '{org}' AND name = '{name}'"
    cursor.execute(q)
"#;
        let mut files = vec![parse_and_lower(0, "routes.py", "python", src)];
        link_workspace(&mut files);
        let func = files[0]
            .functions
            .iter()
            .find(|f| f.name == "list_users")
            .expect("list_users lowered");
        let (sink_idx, sink_inst) = func
            .insts
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == OP_SINK && i.imm == HAZ_SQLI)
            .expect("SQLi OP_SINK emitted");

        assert_eq!(func.param_names, vec!["org", "name"]);
        assert_eq!(func.param_vars.len(), 2);
        let org_var = func.param_vars[0];
        let name_var = func.param_vars[1];
        assert_ne!(org_var, name_var);

        let ws = WorkspaceFuncs::new(&files);
        let sym = eval_symbolic_string(&ws, func.func_id, sink_inst.src1, sink_idx as u32)
            .expect("symbolic template reconstructed");

        assert_eq!(
            sym.template,
            "SELECT * FROM users WHERE org = '__MAPLE_H0__' AND name = '__MAPLE_H1__'"
        );
        assert_eq!(
            sym.const_skeleton,
            "SELECT * FROM users WHERE org = ' ' AND name = ' '"
        );
        assert_eq!(sym.holes.len(), 2);
        assert_eq!(sym.holes[0].hole_id, 0);
        assert_eq!(sym.holes[0].gid, func.func_id);
        assert_eq!(sym.holes[0].var_id, org_var);
        assert_eq!(sym.holes[1].hole_id, 1);
        assert_eq!(sym.holes[1].gid, func.func_id);
        assert_eq!(sym.holes[1].var_id, name_var);
    }

    #[test]
    fn value_graph_branch_and_loop_accumulation() {
        let branch_src = r#"
@app.get("/search")
def search(u, cond):
    q = "SELECT * FROM users WHERE 1=1"
    if cond:
        q += f" AND name = '{u}'"
    cursor.execute(q)
"#;
        let mut files = vec![parse_and_lower(0, "search.py", "python", branch_src)];
        link_workspace(&mut files);
        let func = files[0]
            .functions
            .iter()
            .find(|f| f.name == "search")
            .expect("search lowered");
        let (sink_idx, sink_inst) = func
            .insts
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == OP_SINK && i.imm == HAZ_SQLI)
            .expect("branch SQLi OP_SINK emitted");
        let u_var = func.param_vars[0];

        let ws = WorkspaceFuncs::new(&files);
        let sym = eval_symbolic_string(&ws, func.func_id, sink_inst.src1, sink_idx as u32)
            .expect("branch symbolic template reconstructed");
        assert_eq!(
            sym.template,
            "SELECT * FROM users WHERE 1=1 AND name = '__MAPLE_H0__'"
        );
        assert_eq!(
            sym.const_skeleton,
            "SELECT * FROM users WHERE 1=1 AND name = ' '"
        );
        assert_eq!(sym.holes.len(), 1);
        assert_eq!(sym.holes[0].gid, func.func_id);
        assert_eq!(sym.holes[0].var_id, u_var);

        let loop_src = r#"
@app.get("/filter")
def filter_tags(tags):
    q = "SELECT * FROM items WHERE 1=1"
    for t in tags:
        q += f" AND tag = '{t}'"
    cursor.execute(q)
"#;
        let mut loop_files = vec![parse_and_lower(0, "filter.py", "python", loop_src)];
        link_workspace(&mut loop_files);
        let lfunc = loop_files[0]
            .functions
            .iter()
            .find(|f| f.name == "filter_tags")
            .expect("filter_tags lowered");
        let (lsink_idx, lsink_inst) = lfunc
            .insts
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == OP_SINK && i.imm == HAZ_SQLI)
            .expect("loop SQLi OP_SINK emitted");

        let lws = WorkspaceFuncs::new(&loop_files);
        let lsym = eval_symbolic_string(&lws, lfunc.func_id, lsink_inst.src1, lsink_idx as u32)
            .expect("loop symbolic template reconstructed");
        assert_eq!(
            lsym.template,
            "SELECT * FROM items WHERE 1=1 AND tag = '__MAPLE_H0__'"
        );
        assert_eq!(
            lsym.const_skeleton,
            "SELECT * FROM items WHERE 1=1 AND tag = ' '"
        );
        assert_eq!(lsym.holes.len(), 1);
        assert_eq!(lsym.holes[0].gid, lfunc.func_id);
    }

    #[test]
    fn value_graph_cross_file_helper_chain() {
        let helper_src = r#"
def make_where(u):
    return f"WHERE name = '{u}'"
"#;
        let routes_src = r#"
from query_helpers import make_where

@app.get("/user")
def get_user(raw_name):
    clause = make_where(raw_name)
    q = "SELECT * FROM users " + clause
    cursor.execute(q)
"#;
        let mut files = vec![
            parse_and_lower(0, "query_helpers.py", "python", helper_src),
            parse_and_lower(1, "routes.py", "python", routes_src),
        ];
        let linked = link_workspace(&mut files);
        assert!(linked.resolved_calls >= 1);

        let route_fn = files[1]
            .functions
            .iter()
            .find(|f| f.name == "get_user")
            .expect("get_user lowered");
        let (sink_idx, sink_inst) = route_fn
            .insts
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == OP_SINK && i.imm == HAZ_SQLI)
            .expect("SQLi OP_SINK emitted");
        let raw_name_var = route_fn.param_vars[0];

        let ws = WorkspaceFuncs::new(&files);
        let sym = eval_symbolic_string(&ws, route_fn.func_id, sink_inst.src1, sink_idx as u32)
            .expect("cross-file symbolic template reconstructed");

        assert_eq!(
            sym.template,
            "SELECT * FROM users WHERE name = '__MAPLE_H0__'"
        );
        assert_eq!(sym.const_skeleton, "SELECT * FROM users WHERE name = ' '");
        assert_eq!(sym.holes.len(), 1);
        assert_eq!(sym.holes[0].gid, route_fn.func_id);
        assert_eq!(sym.holes[0].var_id, raw_name_var);
    }

    #[test]
    fn value_graph_cross_file_oop_builder() {
        let builder_src = r#"
class QueryBuilder:
    def __init__(self):
        self.clause = ""

    def where_name(self, name):
        self.clause = f"WHERE name = '{name}'"

    def build(self):
        return "SELECT * FROM users " + self.clause
"#;
        let routes_src = r#"
from builder import QueryBuilder

@app.get("/builder")
def handle_builder(raw):
    b = QueryBuilder()
    b.where_name(raw)
    q = b.build()
    cursor.execute(q)
"#;
        let mut files = vec![
            parse_and_lower(0, "builder.py", "python", builder_src),
            parse_and_lower(1, "routes.py", "python", routes_src),
        ];
        let linked = link_workspace(&mut files);
        assert!(
            linked.resolved_calls >= 2,
            "expected where_name & build to resolve; resolved = {}",
            linked.resolved_calls
        );

        let route_fn = files[1]
            .functions
            .iter()
            .find(|f| f.name == "handle_builder")
            .expect("handle_builder lowered");
        let (sink_idx, sink_inst) = route_fn
            .insts
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == OP_SINK && i.imm == HAZ_SQLI)
            .expect("SQLi OP_SINK emitted");
        let raw_var = route_fn.param_vars[0];

        let ws = WorkspaceFuncs::new(&files);
        let sym = eval_symbolic_string(&ws, route_fn.func_id, sink_inst.src1, sink_idx as u32)
            .expect("OOP builder symbolic template reconstructed");

        assert_eq!(
            sym.template,
            "SELECT * FROM users WHERE name = '__MAPLE_H0__'"
        );
        assert_eq!(sym.const_skeleton, "SELECT * FROM users WHERE name = ' '");
        assert_eq!(sym.holes.len(), 1);
        assert_eq!(sym.holes[0].gid, route_fn.func_id);
        assert_eq!(sym.holes[0].var_id, raw_var);
    }

    #[test]
    fn value_graph_non_concat_merge_and_parameterized_do_not_produce_erasure() {
        // 1. Parameterized query: `cursor.execute("SELECT * FROM users WHERE id = ?", u)`
        //    must NOT emit a SQLi sink or produce an erasure shape on the SQL literal arg.
        let param_src = r#"
@app.get("/param")
def get_param(u):
    sql = "SELECT * FROM users WHERE id = ?"
    cursor.execute(sql, (u,))
"#;
        let mut files = vec![parse_and_lower(0, "param.py", "python", param_src)];
        link_workspace(&mut files);
        let pfunc = files[0]
            .functions
            .iter()
            .find(|f| f.name == "get_param")
            .expect("get_param lowered");
        assert!(
            !pfunc
                .insts
                .iter()
                .any(|i| i.op == OP_SINK && i.imm == HAZ_SQLI),
            "parameterized query must not emit SQLi OP_SINK"
        );
        // Evaluating the pure constant `sql` literal itself yields None (no dynamic hole).
        let (copy_idx, copy_inst) = pfunc
            .insts
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == OP_COPY)
            .expect("sql copy inst");
        let ws = WorkspaceFuncs::new(&files);
        assert_eq!(
            eval_symbolic_string(&ws, pfunc.func_id, copy_inst.dst, (copy_idx + 1) as u32),
            None
        );

        // 2. Non-concat `OP_MERGE` (`aux == 0`, e.g. JS/TS null-coalescing `a ?? b` or array merge)
        //    must NOT fabricate a string-concatenation erasure shape.
        let non_concat_src = r#"
export function pick(u: string) {
    const val = "SELECT * FROM users" ?? u;
    return val;
}
"#;
        let mut nc_files = vec![parse_and_lower(0, "pick.ts", "typescript", non_concat_src)];
        link_workspace(&mut nc_files);
        let nc_fn = nc_files[0]
            .functions
            .iter()
            .find(|f| f.name == "pick")
            .expect("pick lowered");
        assert!(
            nc_fn.insts.iter().any(|i| i.op == OP_MERGE && i.aux == 0),
            "expected aux == 0 OP_MERGE for null-coalescing; insts = {:?}",
            nc_fn.insts
        );
        let (ret_idx, ret_inst) = nc_fn
            .insts
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == OP_RETURN)
            .expect("OP_RETURN in pick");
        let nc_ws = WorkspaceFuncs::new(&nc_files);
        assert_eq!(
            eval_symbolic_string(&nc_ws, nc_fn.func_id, ret_inst.src1, ret_idx as u32),
            None,
            "aux == 0 OP_MERGE must not produce a bogus erasure shape"
        );
    }

    #[test]
    fn value_graph_list_join_emits_concat_ir() {
        let src = r#"
@app.get("/join-lit")
def join_lit(u):
    parts = ["SELECT * FROM users WHERE name = '", u, "'"]
    q = "".join(parts)
    cursor.execute(q)

@app.get("/join-append")
def join_append(u):
    parts = ["SELECT * FROM users"]
    parts.append("WHERE name = '")
    parts.append(u)
    parts.append("'")
    q = " ".join(parts)
    cursor.execute(q)
"#;
        let mut files = vec![parse_and_lower(0, "join.py", "python", src)];
        link_workspace(&mut files);
        let ws = WorkspaceFuncs::new(&files);

        // 1. List literal + "".join(parts)
        let lit_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "join_lit")
            .expect("join_lit lowered");
        let (lit_sink_idx, lit_sink_inst) = lit_fn
            .insts
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == OP_SINK && i.imm == HAZ_SQLI)
            .expect("join_lit SQLi OP_SINK emitted");
        let lit_u_var = lit_fn.param_vars[0];
        let lit_sym =
            eval_symbolic_string(&ws, lit_fn.func_id, lit_sink_inst.src1, lit_sink_idx as u32)
                .expect("list literal join symbolic template reconstructed");
        assert_eq!(
            lit_sym.template,
            "SELECT * FROM users WHERE name = '__MAPLE_H0__'"
        );
        assert_eq!(lit_sym.holes.len(), 1);
        assert_eq!(lit_sym.holes[0].gid, lit_fn.func_id);
        assert_eq!(lit_sym.holes[0].var_id, lit_u_var);

        // 2. List literal + parts.append(...) + " ".join(parts)
        let app_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "join_append")
            .expect("join_append lowered");
        let (app_sink_idx, app_sink_inst) = app_fn
            .insts
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == OP_SINK && i.imm == HAZ_SQLI)
            .expect("join_append SQLi OP_SINK emitted");
        let app_u_var = app_fn.param_vars[0];
        let app_sym =
            eval_symbolic_string(&ws, app_fn.func_id, app_sink_inst.src1, app_sink_idx as u32)
                .expect("appended list join symbolic template reconstructed");
        assert_eq!(
            app_sym.template,
            "SELECT * FROM users WHERE name = ' __MAPLE_H0__ '"
        );
        assert_eq!(app_sym.holes.len(), 1);
        assert_eq!(app_sym.holes[0].gid, app_fn.func_id);
        assert_eq!(app_sym.holes[0].var_id, app_u_var);
    }

    #[test]
    fn value_graph_call_boundary_wrapper_sink() {
        let db_src = r#"
def run_raw(sql):
    proprietary_driver(sql)
"#;
        let routes_src = r#"
from db import run_raw

@app.get("/users")
def get_user(u):
    q = f"SELECT * FROM users WHERE name = '{u}'"
    run_raw(q)
"#;
        let mut files = vec![
            parse_and_lower(0, "db.py", "python", db_src),
            parse_and_lower(1, "routes.py", "python", routes_src),
        ];
        let linked = link_workspace(&mut files);
        assert!(linked.resolved_calls >= 1);

        let route_fn = files[1]
            .functions
            .iter()
            .find(|f| f.name == "get_user")
            .expect("get_user lowered");
        let db_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "run_raw")
            .expect("run_raw lowered");
        let u_var = route_fn.param_vars[0];
        let run_raw_cs = route_fn
            .call_sites
            .iter()
            .find(|c| c.method_name == "run_raw")
            .expect("run_raw call site");

        let ws = WorkspaceFuncs::new(&files);
        let evals = eval_call_boundary_sinks(&ws, route_fn.func_id, run_raw_cs);
        assert_eq!(evals.len(), 1, "expected 1 boundary eval, got {evals:?}");
        let ev = &evals[0];
        assert_eq!(ev.callee_gid, db_fn.func_id);
        assert_eq!(ev.known_rule_id, None);
        assert_eq!(ev.boundary_callee, "proprietary_driver");
        assert_eq!(
            ev.template.template,
            "SELECT * FROM users WHERE name = '__MAPLE_H0__'"
        );
        assert_eq!(ev.template.holes.len(), 1);
        assert_eq!(ev.template.holes[0].gid, route_fn.func_id);
        assert_eq!(ev.template.holes[0].var_id, u_var);
    }

    #[test]
    fn value_graph_call_boundary_split_shape() {
        let repo_src = r#"
def find_users(clause):
    proprietary_driver("SELECT * FROM users " + clause)
"#;
        let routes_src = r#"
from repo import find_users

@app.get("/find")
def handle_find(u):
    w = f"WHERE name = '{u}'"
    find_users(w)
"#;
        let mut files = vec![
            parse_and_lower(0, "repo.py", "python", repo_src),
            parse_and_lower(1, "routes.py", "python", routes_src),
        ];
        let linked = link_workspace(&mut files);
        assert!(linked.resolved_calls >= 1);

        let route_fn = files[1]
            .functions
            .iter()
            .find(|f| f.name == "handle_find")
            .expect("handle_find lowered");
        let repo_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "find_users")
            .expect("find_users lowered");
        let u_var = route_fn.param_vars[0];
        let find_cs = route_fn
            .call_sites
            .iter()
            .find(|c| c.method_name == "find_users")
            .expect("find_users call site");

        let ws = WorkspaceFuncs::new(&files);
        let evals = eval_call_boundary_sinks(&ws, route_fn.func_id, find_cs);
        assert_eq!(evals.len(), 1, "expected 1 split-shape eval, got {evals:?}");
        let ev = &evals[0];
        assert_eq!(ev.callee_gid, repo_fn.func_id);
        assert_eq!(ev.boundary_callee, "proprietary_driver");
        assert_eq!(
            ev.template.template,
            "SELECT * FROM users WHERE name = '__MAPLE_H0__'"
        );
        assert_eq!(ev.template.holes.len(), 1);
        assert_eq!(ev.template.holes[0].gid, route_fn.func_id);
        assert_eq!(ev.template.holes[0].var_id, u_var);
    }

    #[test]
    fn value_graph_call_boundary_oop_runner() {
        let builder_src = r#"
class QueryBuilder:
    def __init__(self):
        self.clause = ""

    def where_org(self, org):
        self.clause = f"WHERE org = '{org}'"

    def execute(self):
        proprietary_driver(f"SELECT * FROM accounts {self.clause}")
"#;
        let routes_src = r#"
from builder import QueryBuilder

@app.get("/accounts")
def list_accounts(org):
    b = QueryBuilder()
    b.where_org(org)
    b.execute()
"#;
        let mut files = vec![
            parse_and_lower(0, "builder.py", "python", builder_src),
            parse_and_lower(1, "routes.py", "python", routes_src),
        ];
        let linked = link_workspace(&mut files);
        assert!(
            linked.resolved_calls >= 2,
            "expected where_org & execute to resolve; resolved = {}",
            linked.resolved_calls
        );

        let route_fn = files[1]
            .functions
            .iter()
            .find(|f| f.name == "list_accounts")
            .expect("list_accounts lowered");
        let exec_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "execute")
            .expect("execute lowered");
        let org_var = route_fn.param_vars[0];
        let exec_cs = route_fn
            .call_sites
            .iter()
            .find(|c| c.method_name == "execute")
            .expect("b.execute() call site");

        let ws = WorkspaceFuncs::new(&files);
        let evals = eval_call_boundary_sinks(&ws, route_fn.func_id, exec_cs);
        assert_eq!(evals.len(), 1, "expected 1 OOP runner eval, got {evals:?}");
        let ev = &evals[0];
        assert_eq!(ev.callee_gid, exec_fn.func_id);
        assert_eq!(ev.boundary_callee, "proprietary_driver");
        assert_eq!(
            ev.template.template,
            "SELECT * FROM accounts WHERE org = '__MAPLE_H0__'"
        );
        assert_eq!(ev.template.holes.len(), 1);
        assert_eq!(ev.template.holes[0].gid, route_fn.func_id);
        assert_eq!(ev.template.holes[0].var_id, org_var);
    }

    #[test]
    fn charset_after_sql_escape_strips_quotes_not_spaces_or_parens() {
        let cs = MapleCharSet128::after_sql_escape();
        assert!(!cs.contains_byte(b'\''));
        assert!(!cs.contains_byte(b'\\'));
        assert!(!cs.contains_byte(b'\0'));
        assert!(cs.contains_byte(b' '));
        assert!(cs.contains_byte(b';'));
        assert!(cs.contains_byte(b'('));
        assert!(cs.contains_byte(b')'));
        assert!(cs.contains_byte(b'='));

        assert_eq!(
            charset_for_builtin_sanitizer("mysqli_real_escape_string"),
            Some(cs)
        );
        assert_eq!(charset_for_builtin_sanitizer("pg_escape_string"), Some(cs));
        assert_eq!(charset_for_builtin_sanitizer("db.escape_sql"), Some(cs));
        assert_eq!(charset_for_builtin_sanitizer("addslashes"), Some(cs));
        assert_eq!(
            charset_for_builtin_sanitizer("conn.escape_string"),
            Some(cs)
        );
        assert_eq!(
            charset_for_builtin_sanitizer("mysql.escapestring"),
            Some(cs)
        );
        // Existing HTML escapeString branch must remain intact
        assert_eq!(
            charset_for_builtin_sanitizer("html.escapestring"),
            Some(MapleCharSet128::after_html_escape())
        );
        assert_eq!(charset_for_builtin_sanitizer("util.escapestring"), None);
    }

    #[test]
    fn c_condition_embedded_assignment_clears_uninit_and_guards_null() {
        let src = r#"
void walk_clients(listIter li) {
    listNode *ln;
    while ((ln = listNext(&li)) != NULL) {
        use(ln);
    }
}
"#;
        let lf = parse_and_lower(0, "walk.c", "c", src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "walk_clients")
            .expect("walk_clients lowered");

        let uninit_findings: Vec<_> = lf
            .direct_findings
            .iter()
            .filter(|f| f.rule_id == 38)
            .collect();
        assert!(
            uninit_findings.is_empty(),
            "condition-embedded assignment must clear uninit tracking on `ln`; got {uninit_findings:?}"
        );

        let clear_null = func
            .insts
            .iter()
            .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_CLEAR && (i.imm & TS_MAYBE_NULL) != 0);
        assert!(
            clear_null,
            "while ((ln = listNext(&li)) != NULL) must guard `ln != NULL` in loop body; insts = {:?}",
            func.insts
        );
    }

    #[test]
    fn c_deref_emits_dereferenceable_null_clear() {
        let src = r#"
int sum_fields(Node *p) {
    int x = p->a;
    int y = p->b;
    int z = p->c;
    return x + y + z;
}
"#;
        let lf = parse_and_lower(0, "deref.c", "c", src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "sum_fields")
            .expect("sum_fields lowered");
        let p_var = func.param_vars[0];

        let first_check_idx = func
            .insts
            .iter()
            .position(|i| {
                i.op == OP_TYPESTATE
                    && i.aux == TS_OP_CHECK
                    && i.dst == 22
                    && i.src1 == p_var
                    && (i.imm & TS_MAYBE_NULL) != 0
            })
            .expect("first TS_MAYBE_NULL check on p");
        let next_inst = func
            .insts
            .get(first_check_idx + 1)
            .expect("instruction after first null check");
        assert_eq!(
            next_inst.op, OP_TYPESTATE,
            "expected OP_TYPESTATE(TS_OP_CLEAR) immediately after first null check; insts = {:?}",
            func.insts
        );
        assert_eq!(next_inst.aux, TS_OP_CLEAR);
        assert_eq!(next_inst.dst, p_var);
        assert_eq!(next_inst.imm, TS_MAYBE_NULL);
    }

    #[test]
    fn c_subobject_field_free_strips_param_tag_before_ts_freed() {
        let src = r#"
void reset(User *u) {
    char *p = u->pass;
    free(p);
}
"#;
        let lf = parse_and_lower(0, "reset.c", "c", src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "reset")
            .expect("reset lowered");
        let u_var = func.param_vars[0];

        // `u` must still be seeded with `param_tag_bit(0)` and never have its param tag stripped
        assert!(
            func.insts
                .iter()
                .any(|i| i.op == OP_SOURCE && i.dst == u_var && (i.imm & param_tag_bit(0)) != 0),
            "expected parameter `u` seeded with param_tag_bit(0)"
        );
        assert!(
            !func.insts.iter().any(|i| {
                i.op == OP_SANITIZE && i.dst == u_var && (i.imm & PARAM_TAG_MASK) != 0
            }),
            "parameter `u` itself must keep param_tag_bit(0)"
        );

        let set_freed_idx = func
            .insts
            .iter()
            .position(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_SET && (i.imm & TS_FREED) != 0)
            .expect("TS_OP_SET(TS_FREED) on p");
        let p_var = func.insts[set_freed_idx].dst;
        assert_ne!(p_var, u_var, "freed var must be loaded field `p`, not `u`");

        let strip_idx = func.insts[..set_freed_idx]
            .iter()
            .rposition(|i| {
                i.op == OP_SANITIZE
                    && i.dst == p_var
                    && i.src1 == p_var
                    && i.imm == PARAM_TAG_MASK
            })
            .unwrap_or_else(|| {
                panic!(
                    "expected OP_SANITIZE(PARAM_TAG_MASK) on loaded field `p` before TS_OP_SET(TS_FREED); insts = {:?}",
                    func.insts
                )
            });
        assert!(strip_idx < set_freed_idx);
    }

    #[test]
    fn linker_prefers_concrete_definition_over_forward_prototype() {
        // Case 1: Same-file forward prototype followed by concrete definition
        let same_file_src = r#"
void helper(int x);

void caller(int a) {
    helper(a);
}

void helper(int x) {
    int y = x + 1;
}
"#;
        // Case 2: Cross-file `.h` bodiless declaration (`has_body == false`) + `.c` concrete definition
        let hdr_src = r#"
void moduleCreateContext(void *ctx) {}
"#;
        let impl_src = r#"
void moduleCreateContext(void *ctx) {
    int ok = 1;
}
"#;
        let user_src = r#"
#include "mod.h"
void dispatch(void *ctx) {
    moduleCreateContext(ctx);
}
"#;
        let mut files = vec![
            parse_and_lower(0, "same.c", "c", same_file_src),
            parse_and_lower(1, "include/mod.h", "c", hdr_src),
            parse_and_lower(2, "src/mod.c", "c", impl_src),
            parse_and_lower(3, "src/caller.c", "c", user_src),
        ];
        // Also insert an explicit bodiless prototype of `helper` ahead of the concrete definition
        // in `files[0]` to verify same-file definition-over-declaration precedence in `linker.rs`.
        let mut helper_proto = files[0]
            .functions
            .iter()
            .find(|f| f.name == "helper" && f.has_body)
            .expect("concrete helper definition")
            .clone();
        helper_proto.has_body = false;
        files[0].functions.insert(0, helper_proto);
        assert!(
            files[1]
                .functions
                .iter()
                .any(|f| f.name == "moduleCreateContext" && !f.has_body),
            "expected bodiless declaration in mod.h"
        );
        // Attach a synthetic speculative sink to `dispatch`'s call site to verify neutralization.
        let dispatch_fn = files[3]
            .functions
            .iter_mut()
            .find(|f| f.name == "dispatch")
            .expect("dispatch lowered");
        let spec_idx = dispatch_fn.insts.len() as u32;
        dispatch_fn.insts.push(maple_abi::MapleInst {
            op: OP_SINK,
            aux: 0,
            dst: 10,
            src1: dispatch_fn.param_vars[0],
            src2: 0,
            imm: HAZ_CMDI,
        });
        dispatch_fn.inst_spans.push((0, 0));
        let dispatch_cs = dispatch_fn
            .call_sites
            .iter_mut()
            .find(|c| c.method_name == "moduleCreateContext")
            .expect("moduleCreateContext call site");
        dispatch_cs.speculative_sink_insts.push(spec_idx);

        let _linked = link_workspace(&mut files);

        // Verify same-file resolution picks the concrete `has_body == true` definition of `helper`
        let helper_def_gid = files[0]
            .functions
            .iter()
            .find(|f| f.name == "helper" && f.has_body)
            .expect("concrete helper definition")
            .func_id;
        let caller_fn = files[0]
            .functions
            .iter()
            .find(|f| f.name == "caller")
            .expect("caller lowered");
        let helper_cs = caller_fn
            .call_sites
            .iter()
            .find(|c| c.method_name == "helper")
            .expect("helper call site");
        assert_eq!(
            helper_cs.resolved_targets,
            vec![helper_def_gid],
            "same-file call must resolve to concrete definition, not forward prototype"
        );

        // Verify cross-file `.h` prototype + `.c` body resolves to `.c` concrete definition
        let mod_def_gid = files[2]
            .functions
            .iter()
            .find(|f| f.name == "moduleCreateContext" && f.has_body)
            .expect("concrete moduleCreateContext definition")
            .func_id;
        let dispatch_fn = files[3]
            .functions
            .iter()
            .find(|f| f.name == "dispatch")
            .expect("dispatch lowered");
        let mod_cs = dispatch_fn
            .call_sites
            .iter()
            .find(|c| c.method_name == "moduleCreateContext")
            .expect("moduleCreateContext call site");
        assert_eq!(
            mod_cs.resolved_targets,
            vec![mod_def_gid],
            "cross-file call must resolve to concrete .c definition over .h prototype"
        );
        assert_eq!(
            dispatch_fn.insts[spec_idx as usize].op, OP_NOP,
            "speculative sink on resolved concrete call must be neutralized to OP_NOP"
        );
    }

    #[test]
    fn higher_order_map_propagates_sanitizer_and_charset() {
        let src = r#"
def format_html(fmt, args):
    args_safe = map(conditional_escape, args)
    return mark_safe(fmt.format(*args_safe))
"#;
        let lf = parse_and_lower(0, "html_fmt.py", "python", src);
        let func = lf
            .functions
            .iter()
            .find(|f| f.name == "format_html")
            .expect("format_html lowered");

        let san_inst = func
            .insts
            .iter()
            .find(|i| i.op == OP_SANITIZE && (i.imm & HAZ_XSS) != 0)
            .unwrap_or_else(|| {
                panic!(
                    "expected OP_SANITIZE(HAZ_XSS) for map(conditional_escape, args); insts = {:?}",
                    func.insts
                )
            });

        let expected_cs = MapleCharSet128::after_html_escape();
        let cs_inst = func.insts.iter().find(|i| {
            i.op == OP_CHARSET_INTERSECT
                && i.src1 == san_inst.dst
                && func.charset_masks.get(i.imm as usize) == Some(&expected_cs)
        });
        assert!(
            cs_inst.is_some(),
            "expected OP_CHARSET_INTERSECT(after_html_escape()) chained from OP_SANITIZE; insts = {:?}, masks = {:?}",
            func.insts,
            func.charset_masks
        );
    }

    #[test]
    fn c_noreturn_oom_handler_fn_ptr_proves_zmalloc_nonnull() {
        let src = r#"
static void my_oom(size_t n) {
    abort();
}

static void (*oom_fn)(size_t) = my_oom;

void *my_alloc(size_t n) {
    void *p = malloc(n);
    if (!p) oom_fn(n);
    return p;
}
"#;
        let mut files = vec![parse_and_lower(0, "zmalloc.c", "c", src)];
        let linked = link_workspace(&mut files);

        let my_oom = files[0]
            .functions
            .iter()
            .find(|f| f.name == "my_oom")
            .expect("my_oom lowered");
        assert!(
            !my_oom.noreturn_blocks.is_empty(),
            "my_oom calling abort() must record a noreturn block"
        );
        let my_oom_gid = my_oom.func_id;

        let my_alloc = files[0]
            .functions
            .iter()
            .find(|f| f.name == "my_alloc")
            .expect("my_alloc lowered");
        let oom_cs = my_alloc
            .call_sites
            .iter()
            .find(|c| c.resolved_targets == vec![my_oom_gid])
            .unwrap_or_else(|| {
                panic!(
                    "expected oom_fn(n) aliased and linked to my_oom ({my_oom_gid}); call_sites = {:?}",
                    my_alloc.call_sites
                )
            });
        let oom_blk = my_alloc.blocks[oom_cs.block_idx as usize];
        assert_eq!(
            oom_blk.succ_true, MAPLE_NO_BLOCK,
            "if (!p) noreturn branch must have succ_true == MAPLE_NO_BLOCK"
        );
        assert_eq!(
            oom_blk.succ_false, MAPLE_NO_BLOCK,
            "if (!p) noreturn branch must have succ_false == MAPLE_NO_BLOCK"
        );

        // Solve CFG bottom-up via the assembly runtime to prove `my_alloc` returns NON-NULL.
        let mut summaries = vec![maple_abi::MapleFuncSummary::default(); linked.total_functions];
        let mut scratch = maple_runtime::SolverScratch::new();
        for &gid in &linked.topo_order {
            let (fi, li) = linked.func_locations[gid];
            let func = &files[fi].functions[li];
            if func.blocks.is_empty() {
                continue;
            }
            let mut out_sum = maple_abi::MapleFuncSummary::default();
            let _ = maple_runtime::solve_cfg_with_masks(
                &func.blocks,
                &func.insts,
                func.num_vars as usize,
                &summaries,
                &func.charset_masks,
                64,
                &mut scratch,
                Some(&mut out_sum),
            )
            .expect("solve_cfg_with_masks succeeded");
            summaries[gid] = out_sum;
        }

        let alloc_sum = summaries[my_alloc.func_id as usize];
        assert_eq!(
            alloc_sum.ret_sources & TS_MAYBE_NULL,
            0,
            "my_alloc must return NON-NULL (TS_MAYBE_NULL cleared via noreturn CFG dominance); ret_sources = {:#x}",
            alloc_sum.ret_sources
        );
    }

    #[test]
    fn c_do_while_initializes_var_before_cond_and_after_loop() {
        let src = r#"
int f(int fd) {
    int r;
    do {
        r = fcntl(fd, 1);
    } while (r == -1);
    return r;
}
"#;
        let lf = parse_and_lower(0, "do_while.c", "c", src);
        let uninit: Vec<_> = lf
            .direct_findings
            .iter()
            .filter(|d| d.rule_id == 38)
            .collect();
        assert!(
            uninit.is_empty(),
            "do-while initializes `r` before condition and after loop; got unexpected findings: {:?}",
            uninit
        );
    }

    #[test]
    fn c_exhaustive_switch_with_default_clears_uninit() {
        let with_default = r#"
void g(int x) {
    char *s;
    switch (x) {
        case 1:
            s = "a";
            break;
        default:
            s = "b";
            break;
    }
    use(s);
}
"#;
        let lf_ok = parse_and_lower(0, "sw_ok.c", "c", with_default);
        let uninit_ok: Vec<_> = lf_ok
            .direct_findings
            .iter()
            .filter(|d| d.rule_id == 38)
            .collect();
        assert!(
            uninit_ok.is_empty(),
            "exhaustive switch with default must clear uninitialized-var; got {:?}",
            uninit_ok
        );

        let without_default = r#"
void g_no_def(int x) {
    char *s;
    switch (x) {
        case 1:
            s = "a";
            break;
    }
    use(s);
}
"#;
        let lf_bad = parse_and_lower(0, "sw_bad.c", "c", without_default);
        let uninit_bad: Vec<_> = lf_bad
            .direct_findings
            .iter()
            .filter(|d| d.rule_id == 38)
            .collect();
        assert!(
            !uninit_bad.is_empty(),
            "switch without default must still flag `s` as uninitialized"
        );
    }

    #[test]
    fn c_va_start_and_va_copy_initialize_va_list() {
        let src = r#"
void log_fmt(const char *fmt, ...) {
    va_list ap;
    va_list ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    vprintf(fmt, ap2);
    va_end(ap2);
    va_end(ap);
}
"#;
        let lf = parse_and_lower(0, "va.c", "c", src);
        let uninit: Vec<_> = lf
            .direct_findings
            .iter()
            .filter(|d| d.rule_id == 38)
            .collect();
        assert!(
            uninit.is_empty(),
            "va_start / va_copy must initialize va_list without flagging uninitialized-var; got {:?}",
            uninit
        );
    }

    #[test]
    fn wave2b_track1_php_at_unwrap_expat_numeric_plus_preg_and_unserialize() {
        // 1. PHP `@` error-control unwrap on sources, sinks, include, eval
        let php_at = r#"<?php
$f = @$_GET['f'];
@file_get_contents($f);
@eval(@$_GET['e']);
@system(@$_GET['c']);
@include(@$_GET['p']);
"#;
        let mut at_files = vec![parse_and_lower(0, "at.php", "php", php_at)];
        let (_, at_hits) = solve_linked_workspace(&mut at_files);
        assert!(
            at_hits.iter().any(|(_, h)| h.rule_id == 4),
            "@file_get_contents / @include must fire rule 4; hits = {at_hits:?}"
        );
        assert!(
            at_hits.iter().any(|(_, h)| h.rule_id == 10),
            "@eval must fire rule 10; hits = {at_hits:?}"
        );
        assert!(
            at_hits.iter().any(|(_, h)| h.rule_id == 2),
            "@system must fire rule 2; hits = {at_hits:?}"
        );

        // 2. PHP Expat `xml_parse`: safe by default, XXE when `xml_set_external_entity_ref_handler` present
        let php_xml_safe = r#"<?php
$p = xml_parser_create();
xml_parse($p, $_GET['xml'], true);
"#;
        let mut xs_files = vec![parse_and_lower(0, "xml_safe.php", "php", php_xml_safe)];
        let (_, xs_hits) = solve_linked_workspace(&mut xs_files);
        assert!(
            !xs_hits.iter().any(|(_, h)| h.rule_id == 7),
            "Expat xml_parse without external entity handler must NOT fire XXE; hits = {xs_hits:?}"
        );

        let php_xml_vuln = r#"<?php
$p = xml_parser_create();
xml_set_external_entity_ref_handler($p, "ext_handler");
xml_parse($p, $_GET['xml'], true);
"#;
        let mut xv_files = vec![parse_and_lower(0, "xml_vuln.php", "php", php_xml_vuln)];
        let (_, xv_hits) = solve_linked_workspace(&mut xv_files);
        assert!(
            xv_hits.iter().any(|(_, h)| h.rule_id == 7),
            "Expat xml_parse WITH xml_set_external_entity_ref_handler MUST fire XXE; hits = {xv_hits:?}"
        );

        // 3. PHP `+` numeric coercion vs array-union bypass (`[] + $_GET`, `$a += $_GET`)
        let php_plus = r#"<?php
$safe_num = $_GET['id'] + 0;
system($safe_num);

$arr_union = [] + $_GET;
system($arr_union['cmd']);

$acc = [];
$acc += $_GET;
system($acc['cmd']);
"#;
        let mut plus_files = vec![parse_and_lower(0, "plus.php", "php", php_plus)];
        let (_, plus_hits) = solve_linked_workspace(&mut plus_files);
        let cmdi_hits: Vec<_> = plus_hits.iter().filter(|(_, h)| h.rule_id == 2).collect();
        assert_eq!(
            cmdi_hits.len(),
            2,
            "Only array-union `[] + $_GET` and `$acc += $_GET` must fire CMDi (`$id + 0` is safe); hits = {plus_hits:?}"
        );

        // 4. PHP `preg_replace` (safe vs limit=1 / backref / tainted repl bypasses), `preg_split`, `unserialize`
        let php_preg = r#"<?php
$raw = $_GET['x'];
$clean = preg_replace('/[^a-zA-Z0-9]/', '', $raw);
system($clean);

$lim_bypass = preg_replace('/[^a-zA-Z0-9]/', '', $raw, 1);
system($lim_bypass);

$backref_bypass = preg_replace('/[^a-zA-Z0-9]/', '$0', $raw);
system($backref_bypass);

$repl_bypass = preg_replace('/a/', $raw, 'abc');
system($repl_bypass);

$parts = preg_split('/,/', $raw);
system($parts[0]);

$safe_deser = unserialize($raw, ['allowed_classes' => false]);
system($safe_deser['cmd']);
"#;
        let mut preg_files = vec![parse_and_lower(0, "preg.php", "php", php_preg)];
        let (_, preg_hits) = solve_linked_workspace(&mut preg_files);
        assert!(
            !preg_hits.iter().any(|(_, h)| h.rule_id == 6),
            "unserialize with allowed_classes=>false must NOT fire Deser rule 6; hits = {preg_hits:?}"
        );
        assert_eq!(
            preg_hits.iter().filter(|(_, h)| h.rule_id == 2).count(),
            5,
            "limit=1, backref $0, tainted repl, preg_split, and unserialize downstream MUST all fire CMDi (5 hits), while clean preg_replace is safe; hits = {preg_hits:?}"
        );
    }

    #[test]
    fn wave2b_track1_csharp_swift_and_cpp_frontend() {
        // 1. C# `open_if_statement` + `lower_else_chain` + generic method `Execute<T>`
        let cs_src = r#"
using System.Data.SqlClient;
public class Repo {
    public T Execute<T>(string sql, SqlConnection conn, bool ok) {
        if (ok) {
            if (sql == "safe")
                new SqlCommand(sql, conn).ExecuteReader();
            else
                new SqlCommand(sql, conn).ExecuteReader();
        }
        return default(T);
    }
}
"#;
        let cs_lf = parse_and_lower(0, "Repo.cs", "csharp", cs_src);
        assert!(
            cs_lf.functions.iter().any(|f| f.name == "Execute"),
            "C# generic method `public T Execute<T>(...)` must be named `Execute`, NOT `T`; names = {:?}",
            cs_lf.functions.iter().map(|f| &f.name).collect::<Vec<_>>()
        );
        let exec_fn = cs_lf
            .functions
            .iter()
            .find(|f| f.name == "Execute")
            .unwrap();
        assert!(
            exec_fn.blocks.len() >= 4,
            "C# nested `open_if_statement` must build multi-block CFG; blocks = {}",
            exec_fn.blocks.len()
        );

        // 2. Swift `extension Module.TypeName`, `protocol`, `enum`
        let sw_src = r#"
extension Foundation.MyClient {
    func runCmd(input: String) {
        let _ = input
    }
}
enum ActionKind {
    func describe() -> String { return "ok" }
}
"#;
        let sw_lf = parse_and_lower(0, "Ext.swift", "swift", sw_src);
        assert!(
            sw_lf
                .functions
                .iter()
                .any(|f| f.qualified_name == "MyClient.runCmd"),
            "Swift `extension Foundation.MyClient` must take leaf `MyClient`; qnames = {:?}",
            sw_lf
                .functions
                .iter()
                .map(|f| &f.qualified_name)
                .collect::<Vec<_>>()
        );
        assert!(
            sw_lf
                .functions
                .iter()
                .any(|f| f.qualified_name == "ActionKind.describe"),
            "Swift `enum ActionKind` must qualify methods; qnames = {:?}",
            sw_lf
                .functions
                .iter()
                .map(|f| &f.qualified_name)
                .collect::<Vec<_>>()
        );

        // 3. C++ named casts (soundness: char/ptr/const_cast still fire; static_cast<int> clears injection),
        //    brace-init `Payload p{user_input};`, and range-for `for (char c : input)`
        let cpp_src = r#"
#include <cstdlib>
#include <string>
struct Payload { std::string data; };
void cpp_features(char *argv[]) {
    std::string raw = argv[1];
    int n = static_cast<int>(raw[0]);
    std::system(std::to_string(n).c_str());

    char ch = static_cast<char>(raw[0]);
    std::string s_ch(1, ch);
    std::system(s_ch.c_str());

    const char *p = reinterpret_cast<const char*>(argv[1]);
    std::system(p);

    char *q = const_cast<char*>(p);
    std::system(q);

    Payload box{raw};
    std::system(box.data.c_str());

    std::string copied;
    for (char c : raw) {
        copied.push_back(c);
    }
    std::system(copied.c_str());
}
"#;
        let mut cpp_files = vec![parse_and_lower(0, "feat.cpp", "cpp", cpp_src)];
        let (_, cpp_hits) = solve_linked_workspace(&mut cpp_files);
        let cmdi_count = cpp_hits.iter().filter(|(_, h)| h.rule_id == 2).count();
        assert!(
            cmdi_count >= 4,
            "C++ char cast, reinterpret_cast, const_cast, brace-init, and range-for MUST fire CMDi (static_cast<int> is safe); got {cmdi_count}, hits = {cpp_hits:?}"
        );
    }

    #[test]
    fn wave2b_track1_sinks_types_printwriter_safeconstructor_and_replace_dotdot() {
        // 1. Java `UnsafeConstructor` MUST fire Deser, `SafeConstructor` safe; `PrintWriter(StringWriter)` fires XSS;
        //    single-pass `replace("..", "")` STILL fires Path Traversal!
        let java_src = r#"
import javax.servlet.http.*;
import java.io.*;
import org.yaml.snakeyaml.Yaml;
import org.yaml.snakeyaml.constructor.SafeConstructor;
public class SinksCtrl {
    public void doGet(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String x = req.getParameter("x");
        new Yaml(new SafeConstructor()).load(x);
        new Yaml(new UnsafeConstructor()).load(x);

        StringWriter sw = new StringWriter();
        PrintWriter pw = new PrintWriter(sw);
        pw.println(x);
        resp.getWriter().write(sw.toString());

        String p = x.replace("..", "");
        new FileInputStream(p);
    }
}
"#;
        let mut j_files = vec![parse_and_lower(0, "SinksCtrl.java", "java", java_src)];
        let (_, j_hits) = solve_linked_workspace(&mut j_files);
        assert_eq!(
            j_hits.iter().filter(|(_, h)| h.rule_id == 6).count(),
            1,
            "UnsafeConstructor must fire rule 6 while SafeConstructor is safe; hits = {j_hits:?}"
        );
        assert!(
            j_hits.iter().any(|(_, h)| h.rule_id == 3),
            "PrintWriter(StringWriter) buffered write must propagate taint to XSS; hits = {j_hits:?}"
        );
        assert!(
            j_hits.iter().any(|(_, h)| h.rule_id == 4),
            "Single-pass replace(\"..\", \"\") must STILL fire Path Traversal; hits = {j_hits:?}"
        );

        // 2. C# `AddHeader("Location", x)` emits BOTH rule 11 & rule 12; `StreamReader(memStream)` safe vs `StreamReader(path)` vuln
        let cs_src = r#"
using System.IO;
using System.Web;
public class Handler {
    public void ProcessRequest(HttpContext ctx) {
        string x = ctx.Request.QueryString["u"];
        ctx.Response.AddHeader("Location", x);
        MemoryStream ms = new MemoryStream();
        new StreamReader(ms);
        new StreamReader(x);
    }
}
"#;
        let mut cs_files = vec![parse_and_lower(0, "Handler.cs", "csharp", cs_src)];
        let (_, cs_hits) = solve_linked_workspace(&mut cs_files);
        assert!(
            cs_hits.iter().any(|(_, h)| h.rule_id == 11)
                && cs_hits.iter().any(|(_, h)| h.rule_id == 12),
            "AddHeader(\"Location\", x) must emit BOTH rule 11 and rule 12; hits = {cs_hits:?}"
        );
        assert_eq!(
            cs_hits.iter().filter(|(_, h)| h.rule_id == 4).count(),
            1,
            "Only StreamReader(x) (not StreamReader(ms)) must fire rule 4; hits = {cs_hits:?}"
        );

        // 3. JS `.replace(/[<>]/, "")` without `/g` MUST still fire XSS, while `/g` clears XSS!
        let js_src = r#"
function handler(req, res) {
    const x = req.query.q;
    res.send(x.replace(/[<>]/, ""));
    res.send(x.replace(/[&<>"']/g, ""));
}
"#;
        let mut js_files = vec![parse_and_lower(0, "repl.js", "javascript", js_src)];
        let (_, js_hits) = solve_linked_workspace(&mut js_files);
        assert_eq!(
            js_hits.iter().filter(|(_, h)| h.rule_id == 3).count(),
            1,
            "Only non-global `.replace(/[<>]/, \"\")` must fire XSS; hits = {js_hits:?}"
        );
    }

    #[test]
    fn wave2b_track1_php8_promoted_partition_ruby_fetch_and_argv_trunc() {
        // 1. PHP 8 Constructor Property Promotion: clean arg -> 0 findings, tainted arg -> fires CMDi
        let php_promo = r#"<?php
class Runner {
    public function __construct(private string $cmd) {}
    public function run() {
        system($this->cmd);
    }
}
$safe = new Runner("uptime");
$safe->run();
"#;
        let mut promo_safe = vec![parse_and_lower(0, "promo_safe.php", "php", php_promo)];
        let (_, ps_hits) = solve_linked_workspace(&mut promo_safe);
        assert!(
            ps_hits.is_empty(),
            "PHP 8 promoted param with clean arg must NEVER forge BIT_HTTP_PARAM; hits = {ps_hits:?}"
        );

        // 2. Python `str.partition("/")` vs `str.rpartition("/")` + `Path(base) / user`
        let py_part = r#"
from pathlib import Path
def handle(request):
    raw = request.args.get("p")
    before, sep, after = raw.partition("/")
    open(before)
    open(after)
    r_before, _, r_after = raw.rpartition("/")
    open(r_before)
    open(r_after)
    joined = Path("/var/data") / raw
    joined.read_text()
"#;
        let mut py_files = vec![parse_and_lower(0, "part.py", "python", py_part)];
        let (_, py_hits) = solve_linked_workspace(&mut py_files);
        let path_hits: Vec<_> = py_hits.iter().filter(|(_, h)| h.rule_id == 4).collect();
        // `before` has `/` excluded in charset_lo; `after` still has `/` (bit 47 = 1<<47)!
        let slash_bit = 1u64 << (b'/' as u32);
        let without_slash = path_hits
            .iter()
            .filter(|(_, h)| (h.charset_lo & slash_bit) == 0)
            .count();
        let with_slash = path_hits
            .iter()
            .filter(|(_, h)| (h.charset_lo & slash_bit) != 0)
            .count();
        assert_eq!(
            without_slash, 2,
            "partition().before and rpartition().after must exclude '/'; hits = {path_hits:?}"
        );
        assert!(
            with_slash >= 3,
            "partition().after, rpartition().before, and Path/raw must retain '/'; hits = {path_hits:?}"
        );

        // 3. Ruby hash literal `.fetch(:key)` with default & dynamic key fallback
        let rb_src = r#"
get '/h' do
  raw = params["x"]
  h = { safe: "ls", bad: raw }
  system(h.fetch(:safe))
  system(h.fetch(:bad))
  system(h.fetch(:missing, raw))
  k = params["k"]
  system(h.fetch(k))
end
"#;
        let mut rb_files = vec![parse_and_lower(0, "hash.rb", "ruby", rb_src)];
        let (_, rb_hits) = solve_linked_workspace(&mut rb_files);
        assert_eq!(
            rb_hits.iter().filter(|(_, h)| h.rule_id == 2).count(),
            3,
            "Ruby h.fetch(:safe) must be safe while :bad, tainted default, and dynamic key fire (3 hits); hits = {rb_hits:?}"
        );

        // 4. C `argv[1][0] = '\0'` nested-subscript OP_STORE_KEY (only inner 0, never argv[2] or inner 5)
        let c_src = r#"
#include <stdlib.h>
int main(int argc, char **argv) {
    argv[1][0] = '\0';
    system(argv[1]);
    system(argv[2]);
    argv[3][5] = '\0';
    system(argv[3]);
    return 0;
}
"#;
        let mut c_files = vec![parse_and_lower(0, "trunc.c", "c", c_src)];
        let (_, c_hits) = solve_linked_workspace(&mut c_files);
        assert_eq!(
            c_hits.iter().filter(|(_, h)| h.rule_id == 2).count(),
            2,
            "argv[1][0]='\\0' clears argv[1], while argv[2] and argv[3][5]='\\0' MUST still fire (2 hits); hits = {c_hits:?}"
        );
    }

    #[test]
    fn wave2b_track1_hybrid_lambda_lifting() {
        let js_src = r#"
const cp = require('child_process');

function postCreateSanitize(req, res) {
    let x = req.query.cmd;
    const run = () => { cp.execSync(x); };
    x = "safe_const";
    run();
}

function postCreateMutate(req, res) {
    let x = "safe_const";
    const run = () => { cp.execSync(x); };
    x = req.query.cmd;
    run();
}

function escapeToHof(req, res) {
    const x = req.query.cmd;
    setTimeout(() => { cp.execSync(x); }, 0);
}

function deadLambda(req, res) {
    const x = req.query.cmd;
    const unused = () => { cp.execSync(x); };
}

function overflowSlot7(req, res) {
    const c1 = "a", c2 = "b", c3 = "c", c4 = "d", c5 = "e", c6 = "f", c7 = "g", c8 = "h";
    const c9 = req.query.cmd;
    const run = () => {
        cp.execSync(c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9);
    };
    run();
}
"#;
        let mut js_files = vec![parse_and_lower(0, "lift.js", "javascript", js_src)];
        let (_, hits) = solve_linked_workspace(&mut js_files);
        let fid = |name: &str| {
            js_files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap()
                .func_id
        };
        assert!(
            !hits.iter().any(|(g, _)| *g == fid("postCreateSanitize")),
            "Post-creation overwrite/sanitization before call must produce 0 hits; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("postCreateMutate") && h.rule_id == 2),
            "Post-creation mutation to tainted before call MUST fire CMDi; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("escapeToHof") && h.rule_id == 2),
            "Lambda escaping to unresolved HOF (setTimeout) MUST fire CMDi; hits = {hits:?}"
        );
        assert!(
            !hits.iter().any(|(g, _)| *g == fid("deadLambda")),
            "Dead uninvoked non-escaping lambda must produce 0 hits; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("overflowSlot7") && h.rule_id == 2),
            "Lambda capturing 9 vars (>MAPLE_MAX_PARAMS) via slot 7 overflow MUST fire CMDi; hits = {hits:?}"
        );
    }

    #[test]
    fn wave2b_track1_typed_params_guards_schemas_koa_and_bash_curl() {
        // 1. Typed scalar primitive narrowing: Java `int` safe, Java `char` STILL fires!
        let java_ty = r#"
import javax.servlet.http.*;
import java.sql.*;
public class TyCtrl {
    @GetMapping("/a")
    public void safeInt(int id, Statement st) throws Exception {
        st.executeQuery("SELECT * FROM t WHERE id = " + id);
    }
    @GetMapping("/b")
    public void unsafeChar(char c, Statement st) throws Exception {
        st.executeQuery("SELECT * FROM t WHERE c = '" + c + "'");
    }
}
"#;
        let mut jt_files = vec![parse_and_lower(0, "TyCtrl.java", "java", java_ty)];
        let (_, jt_hits) = solve_linked_workspace(&mut jt_files);
        let jfid = |n: &str| {
            jt_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            !jt_hits.iter().any(|(g, _)| *g == jfid("safeInt")),
            "Java typed `int` param must clear SQLi; hits = {jt_hits:?}"
        );
        assert!(
            jt_hits
                .iter()
                .any(|(g, h)| *g == jfid("unsafeChar") && h.rule_id == 1),
            "Java `char` param MUST NOT be narrowed (still fires SQLi); hits = {jt_hits:?}"
        );

        // 2. Python / TS type annotations MUST NOT suppress injection!
        let py_ty = r#"
@app.route("/u")
def py_typed(uid: int):
    os.system("echo " + str(uid))
"#;
        let mut pt_files = vec![parse_and_lower(0, "ty.py", "python", py_ty)];
        let (_, pt_hits) = solve_linked_workspace(&mut pt_files);
        assert!(
            pt_hits.iter().any(|(_, h)| h.rule_id == 2),
            "Python `uid: int` annotation is unenforced at runtime and MUST STILL fire CMDi; hits = {pt_hits:?}"
        );

        // 3. Copy-alias narrowing (valid vs mutated) + REG_NEWLINE rejection
        let c_alias = r#"
#include <stdlib.h>
#include <regex.h>
void alias_safe(char *argv[]) {
    char *x = argv[1];
    char *copy = x;
    regex_t re;
    regcomp(&re, "^[a-z0-9]+$", REG_EXTENDED);
    if (regexec(&re, copy, 0, NULL, 0) == 0) {
        system(x);
    }
}
void alias_mutated(char *argv[]) {
    char *x = argv[1];
    char *copy = x;
    x = argv[2];
    regex_t re;
    regcomp(&re, "^[a-z0-9]+$", REG_EXTENDED);
    if (regexec(&re, copy, 0, NULL, 0) == 0) {
        system(x);
    }
}
void reg_newline_bypass(char *argv[]) {
    char *x = argv[1];
    regex_t re;
    regcomp(&re, "^[a-z0-9]+$", REG_EXTENDED | REG_NEWLINE);
    if (regexec(&re, x, 0, NULL, 0) == 0) {
        system(x);
    }
}
"#;
        let mut ca_files = vec![parse_and_lower(0, "alias.c", "c", c_alias)];
        let (_, ca_hits) = solve_linked_workspace(&mut ca_files);
        let cfid = |n: &str| {
            ca_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            !ca_hits
                .iter()
                .any(|(g, h)| *g == cfid("alias_safe") && h.rule_id == 2),
            "Copy-alias narrowing on validated CFG edge must clear CMDi; hits = {ca_hits:?}"
        );
        assert!(
            ca_hits
                .iter()
                .any(|(g, h)| *g == cfid("alias_mutated") && h.rule_id == 2),
            "Mutated alias `x = argv[2]` MUST invalidate copy-alias and still fire CMDi; hits = {ca_hits:?}"
        );
        assert!(
            ca_hits
                .iter()
                .any(|(g, h)| *g == cfid("reg_newline_bypass") && h.rule_id == 2),
            "regcomp with REG_NEWLINE MUST be rejected and still fire CMDi; hits = {ca_hits:?}"
        );

        // 4. URL empty-string fallback & endsWith without `.` MUST fire; exact non-empty host safe
        let js_url = r#"
function urlGuards(req, res) {
    const u1 = req.query.u1;
    const h1 = new URL(String(u1)).hostname;
    if (h1 === "api.example.com") {
        fetch(u1);
    }
    const u2 = req.query.u2;
    const h2 = new URL(String(u2)).hostname || "";
    if (h2 === "") {
        fetch(u2);
    }
    const u3 = req.query.u3;
    const h3 = new URL(String(u3)).hostname;
    if (h3.endsWith("example.com")) {
        fetch(u3);
    }
}
"#;
        let mut ju_files = vec![parse_and_lower(0, "url.js", "javascript", js_url)];
        let (_, ju_hits) = solve_linked_workspace(&mut ju_files);
        assert_eq!(
            ju_hits.iter().filter(|(_, h)| h.rule_id == 5).count(),
            2,
            "Exact host safe, while empty-string fallback `h2 === \"\"` and `endsWith(\"example.com\")` MUST fire SSRF (2 hits); hits = {ju_hits:?}"
        );

        // 5. Python `set(x).issubset(CONST)` direction + `CONST_MAP[x]` + `jsonschema` rejecting `"type": "string"`
        let py_guards = r#"
import os, jsonschema

def py_subset_safe(request):
    x = request.args.get("x")
    if set(x).issubset("abcdef0123456789"):
        os.system(x)

def py_subset_reversed_vuln(request):
    x = request.args.get("x")
    if set("abc").issubset(set(x)):
        os.system(x)

def py_const_map_safe(request):
    k = request.args.get("k")
    m = {"a": "safe1", "b": "safe2"}
    os.system(m[k])

def py_jsonschema_string_vuln(request):
    x = request.args.get("x")
    schema = {"type": "string"}
    try:
        jsonschema.validate(x, schema)
    except Exception:
        return
    os.system(x)
"#;
        let mut pg_files = vec![parse_and_lower(0, "pg.py", "python", py_guards)];
        let (_, pg_hits) = solve_linked_workspace(&mut pg_files);
        let pfid = |n: &str| {
            pg_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            !pg_hits
                .iter()
                .any(|(g, h)| *g == pfid("py_subset_safe") && h.rule_id == 2),
            "set(x).issubset(hex) must clear CMDi; hits = {pg_hits:?}"
        );
        assert!(
            pg_hits
                .iter()
                .any(|(g, h)| *g == pfid("py_subset_reversed_vuln") && h.rule_id == 2),
            "Reversed set(\"abc\").issubset(set(x)) MUST still fire CMDi; hits = {pg_hits:?}"
        );
        assert!(
            !pg_hits
                .iter()
                .any(|(g, h)| *g == pfid("py_const_map_safe") && h.rule_id == 2),
            "CONST_MAP[k] lookup must return clean value; hits = {pg_hits:?}"
        );
        assert!(
            pg_hits
                .iter()
                .any(|(g, h)| *g == pfid("py_jsonschema_string_vuln") && h.rule_id == 2),
            "jsonschema with bare type:string MUST still fire CMDi; hits = {pg_hits:?}"
        );

        // 6. PHP `PHP_SAPI === 'cli'` branch + loose `in_array($x, [1, 2])` bypass
        let php_sapi = r#"<?php
if (PHP_SAPI === 'cli') {
    system($_GET['http_only']);
    system($argv[1]);
} else {
    system($_GET['web_live']);
}
$loose = $_GET['n'];
if (in_array($loose, [1, 2])) {
    system($loose);
}
"#;
        let mut sapi_files = vec![parse_and_lower(0, "sapi.php", "php", php_sapi)];
        let (_, sapi_hits) = solve_linked_workspace(&mut sapi_files);
        assert_eq!(
            sapi_hits.iter().filter(|(_, h)| h.rule_id == 2).count(),
            3,
            "PHP_SAPI==='cli' suppresses $_GET on cli branch while preserving $argv[1], web else $_GET, and loose in_array bypass (3 hits); hits = {sapi_hits:?}"
        );

        // 7. Koa single-param `(ctx)` entrypoint + Bash `curl --data-urlencode`
        let koa_src = r#"
const cp = require('child_process');
async function koaRoute(ctx) {
    cp.execSync(ctx.query.cmd);
}
function nonKoa(ctx) {
    cp.execSync(ctx.other());
}
"#;
        let mut koa_files = vec![parse_and_lower(0, "koa.js", "javascript", koa_src)];
        let (_, koa_hits) = solve_linked_workspace(&mut koa_files);
        let kfid = |n: &str| {
            koa_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            koa_hits.iter().any(|(g, h)| *g == kfid("koaRoute")
                && h.rule_id == 2
                && (h.taint_mask & ALL_SOURCE_BITS) != 0),
            "Koa single-param `(ctx)` accessing `ctx.query` MUST fire source-backed CMDi; hits = {koa_hits:?}"
        );
        assert!(
            !koa_files[0]
                .functions
                .iter()
                .find(|f| f.name == "nonKoa")
                .unwrap()
                .is_entrypoint
                && !koa_hits
                    .iter()
                    .any(|(g, h)| *g == kfid("nonKoa") && (h.taint_mask & ALL_SOURCE_BITS) != 0),
            "Non-Koa `(ctx)` must NOT be promoted to entrypoint; hits = {koa_hits:?}"
        );

        let bash_src = r#"#!/bin/bash
x="$1"
curl --data-urlencode "q=$x" https://example.com
curl --data-urlencode "$x" https://example.com
"#;
        let mut b_files = vec![parse_and_lower(0, "c.sh", "bash", bash_src)];
        let (_, b_hits) = solve_linked_workspace(&mut b_files);
        assert!(
            !b_hits.iter().any(|(_, h)| h.rule_id == 5),
            "Double-quoted --data-urlencode must NOT fire SSRF (rule 5); hits = {b_hits:?}"
        );
        assert_eq!(
            b_hits.iter().filter(|(_, h)| h.rule_id == 4).count(),
            1,
            "Unprefixed --data-urlencode \"$x\" without `=` MUST fire CWE-22 file read (rule 4) once; hits = {b_hits:?}"
        );
    }

    #[test]
    fn wave2b_track1_challenger_edge_cases_mnet_schemas_dirname_try_and_types() {
        use maple_runtime::{ALL_SOURCE_BITS, HAZ_MEM_OOB, HAZ_PATH, OP_CHARSET_GUARD, OP_SINK};

        // 1. Typed param soundness: PHP union `int|string $x` & Go `[]byte` MUST NOT be narrowed;
        //    C `int n` clears injection hazards while preserving `HAZ_MEM_OOB`.
        let php_union = r#"<?php
function unionParam(int|string $x) {
    system($x);
}
function intParam(int $n) {
    system($n);
}
function entry() {
    unionParam($_GET['a']);
    intParam($_GET['b']);
}
"#;
        let mut pu_files = vec![parse_and_lower(0, "union.php", "php", php_union)];
        let (_, pu_hits) = solve_linked_workspace(&mut pu_files);
        let pfid = |n: &str| {
            pu_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            pu_hits
                .iter()
                .any(|(g, h)| *g == pfid("unionParam") && h.rule_id == 2),
            "PHP `int|string $x` union MUST NOT be narrowed and must fire CMDi; hits = {pu_hits:?}"
        );
        assert!(
            !pu_hits
                .iter()
                .any(|(g, h)| *g == pfid("intParam") && h.rule_id == 2),
            "PHP scalar `int $n` must clear CMDi; hits = {pu_hits:?}"
        );

        let go_slice = r#"package main
import (
    "net/http"
    "os/exec"
)
func runBytes(b []byte) {
    exec.Command("sh", "-c", string(b)).Run()
}
func handler(w http.ResponseWriter, r *http.Request) {
    runBytes([]byte(r.URL.Query().Get("cmd")))
}
"#;
        let mut gs_files = vec![parse_and_lower(0, "s.go", "go", go_slice)];
        let (_, gs_hits) = solve_linked_workspace(&mut gs_files);
        let gfid = |n: &str| {
            gs_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            gs_hits
                .iter()
                .any(|(g, h)| *g == gfid("runBytes") && h.rule_id == 2),
            "Go `[]byte` slice MUST NOT be narrowed; hits = {gs_hits:?}"
        );

        let c_oob = r#"#include <stdlib.h>
void check_oob(int n) {
    int buf[8];
    buf[n] = 1;
}
int main(int argc, char **argv) {
    check_oob(atoi(argv[1]));
    return 0;
}
"#;
        let c_lowered = parse_and_lower(0, "oob.c", "c", c_oob);
        let check_fn = c_lowered
            .functions
            .iter()
            .find(|f| f.name == "check_oob")
            .unwrap();
        let has_oob_sanitized = check_fn
            .insts
            .iter()
            .any(|i| i.op == maple_runtime::OP_SANITIZE && (i.imm & HAZ_MEM_OOB) != 0);
        assert!(
            !has_oob_sanitized,
            "Typed C `int n` param MUST NEVER sanitize HAZ_MEM_OOB!"
        );

        // 2. C# exception-guarded `try { int.Parse(data); } catch { return; }`:
        //    clears SQLi on raw `data` ONLY when catch exits, AND still fires CRLF (rule 11)!
        let cs_try = r#"using System;
using System.Data.SqlClient;
using System.Web;
public class TryCtrl {
    public void SafeSqlStillCrlf(HttpRequest req, HttpResponse resp) {
        string data = req.QueryString["id"];
        try {
            int.Parse(data);
        } catch (Exception) {
            return;
        }
        new SqlCommand("SELECT * FROM t WHERE id = " + data).ExecuteReader();
        resp.AddHeader("X-Id", data);
    }
    public void FallthroughCatchVuln(HttpRequest req) {
        string data = req.QueryString["id"];
        try {
            int.Parse(data);
        } catch (Exception) {
            Console.WriteLine("ignored");
        }
        new SqlCommand("SELECT * FROM t WHERE id = " + data).ExecuteReader();
    }
}
"#;
        let mut cs_files = vec![parse_and_lower(0, "TryCtrl.cs", "csharp", cs_try)];
        let (_, cs_hits) = solve_linked_workspace(&mut cs_files);
        let csfid = |n: &str| {
            cs_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            !cs_hits
                .iter()
                .any(|(g, h)| *g == csfid("SafeSqlStillCrlf") && h.rule_id == 1),
            "Exiting-catch `int.Parse(data)` must clear SQLi on raw `data`; hits = {cs_hits:?}"
        );
        assert!(
            cs_hits
                .iter()
                .any(|(g, h)| *g == csfid("SafeSqlStillCrlf") && h.rule_id == 12),
            "`int.Parse` allows \\r\\n whitespace so CRLF Header Injection (rule 12) MUST still fire; hits = {cs_hits:?}"
        );
        assert!(
            cs_hits
                .iter()
                .any(|(g, h)| *g == csfid("FallthroughCatchVuln") && h.rule_id == 1),
            "Non-exiting catch MUST NOT clear SQLi; hits = {cs_hits:?}"
        );

        // 3. Java Jakarta `@Pattern` + `validator.validate(dto).isEmpty()`
        let java_jakarta = r#"import javax.servlet.http.*;
import javax.validation.constraints.Pattern;
import javax.validation.Validator;
public class Dto {
    @Pattern(regexp = "^[a-z0-9]+$")
    public String safeSlug;
    public String rawCmd;
}
public class JakartaCtrl {
    public void checked(HttpServletRequest req, Validator validator) throws Exception {
        Dto d = new Dto();
        d.safeSlug = req.getParameter("s");
        d.rawCmd = req.getParameter("r");
        if (validator.validate(d).isEmpty()) {
            Runtime.getRuntime().exec(d.safeSlug);
            Runtime.getRuntime().exec(d.rawCmd);
        }
    }
    public void unchecked(HttpServletRequest req) throws Exception {
        Dto d = new Dto();
        d.safeSlug = req.getParameter("s");
        Runtime.getRuntime().exec(d.safeSlug);
    }
}
"#;
        let mut jk_files = vec![parse_and_lower(0, "JakartaCtrl.java", "java", java_jakarta)];
        let (_, jk_hits) = solve_linked_workspace(&mut jk_files);
        let jfid = |n: &str| {
            jk_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert_eq!(
            jk_hits
                .iter()
                .filter(|(g, h)| *g == jfid("checked") && h.rule_id == 2)
                .count(),
            1,
            "`validator.validate(d).isEmpty()` must clear annotated `safeSlug` while still firing on unannotated `rawCmd`; hits = {jk_hits:?}"
        );
        assert!(
            jk_hits
                .iter()
                .any(|(g, h)| *g == jfid("unchecked") && h.rule_id == 2),
            "Uninvoked `@Pattern` MUST still fire CMDi; hits = {jk_hits:?}"
        );

        // 4. Ruby Rails `validates :slug, format: { with: /\A[a-z0-9]+\z/ }` vs unanchored `/^[a-z0-9]+$/`
        let ruby_rails = r#"class Item < ApplicationRecord
  validates :slug, format: { with: /\A[a-z0-9]+\z/ }
  validates :bad, format: { with: /^[a-z0-9]+$/ }

  def run(params)
    slug = params[:slug]
    bad = params[:bad]
    if valid?
      system(slug)
      system(bad)
    end
  end
end
"#;
        let mut rb_files = vec![parse_and_lower(0, "item.rb", "ruby", ruby_rails)];
        let (_, rb_hits) = solve_linked_workspace(&mut rb_files);
        let rfid = |n: &str| {
            rb_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert_eq!(
            rb_hits
                .iter()
                .filter(|(g, h)| *g == rfid("run") && h.rule_id == 2)
                .count(),
            1,
            "Ruby `\\A...\\z` validates clears `slug`, while multiline-vulnerable `/^...$/` MUST still fire CMDi; hits = {rb_hits:?}"
        );

        // 5. `dirname(p) !== base` (Red-Team 4):
        //    - Uncanonicalized `p` (`dirname("/var/data/..") === "/var/data"`) MUST still fire Path Traversal!
        //    - Dynamic `base` (`path.dirname(p) !== req.query.dir`) MUST still fire Path Traversal!
        //    - Canonicalized `path.resolve(p)` with constant base clears `HAZ_PATH` WITHOUT stripping `/` from charset!
        let js_dir = r#"const path = require('path');
const fs = require('fs');
const cp = require('child_process');
function uncanonVuln(req) {
    const p = req.query.p;
    if (path.dirname(p) !== "/var/data") return;
    fs.readFileSync(p);
}
function dynamicBaseVuln(req) {
    const p = path.resolve(req.query.p);
    if (path.dirname(p) !== req.query.dir) return;
    fs.readFileSync(p);
}
function canonConstBaseSafePathStillCmdi(req) {
    const p = path.resolve(req.query.p);
    if (path.dirname(p) !== "/var/data") return;
    fs.readFileSync(p);
    cp.execSync(p);
}
"#;
        let mut dir_files = vec![parse_and_lower(0, "dir.js", "javascript", js_dir)];
        let (_, dir_hits) = solve_linked_workspace(&mut dir_files);
        let dfid = |n: &str| {
            dir_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            dir_hits
                .iter()
                .any(|(g, h)| *g == dfid("uncanonVuln") && h.rule_id == 4),
            "Uncanonicalized `dirname(p) !== \"/var/data\"` MUST still fire Path Traversal; hits = {dir_hits:?}"
        );
        assert!(
            dir_hits
                .iter()
                .any(|(g, h)| *g == dfid("dynamicBaseVuln") && h.rule_id == 4),
            "Dynamic RHS `dirname(p) !== req.query.dir` MUST still fire Path Traversal; hits = {dir_hits:?}"
        );
        assert!(
            !dir_hits
                .iter()
                .any(|(g, h)| *g == dfid("canonConstBaseSafePathStillCmdi") && h.rule_id == 4),
            "Canonicalized `path.resolve(p)` + constant `dirname(p) === \"/var/data\"` clears Path Traversal; hits = {dir_hits:?}"
        );
        assert!(
            dir_hits
                .iter()
                .any(|(g, h)| *g == dfid("canonConstBaseSafePathStillCmdi") && h.rule_id == 2),
            "`dirname` guard must NOT claim `p` lacks shell metachars -> CMDi MUST still fire; hits = {dir_hits:?}"
        );
        let _ = (OP_CHARSET_GUARD, HAZ_PATH);

        // 6. MNet & HTML-hint laws:
        //    - `<rdb-file-name>` / `Array<T>` do NOT trigger speculative XSS; `<div>` DOES
        //    - Rust ADT `MyEnum::Exec(x)` does NOT emit speculative CMDi sink
        //    - 0-arg receiver `obj.read()` does NOT emit speculative MNet sink
        //    - Python module-level `PAT = re.compile(...)` -> `PAT.search(x)` does NOT emit speculative LDAPI
        let rs_adt = r#"
enum Action { Exec(String) }
fn handle(req_val: String) -> Action {
    let _x = req_val.read();
    Action::Exec(req_val)
}
"#;
        let rs_lowered = parse_and_lower(0, "adt.rs", "rust", rs_adt);
        let handle_fn = rs_lowered
            .functions
            .iter()
            .find(|f| f.name == "handle")
            .unwrap();
        assert!(
            !handle_fn.insts.iter().any(|i| i.op == OP_SINK),
            "Rust ADT constructor `Action::Exec(x)` and 0-arg `req_val.read()` MUST NOT emit speculative OP_SINK!"
        );

        let py_re = r#"import re
PAT = re.compile(r"^[a-z]+$")
def check(request):
    x = request.args.get("x")
    m = PAT.search(x)
    return m
"#;
        let mut py_re_files = vec![parse_and_lower(0, "re_mod.py", "python", py_re)];
        let (_, py_re_hits) = solve_linked_workspace(&mut py_re_files);
        assert!(
            !py_re_hits
                .iter()
                .any(|(_, h)| h.rule_id == 10 && (h.taint_mask & ALL_SOURCE_BITS) != 0),
            "Module-level `PAT = re.compile(...)` -> `PAT.search(x)` MUST NOT emit speculative LDAPI; hits = {py_re_hits:?}"
        );

        assert!(!lower::contains_real_html_tag("usage: cmd <rdb-file-name>"));
        assert!(!lower::contains_real_html_tag("Array<T>"));
        assert!(lower::contains_real_html_tag("<div>hello</div>"));
        assert!(lower::contains_real_html_tag("<script src=x>"));
    }

    #[test]
    fn wave2b_track1_red_team_auditor_11_pocs_and_2_empirical_fixes() {
        use maple_runtime::{ALL_SOURCE_BITS, OP_TYPESTATE, TS_MAYBE_NULL, TS_OP_CHECK};

        // PoC 1: `lower_try_stmt` & `extract_try_validator_guards`
        let cs_try_bypasses = r#"using System;
using System.Data.SqlClient;
using System.Globalization;
using System.Web;
public class TryBypasses {
    public void CatchTaintedFallback(HttpRequest req) {
        string data = req.QueryString["id"];
        try {
            int.Parse(data);
        } catch (Exception) {
            data = req.QueryString["fallback"];
        }
        new SqlCommand("SELECT * FROM t WHERE id = " + data).ExecuteReader();
    }
    public void ConditionalTryParse(HttpRequest req, bool strictMode) {
        string data = req.QueryString["id"];
        try {
            if (strictMode) {
                int.Parse(data);
            }
        } catch (Exception) {
            return;
        }
        new SqlCommand("SELECT * FROM t WHERE id = " + data).ExecuteReader();
    }
    public void TwoArgNumberStyles(HttpRequest req) {
        string data = req.QueryString["id"];
        try {
            int.Parse(data, NumberStyles.Any);
        } catch (Exception) {
            return;
        }
        new SqlCommand("SELECT * FROM t WHERE id = " + data).ExecuteReader();
    }
    public void DoubleParseStillCrlf(HttpRequest req, HttpResponse resp) {
        string data = req.QueryString["v"];
        try {
            double.Parse(data);
        } catch (Exception) {
            return;
        }
        resp.AddHeader("X-Val", data);
    }
    public void UnknownValidateWildcard(HttpRequest req) {
        string data = req.QueryString["cmd"];
        try {
            validateUser(data);
        } catch (Exception) {
            return;
        }
        new SqlCommand("SELECT * FROM t WHERE id = " + data).ExecuteReader();
    }
}
"#;
        let mut cst_files = vec![parse_and_lower(
            0,
            "TryBypasses.cs",
            "csharp",
            cs_try_bypasses,
        )];
        let (_, cst_hits) = solve_linked_workspace(&mut cst_files);
        let ctfid = |n: &str| {
            cst_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            cst_hits
                .iter()
                .any(|(g, h)| *g == ctfid("CatchTaintedFallback") && h.rule_id == 1),
            "Catch assigning tainted fallback MUST still fire SQLi; hits = {cst_hits:?}"
        );
        assert!(
            cst_hits
                .iter()
                .any(|(g, h)| *g == ctfid("ConditionalTryParse") && h.rule_id == 1),
            "Conditional `if (strictMode) int.Parse(data)` inside try MUST still fire SQLi; hits = {cst_hits:?}"
        );
        assert!(
            cst_hits
                .iter()
                .any(|(g, h)| *g == ctfid("TwoArgNumberStyles") && h.rule_id == 1),
            "2-arg `int.Parse(data, NumberStyles.Any)` MUST still fire SQLi; hits = {cst_hits:?}"
        );
        assert!(
            cst_hits
                .iter()
                .any(|(g, h)| *g == ctfid("DoubleParseStillCrlf") && h.rule_id == 12),
            "`double.Parse` allows \\r\\n so CRLF Header Injection (rule 12) MUST fire; hits = {cst_hits:?}"
        );
        assert!(
            cst_hits
                .iter()
                .any(|(g, h)| *g == ctfid("UnknownValidateWildcard") && h.rule_id == 1),
            "Removed catch-all `validate*` wildcard MUST NOT suppress SQLi; hits = {cst_hits:?}"
        );

        // PoC 1b & 2: `from jsonschema import validate`, `"format": "uuid"`, `"description": "integer"`, union schemas
        let py_schema_bypasses = r#"import os
from jsonschema import validate

def schema_string_vuln(request):
    x = request.args.get("x")
    try:
        validate(x, {"type": "string"})
    except Exception:
        return
    os.system(x)

def schema_format_uuid_vuln(request):
    x = request.args.get("x")
    try:
        validate(x, {"format": "uuid"})
    except Exception:
        return
    os.system(x)

def schema_description_int_vuln(request):
    x = request.args.get("x")
    try:
        validate(x, {"description": "an integer value"})
    except Exception:
        return
    os.system(x)

def schema_anyof_vuln(request):
    x = request.args.get("x")
    try:
        validate(x, {"anyOf": [{"type": "integer"}, {"type": "string"}]})
    except Exception:
        return
    os.system(x)

def schema_union_type_vuln(request):
    x = request.args.get("x")
    try:
        validate(x, {"type": ["integer", "string"]})
    except Exception:
        return
    os.system(x)

def schema_integer_safe(request):
    x = request.args.get("x")
    try:
        validate(x, {"type": "integer"})
    except Exception:
        return
    os.system(x)
"#;
        let mut ps_files = vec![parse_and_lower(0, "jsch.py", "python", py_schema_bypasses)];
        let (_, ps_hits) = solve_linked_workspace(&mut ps_files);
        let psfid = |n: &str| {
            ps_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        for vuln_fn in [
            "schema_string_vuln",
            "schema_format_uuid_vuln",
            "schema_description_int_vuln",
            "schema_anyof_vuln",
            "schema_union_type_vuln",
        ] {
            assert!(
                ps_hits
                    .iter()
                    .any(|(g, h)| *g == psfid(vuln_fn) && h.rule_id == 2),
                "JSON Schema bypass `{vuln_fn}` MUST still fire CMDi; hits = {ps_hits:?}"
            );
        }
        assert!(
            !ps_hits
                .iter()
                .any(|(g, h)| *g == psfid("schema_integer_safe") && h.rule_id == 2),
            "Strict `validate(x, {{\"type\": \"integer\"}})` must clear CMDi; hits = {ps_hits:?}"
        );

        // PoC 3: URL non-empty fallback `|| "api.example.com"`, ternary `isAdmin ? "safe" : cmd`,
        //        scheme-only `parsed.scheme == "https"`, and URL host check MUST NOT clear XSS on full URL!
        let js_url_pocs = r#"const cp = require('child_process');
function nonEmptyFallbackVuln(req) {
    const u = req.query.u;
    const h = new URL(String(u)).hostname || "api.example.com";
    if (h === "api.example.com") {
        fetch(u);
    }
}
function ternaryConstantBypass(req, isAdmin) {
    const cmd = req.query.cmd;
    if ((isAdmin ? "safe" : cmd) === "safe") {
        cp.execSync(cmd);
    }
}
function schemeOnlyVuln(req) {
    const u = req.query.u;
    const p = new URL(String(u));
    if (p.protocol === "https:") {
        fetch(u);
    }
}
function hostCheckStillXss(req, res) {
    const u = req.query.u;
    const h = new URL(String(u)).hostname;
    if (h === "api.example.com") {
        fetch(u);
        res.send(u);
    }
}
"#;
        let mut ju_files = vec![parse_and_lower(0, "url_pocs.js", "javascript", js_url_pocs)];
        let (_, ju_hits) = solve_linked_workspace(&mut ju_files);
        let jufid = |n: &str| {
            ju_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            ju_hits
                .iter()
                .any(|(g, h)| *g == jufid("nonEmptyFallbackVuln") && h.rule_id == 5),
            "`hostname || \"api.example.com\"` fallback MUST still fire SSRF; hits = {ju_hits:?}"
        );
        assert!(
            ju_hits
                .iter()
                .any(|(g, h)| *g == jufid("ternaryConstantBypass") && h.rule_id == 2),
            "`(isAdmin ? \"safe\" : cmd) === \"safe\"` MUST still fire CMDi; hits = {ju_hits:?}"
        );
        assert!(
            ju_hits
                .iter()
                .any(|(g, h)| *g == jufid("schemeOnlyVuln") && h.rule_id == 5),
            "Scheme-only `protocol === \"https:\"` MUST still fire SSRF; hits = {ju_hits:?}"
        );
        assert!(
            !ju_hits
                .iter()
                .any(|(g, h)| *g == jufid("hostCheckStillXss") && h.rule_id == 5),
            "Exact hostname check clears SSRF on `fetch(u)`; hits = {ju_hits:?}"
        );
        assert!(
            ju_hits
                .iter()
                .any(|(g, h)| *g == jufid("hostCheckStillXss") && h.rule_id == 3),
            "Hostname check MUST NOT narrow full URL `u` charset -> `res.send(u)` MUST fire XSS; hits = {ju_hits:?}"
        );

        // PoC 5: Mutable allowlists, `req.body.includes(x)`, PHP loose `in_array`, dynamic `x in self.user_list`,
        //        string `x in "abc; id"`, and Go non-const `allowedMap[x]`
        let py_allow_pocs = r#"import os
def mutated_list_vuln(request):
    x = request.args.get("x")
    allowed = ["a", "b"]
    allowed.append(x)
    if x in allowed:
        os.system(x)

def string_in_vuln(request):
    x = request.args.get("x")
    if x in "abc; id":
        os.system(x)

def dynamic_attr_in_vuln(self, request):
    x = request.args.get("x")
    if x in self.user_list:
        os.system(x)
"#;
        let mut pa_files = vec![parse_and_lower(0, "allow.py", "python", py_allow_pocs)];
        let (_, pa_hits) = solve_linked_workspace(&mut pa_files);
        let pafid = |n: &str| {
            pa_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        for f in [
            "mutated_list_vuln",
            "string_in_vuln",
            "dynamic_attr_in_vuln",
        ] {
            assert!(
                pa_hits
                    .iter()
                    .any(|(g, h)| *g == pafid(f) && h.rule_id == 2),
                "Python allowlist bypass `{f}` MUST fire CMDi; hits = {pa_hits:?}"
            );
        }

        let js_req_inc = r#"const cp = require('child_process');
function bodyIncludesVuln(req) {
    const x = req.query.x;
    if (req.body.includes(x)) {
        cp.execSync(x);
    }
}
"#;
        let mut jri_files = vec![parse_and_lower(0, "inc.js", "javascript", js_req_inc)];
        let (_, jri_hits) = solve_linked_workspace(&mut jri_files);
        assert!(
            jri_hits.iter().any(|(_, h)| h.rule_id == 2),
            "`req.body.includes(x)` MUST fire CMDi; hits = {jri_hits:?}"
        );

        let php_in_arr = r#"<?php
function phpInArrayBypasses() {
    $x = $_GET['x'];
    if (in_array($x, $_POST, true)) { system($x); }
    if (in_array($x, ["a", "b"])) { system($x); }
    if (in_array($x, ["a", 0], true)) { system($x); }
    if (in_array($x, ["a", "b"], true)) { system($x); }
}
"#;
        let mut pia_files = vec![parse_and_lower(0, "inarr.php", "php", php_in_arr)];
        let (_, pia_hits) = solve_linked_workspace(&mut pia_files);
        assert_eq!(
            pia_hits.iter().filter(|(_, h)| h.rule_id == 2).count(),
            3,
            "Dynamic $_POST, loose in_array without true, and non-string 0 MUST all fire (3 hits), strict string-only is safe; hits = {pia_hits:?}"
        );

        let go_name_bypass = r#"package main
import (
    "net/http"
    "os"
)
func handler(w http.ResponseWriter, r *http.Request, allowedMap map[string]bool) {
    p := r.URL.Query().Get("p")
    if !allowedMap[p] {
        return
    }
    os.ReadFile(p)
}
"#;
        let mut gn_files = vec![parse_and_lower(0, "gn.go", "go", go_name_bypass)];
        let (_, gn_hits) = solve_linked_workspace(&mut gn_files);
        assert!(
            gn_hits.iter().any(|(_, h)| h.rule_id == 4),
            "Dynamic Go map named `allowedMap` MUST NOT suppress Path Traversal; hits = {gn_hits:?}"
        );

        // PoC 6: Lambda lifting — direct call then mutate+escape, mutate after escape, field/array store, Ruby `f.call`
        let js_lam_pocs = r#"const cp = require('child_process');
function callThenMutateEscape(req) {
    let x = "safe";
    const f = () => cp.execSync(x);
    f();
    x = req.query.cmd;
    registerLater(f);
}
function mutateAfterEscape(req) {
    let x = "safe";
    const f = () => cp.execSync(x);
    registerLater(f);
    x = req.query.cmd;
}
function storeFieldAndArray(req, obj, handlers) {
    const x = req.query.cmd;
    obj.cb = () => cp.execSync(x);
    handlers.push(() => cp.execSync(x));
}
"#;
        let mut jl_files = vec![parse_and_lower(0, "lam.js", "javascript", js_lam_pocs)];
        let (_, jl_hits) = solve_linked_workspace(&mut jl_files);
        let jlfid = |n: &str| {
            jl_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        for f in [
            "callThenMutateEscape",
            "mutateAfterEscape",
            "storeFieldAndArray",
        ] {
            assert!(
                jl_hits.iter().any(|(g, h)| *g == jlfid(f)
                    && h.rule_id == 2
                    && (h.taint_mask & ALL_SOURCE_BITS) != 0),
                "Lambda escape PoC `{f}` MUST fire CMDi; hits = {jl_hits:?}"
            );
        }

        let rb_lam = r#"def run_rb(params)
  cmd = params[:cmd]
  f = -> { system(cmd) }
  f.call
end
"#;
        let mut rbl_files = vec![parse_and_lower(0, "lam.rb", "ruby", rb_lam)];
        let (_, rbl_hits) = solve_linked_workspace(&mut rbl_files);
        assert!(
            rbl_hits
                .iter()
                .any(|(_, h)| h.rule_id == 2 && (h.taint_mask & ALL_SOURCE_BITS) != 0),
            "Ruby `f = -> {{ system(cmd) }}; f.call` MUST invoke lifted lambda and fire CMDi; hits = {rbl_hits:?}"
        );

        // PoC 7: Declarative schemas — custom Java `.validate(x)` sink, setter invalidation,
        //        commented/@Pattern(groups/flags), Rails conditional `if:` & unknown `obj.valid?`
        let java_schema_pocs = r#"import javax.servlet.http.*;
import javax.validation.constraints.Pattern;
import javax.validation.Validator;
public class BadDto {
    // @Pattern(regexp = "^[a-z]+$")
    public String commented;
    @Pattern(regexp = "^[a-z]+$", groups = Other.class)
    public String grouped;
    @Pattern(regexp = "^[a-z]+$", flags = Pattern.Flag.MULTILINE)
    public String flagged;
    @Pattern(regexp = "^[a-z]+$")
    public String mutated;
}
public class CustomVal {
    public boolean validate(String s) throws Exception {
        Runtime.getRuntime().exec(s);
        return true;
    }
}
public class SchemaPocs {
    public void runPocs(HttpServletRequest req, Validator validator) throws Exception {
        BadDto d = new BadDto();
        d.commented = req.getParameter("a");
        d.grouped = req.getParameter("b");
        d.flagged = req.getParameter("c");
        d.mutated = req.getParameter("d");
        if (validator.validate(d).isEmpty()) {
            Runtime.getRuntime().exec(d.commented);
            Runtime.getRuntime().exec(d.grouped);
            Runtime.getRuntime().exec(d.flagged);
            d.setMutated(req.getParameter("evil"));
            Runtime.getRuntime().exec(d.mutated);
        }
        new CustomVal().validate(req.getParameter("x"));
    }
}
"#;
        let mut jsp_files = vec![parse_and_lower(
            0,
            "SchemaPocs.java",
            "java",
            java_schema_pocs,
        )];
        let (_, jsp_hits) = solve_linked_workspace(&mut jsp_files);
        let run_pocs_id = jsp_files[0]
            .functions
            .iter()
            .find(|f| f.name == "runPocs")
            .unwrap()
            .func_id;
        assert!(
            jsp_hits
                .iter()
                .filter(|(g, h)| *g == run_pocs_id
                    && h.rule_id == 2
                    && (h.taint_mask & ALL_SOURCE_BITS) != 0)
                .count()
                >= 5,
            "Commented, grouped, flagged, setter-mutated @Pattern + custom validate() MUST all fire CMDi (>=5 hits); hits = {jsp_hits:?}"
        );

        let rb_val_pocs = r#"class CondModel
  validates :slug, format: { with: /\A[a-z]+\z/ }, if: :strict?
  def run_cond(params)
    slug = params[:slug]
    if valid?
      system(slug)
    end
  end
end
def run_unknown(params)
  x = params[:x]
  u = UnknownModel.new
  if u.valid?
    system(x)
  end
end
"#;
        let mut rvp_files = vec![parse_and_lower(0, "vp.rb", "ruby", rb_val_pocs)];
        let (_, rvp_hits) = solve_linked_workspace(&mut rvp_files);
        assert_eq!(
            rvp_hits
                .iter()
                .filter(|(_, h)| h.rule_id == 2 && (h.taint_mask & ALL_SOURCE_BITS) != 0)
                .count(),
            2,
            "Rails conditional `if:` and unknown `u.valid?` MUST both fire CMDi (2 hits); hits = {rvp_hits:?}"
        );

        // PoC 8: C `regcomp` dynamic flags + recompile invalidation + `strncmp`
        let c_pocs = r#"#include <regex.h>
#include <stdlib.h>
#include <string.h>
void reg_dynamic_flags(char *x, int flags) {
    regex_t re;
    regcomp(&re, "^[a-z]+$", flags);
    if (regexec(&re, x, 0, NULL, 0) == 0) { system(x); }
}
void reg_recompiled_unsafe(char *x, char *pat) {
    regex_t re;
    regcomp(&re, "^[a-z]+$", REG_EXTENDED);
    regcomp(&re, pat, REG_EXTENDED);
    if (regexec(&re, x, 0, NULL, 0) == 0) { system(x); }
}
void strncmp_bypass(char *x) {
    if (strncmp(x, "ok", 2) == 0) { system(x); }
}
int main(int argc, char **argv) {
    reg_dynamic_flags(argv[1], argc);
    reg_recompiled_unsafe(argv[1], argv[2]);
    strncmp_bypass(argv[1]);
    return 0;
}
"#;
        let mut cp_files = vec![parse_and_lower(0, "cpocs.c", "c", c_pocs)];
        let (_, cp_hits) = solve_linked_workspace(&mut cp_files);
        let cfid = |n: &str| {
            cp_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        for f in [
            "reg_dynamic_flags",
            "reg_recompiled_unsafe",
            "strncmp_bypass",
        ] {
            assert!(
                cp_hits.iter().any(|(g, h)| *g == cfid(f) && h.rule_id == 2),
                "C PoC `{f}` MUST fire CMDi; hits = {cp_hits:?}"
            );
        }

        // PoC 9 & 10 & 11: PHP `+=`, bare PHP `UUID`, SnakeYAML ternary/comment, PHP_SAPI mixed source,
        //                  Bash single-token `--data-urlencode="$x"`, Koa word boundary, C `p[1][0] = '\0'` deref
        let php_misc = r#"<?php
function phpUuidVuln(UUID $u) {
    system($u);
}
function phpCliMixed() {
    $x = $_GET['a'] . $argv[1];
    if (PHP_SAPI === 'cli') {
        system($x);
    }
}
function phpPlusEqSafe() {
    $n = 0;
    $n += $_GET['n'];
    system($n);
    if ($n != 0) {
        system($_GET['after']);
    }
}
function entry() {
    phpUuidVuln($_GET['u']);
}
"#;
        let mut pm_files = vec![parse_and_lower(0, "misc.php", "php", php_misc)];
        let (_, pm_hits) = solve_linked_workspace(&mut pm_files);
        let pmfid = |n: &str| {
            pm_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            pm_hits
                .iter()
                .any(|(g, h)| *g == pmfid("entry") && h.rule_id == 2),
            "Bare non-Java PHP `UUID` parameter MUST NOT be narrowed; hits = {pm_hits:?}"
        );
        assert!(
            pm_hits
                .iter()
                .any(|(g, h)| *g == pmfid("phpCliMixed") && h.rule_id == 2),
            "PHP_SAPI==='cli' MUST preserve BIT_CLI_ARG on mixed `$_GET['a'] . $argv[1]`; hits = {pm_hits:?}"
        );
        assert_eq!(
            pm_hits
                .iter()
                .filter(|(g, h)| *g == pmfid("phpPlusEqSafe") && h.rule_id == 2)
                .count(),
            1,
            "PHP `$n = 0; $n += $_GET['n'];` narrows `$n` cleanly WITHOUT freezing `$n == 0` so `if ($n != 0)` stays reachable (1 hit); hits = {pm_hits:?}"
        );

        let java_yaml_pocs = r#"import org.yaml.snakeyaml.Yaml;
import org.yaml.snakeyaml.constructor.Constructor;
import org.yaml.snakeyaml.constructor.SafeConstructor;
import javax.servlet.http.HttpServletRequest;
public class YamlPocs {
    public void ternaryVuln(HttpServletRequest req, boolean useSafe) {
        Yaml y = new Yaml(useSafe ? new SafeConstructor() : new Constructor());
        y.load(req.getParameter("y"));
    }
    public void commentVuln(HttpServletRequest req) {
        Yaml y = new Yaml(/* SafeConstructor */ new Constructor());
        y.load(req.getParameter("y"));
    }
}
"#;
        let mut jy_files = vec![parse_and_lower(0, "YamlPocs.java", "java", java_yaml_pocs)];
        let (_, jy_hits) = solve_linked_workspace(&mut jy_files);
        assert_eq!(
            jy_hits.iter().filter(|(_, h)| h.rule_id == 6).count(),
            2,
            "SnakeYAML ternary & comment bypasses MUST both fire Deser (rule 6); hits = {jy_hits:?}"
        );

        let bash_eq = r#"#!/bin/bash
x="$1"
curl --data-urlencode="q=$x" https://example.com
curl --data-urlencode="$x" https://example.com
"#;
        let mut beq_files = vec![parse_and_lower(0, "eq.sh", "bash", bash_eq)];
        let (_, beq_hits) = solve_linked_workspace(&mut beq_files);
        assert_eq!(
            beq_hits.iter().filter(|(_, h)| h.rule_id == 4).count(),
            1,
            "Single-token `--data-urlencode=\"$x\"` MUST fire CWE-22 once while `q=$x` is safe; hits = {beq_hits:?}"
        );

        let koa_wb = r#"const cp = require('child_process');
function notKoaWordBoundary(a) {
    data.body = 1;
    const x = data.request.url;
    cp.execSync(a);
}
"#;
        let koa_wb_lf = parse_and_lower(0, "kwb.js", "javascript", koa_wb);
        assert!(
            !koa_wb_lf
                .functions
                .iter()
                .find(|f| f.name == "notKoaWordBoundary")
                .unwrap()
                .is_entrypoint,
            "`data.body` / `data.request.url` MUST NOT promote parameter `a` to Koa entrypoint!"
        );

        let c_null_trunc = r#"#include <stdlib.h>
void null_trunc(char **p) {
    p = NULL;
    p[1][0] = '\0';
}
"#;
        let cnt_lf = parse_and_lower(0, "nt.c", "c", c_null_trunc);
        let nt_fn = cnt_lf
            .functions
            .iter()
            .find(|f| f.name == "null_trunc")
            .unwrap();
        assert!(
            nt_fn
                .insts
                .iter()
                .any(|i| i.op == OP_TYPESTATE && i.aux == TS_OP_CHECK && i.imm == TS_MAYBE_NULL),
            "`p[1][0] = '\\0'` MUST still emit null-deref check before returning!"
        );

        // Empirical Fix #12: TypeScript `as_expression` unwrap (XXE TP preserved + `as number` NOT narrowed!)
        let ts_as = r#"import * as libxmljs from 'libxmljs';
import { execSync } from 'child_process';
export function tsAsTests(req: any, res: any) {
    const doc = libxmljs.parseXml(req.body as string, { noent: true });
    execSync(req.query.cmd as number);
    res.send(doc);
}
"#;
        let mut ts_files = vec![parse_and_lower(0, "as.ts", "typescript", ts_as)];
        let (_, ts_hits) = solve_linked_workspace(&mut ts_files);
        assert!(
            ts_hits.iter().any(|(_, h)| h.rule_id == 7),
            "TS `libxmljs.parseXml(req.body as string, ...)` MUST fire XXE (rule 7); hits = {ts_hits:?}"
        );
        assert!(
            ts_hits.iter().any(|(_, h)| h.rule_id == 2),
            "TS `req.query.cmd as number` MUST NOT narrow (zero runtime check) and must fire CMDi; hits = {ts_hits:?}"
        );

        // Empirical Fix #13: FastAPI `solve_dependencies` returning `SolvedDependency(...)` -> 0 XSS FPs,
        //                    while genuine HTML route returns STILL fire XSS!
        let fastapi_src = r#"from typing import Union
from fastapi import Request, WebSocket

async def solve_dependencies(*, request: Union[Request, WebSocket]):
    values = request.query_params
    return SolvedDependency(values=values, errors=[])

@app.get("/greet")
def greet(request):
    name = request.args.get("name")
    return f"<h1>Hello {name}</h1>"
"#;
        let mut fa_files = vec![parse_and_lower(0, "deps.py", "python", fastapi_src)];
        let (_, fa_hits) = solve_linked_workspace(&mut fa_files);
        let fafid = |n: &str| {
            fa_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            !fa_hits
                .iter()
                .any(|(g, h)| *g == fafid("solve_dependencies") && h.rule_id == 3),
            "FastAPI `solve_dependencies` returning `SolvedDependency(...)` MUST emit 0 XSS hits; hits = {fa_hits:?}"
        );
        assert!(
            fa_hits
                .iter()
                .any(|(g, h)| *g == fafid("greet") && h.rule_id == 3),
            "Genuine FastAPI HTML route return MUST still fire XSS; hits = {fa_hits:?}"
        );
    }

    #[test]
    fn wave3_rescan_php_array_swift_init_and_flat_parity() {
        // 1. PHP `array("users", "connexions")` constant string-array allowlist tracking
        //    (safe strict `in_array` -> 0 SQLi; loose `in_array`, mixed non-str, and mutated -> MUST fire SQLi!)
        let php_safe = r#"
$tainted = `cat /tmp/tainted.txt`;
$legal_table = array("users", "connexions");
if (in_array($tainted, $legal_table, true)) {
    $tainted = $tainted;
} else {
    $tainted = $legal_table[0];
}
$query = "SELECT * FROM '" . $tainted . "'";
$res = mysql_query($query);
"#;
        let mut php_safe_files = vec![parse_and_lower(0, "safe_arr.php", "php_only", php_safe)];
        let (_, php_safe_hits) = solve_linked_workspace(&mut php_safe_files);
        assert!(
            !php_safe_hits.iter().any(|(_, h)| h.rule_id == 1),
            "PHP `array(\"users\", \"connexions\")` + strict `in_array(..., true)` MUST emit 0 SQLi hits; hits = {php_safe_hits:?}"
        );

        let php_bypasses = r#"<?php
function loose_in_array() {
    $tainted = $_GET['tbl'];
    $legal_table = array("users", "connexions");
    if (in_array($tainted, $legal_table)) {
        mysql_query("SELECT * FROM " . $tainted);
    }
}
function mixed_bool_array() {
    $tainted = $_GET['tbl'];
    $legal_table = array("users", true);
    if (in_array($tainted, $legal_table, true)) {
        mysql_query("SELECT * FROM " . $tainted);
    }
}
function mixed_zero_array() {
    $tainted = $_GET['tbl'];
    $legal_table = array("users", 0);
    if (in_array($tainted, $legal_table, true)) {
        mysql_query("SELECT * FROM " . $tainted);
    }
}
function mutated_array() {
    $tainted = $_GET['tbl'];
    $legal_table = array("users", "connexions");
    $legal_table[] = $_GET['extra'];
    if (in_array($tainted, $legal_table, true)) {
        mysql_query("SELECT * FROM " . $tainted);
    }
}
function mutated_array_push() {
    $tainted = $_GET['tbl'];
    $legal_table = array("users", "connexions");
    array_push($legal_table, $_GET['extra']);
    if (in_array($tainted, $legal_table, true)) {
        mysql_query("SELECT * FROM " . $tainted);
    }
}
function mutated_ns_array_push() {
    $tainted = $_GET['tbl'];
    $legal_table = array("users", "connexions");
    \array_push($legal_table, $_GET['extra']);
    if (in_array($tainted, $legal_table, true)) {
        mysql_query("SELECT * FROM " . $tainted);
    }
}
function mutated_array_splice() {
    $tainted = $_GET['tbl'];
    $legal_table = array("users", "connexions");
    array_splice($legal_table, 0, 0, [$_GET['extra']]);
    if (in_array($tainted, $legal_table, true)) {
        mysql_query("SELECT * FROM " . $tainted);
    }
}
function strict_safe_php_mode() {
    $tainted = $_GET['tbl'];
    $legal_table = array("users", "connexions");
    if (in_array($tainted, $legal_table, true)) {
        mysql_query("SELECT * FROM " . $tainted);
    }
}
"#;
        let mut php_bp_files = vec![parse_and_lower(0, "bypasses.php", "php", php_bypasses)];
        let (_, php_bp_hits) = solve_linked_workspace(&mut php_bp_files);
        let p_fid = |n: &str| {
            php_bp_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        for vuln_fn in [
            "loose_in_array",
            "mixed_bool_array",
            "mixed_zero_array",
            "mutated_array",
            "mutated_array_push",
            "mutated_ns_array_push",
            "mutated_array_splice",
        ] {
            assert!(
                php_bp_hits
                    .iter()
                    .any(|(g, h)| *g == p_fid(vuln_fn) && h.rule_id == 1),
                "PHP `{vuln_fn}` MUST still fire SQLi (rule 1); hits = {php_bp_hits:?}"
            );
        }
        assert!(
            !php_bp_hits
                .iter()
                .any(|(g, h)| *g == p_fid("strict_safe_php_mode") && h.rule_id == 1),
            "PHP `strict_safe_php_mode` MUST emit 0 SQLi hits; hits = {php_bp_hits:?}"
        );

        // 2. Swift `.init(string: html)` implicit member initializer taint propagation
        let swift_xss = r#"import Vapor

struct GreetingRoutes {
    private func htmlEscape(_ s: String) -> String {
        s.replacingOccurrences(of: "&", with: "&amp;")
            .replacingOccurrences(of: "<", with: "&lt;")
            .replacingOccurrences(of: ">", with: "&gt;")
            .replacingOccurrences(of: "\"", with: "&quot;")
            .replacingOccurrences(of: "'", with: "&#39;")
    }

    func greetUnsafe(req: Request) throws -> Response {
        let name = try req.query.get(String.self, at: "name")
        let html = "<html><body><h1>Hello \(name)</h1></body></html>"
        var headers = HTTPHeaders()
        headers.add(name: .contentType, value: "text/html; charset=utf-8")
        return Response(status: .ok, headers: headers, body: .init(string: html))
    }

    func renderHelpUnsafe(req: Request) -> Response {
        let ref = req.headers.first(name: .referer) ?? "unknown"
        let body = "<p>Return to <a href='\(ref)'>previous page</a></p>"
        return Response(status: .ok, headers: ["Content-Type": "text/html"], body: .init(string: body))
    }

    func explicitInitUnsafe(req: Request) throws -> Response {
        let name = try req.query.get(String.self, at: "name")
        let html = "<div>\(name)</div>"
        return Response(status: .ok, body: Response.Body.init(string: html))
    }

    func greetSafe(req: Request) throws -> Response {
        let name = htmlEscape(try req.query.get(String.self, at: "name"))
        let html = "<html><body><h1>Hello \(name)</h1></body></html>"
        var headers = HTTPHeaders()
        headers.add(name: .contentType, value: "text/html; charset=utf-8")
        return Response(status: .ok, headers: headers, body: .init(string: html))
    }
}
"#;
        let mut sw_files = vec![parse_and_lower(
            0,
            "GreetingRoutes.swift",
            "swift",
            swift_xss,
        )];
        let (_, sw_hits) = solve_linked_workspace(&mut sw_files);
        let sw_fid = |n: &str| {
            sw_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        for vuln_fn in ["greetUnsafe", "renderHelpUnsafe", "explicitInitUnsafe"] {
            assert!(
                sw_hits
                    .iter()
                    .any(|(g, h)| *g == sw_fid(vuln_fn) && h.rule_id == 3),
                "Swift `{vuln_fn}` via `.init(string: ...)` MUST fire XSS (rule 3); hits = {sw_hits:?}"
            );
        }
        assert!(
            !sw_hits
                .iter()
                .any(|(g, h)| *g == sw_fid("greetSafe") && h.rule_id == 3),
            "Swift `greetSafe` after `htmlEscape` MUST emit 0 XSS hits; hits = {sw_hits:?}"
        );

        // 3. Flat-Lowerer Parity (Ruby `.push`/`.unshift`/`<<` invalidation, unknown allowlist rejection,
        //    and `.scheme` vs `.host` split without full-URL charset narrowing)
        let ruby_parity = r#"require 'uri'
require 'net/http'

def ruby_const_allowlist_safe
  cmd = params[:cmd]
  allowed = ["ls", "cat"]
  if allowed.include?(cmd)
    system(cmd)
  end
end

def ruby_push_mutated_allowlist_vuln
  cmd = params[:cmd]
  allowed = ["ls", "cat"]
  allowed.push(cmd)
  if allowed.include?(cmd)
    system(cmd)
  end
end

def ruby_unshift_mutated_allowlist_vuln
  cmd = params[:cmd]
  allowed = ["ls", "cat"]
  allowed.unshift(cmd)
  if allowed.include?(cmd)
    system(cmd)
  end
end

def ruby_shovel_mutated_allowlist_vuln
  cmd = params[:cmd]
  allowed = ["ls", "cat"]
  allowed << cmd
  if allowed.include?(cmd)
    system(cmd)
  end
end

def ruby_plus_eq_mutated_allowlist_vuln
  cmd = params[:cmd]
  allowed = ["ls", "cat"]
  allowed += [cmd]
  if allowed.include?(cmd)
    system(cmd)
  end
end

def ruby_prepend_mutated_allowlist_vuln
  cmd = params[:cmd]
  allowed = ["ls", "cat"]
  allowed.prepend(cmd)
  if allowed.include?(cmd)
    system(cmd)
  end
end

def ruby_fill_mutated_allowlist_vuln
  cmd = params[:cmd]
  allowed = ["ls", "cat"]
  allowed.fill(cmd)
  if allowed.include?(cmd)
    system(cmd)
  end
end

def ruby_unknown_allowlist_vuln(unknown_list)
  cmd = params[:cmd]
  if unknown_list.include?(cmd)
    system(cmd)
  end
end

def ruby_scheme_only_ssrf_vuln
  raw = params[:url]
  uri = URI.parse(raw)
  if uri.scheme == "https"
    Net::HTTP.get(uri)
  end
end

def ruby_scheme_local_ssrf_vuln
  raw = params[:url]
  uri = URI.parse(raw)
  s = uri.scheme
  if s == "https"
    Net::HTTP.get(uri)
  end
end

def ruby_host_check_ssrf_safe
  raw = params[:url]
  uri = URI.parse(raw)
  if uri.host == "api.example.com"
    Net::HTTP.get(uri)
  end
end

def ruby_host_check_cmdi_still_vuln
  raw = params[:url]
  uri = URI.parse(raw)
  if uri.host == "api.example.com"
    system(raw)
  end
end
"#;
        let mut rb_files = vec![parse_and_lower(0, "parity.rb", "ruby", ruby_parity)];
        let (_, rb_hits) = solve_linked_workspace(&mut rb_files);
        let rb_fid = |n: &str| {
            rb_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            !rb_hits
                .iter()
                .any(|(g, h)| *g == rb_fid("ruby_const_allowlist_safe") && h.rule_id == 2),
            "Ruby constant allowlist `allowed.include?(cmd)` MUST emit 0 CMDi hits; hits = {rb_hits:?}"
        );
        for vuln_fn in [
            "ruby_push_mutated_allowlist_vuln",
            "ruby_unshift_mutated_allowlist_vuln",
            "ruby_shovel_mutated_allowlist_vuln",
            "ruby_plus_eq_mutated_allowlist_vuln",
            "ruby_prepend_mutated_allowlist_vuln",
            "ruby_fill_mutated_allowlist_vuln",
            "ruby_unknown_allowlist_vuln",
            "ruby_host_check_cmdi_still_vuln",
        ] {
            assert!(
                rb_hits
                    .iter()
                    .any(|(g, h)| *g == rb_fid(vuln_fn) && h.rule_id == 2),
                "Ruby `{vuln_fn}` MUST fire CMDi (rule 2); hits = {rb_hits:?}"
            );
        }
        for vuln_fn in ["ruby_scheme_only_ssrf_vuln", "ruby_scheme_local_ssrf_vuln"] {
            assert!(
                rb_hits
                    .iter()
                    .any(|(g, h)| *g == rb_fid(vuln_fn) && h.rule_id == 5),
                "Ruby `{vuln_fn}` MUST still fire SSRF (rule 5) on scheme-only check; hits = {rb_hits:?}"
            );
        }
        assert!(
            !rb_hits
                .iter()
                .any(|(g, h)| *g == rb_fid("ruby_host_check_ssrf_safe") && h.rule_id == 5),
            "Ruby `uri.host == \"api.example.com\"` MUST clear SSRF; hits = {rb_hits:?}"
        );

        // Kotlin & Swift flat parity: unknown `in`/`.contains` MUST fire; `.scheme == "https"` MUST fire SSRF
        let kt_parity = r#"fun ktAllowlistUnknownIn(unknownList: List<String>) {
    val cmd = request.getParameter("cmd")
    if (cmd in unknownList) {
        Runtime.getRuntime().exec(cmd)
    }
}
fun ktAllowlistUnknownContains(unknownList: List<String>) {
    val cmd = request.getParameter("cmd")
    if (unknownList.contains(cmd)) {
        Runtime.getRuntime().exec(cmd)
    }
}
fun ktAllowlistPlusEqVuln() {
    val cmd = request.getParameter("cmd")
    val allowed = mutableSetOf("ls", "cat")
    allowed += cmd
    if (cmd in allowed) {
        Runtime.getRuntime().exec(cmd)
    }
}
fun ktAllowlistConstSafe() {
    val cmd = request.getParameter("cmd")
    val allowed = setOf("ls", "cat")
    if (cmd in allowed) {
        Runtime.getRuntime().exec(cmd)
    }
}
"#;
        let mut kt_files = vec![parse_and_lower(0, "Parity.kt", "kotlin", kt_parity)];
        let (_, kt_hits) = solve_linked_workspace(&mut kt_files);
        let kt_fid = |n: &str| {
            kt_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            kt_hits
                .iter()
                .any(|(g, h)| *g == kt_fid("ktAllowlistUnknownIn") && h.rule_id == 2),
            "Kotlin `cmd in unknownList` MUST fire CMDi; hits = {kt_hits:?}"
        );
        assert!(
            kt_hits
                .iter()
                .any(|(g, h)| *g == kt_fid("ktAllowlistUnknownContains") && h.rule_id == 2),
            "Kotlin `unknownList.contains(cmd)` MUST fire CMDi; hits = {kt_hits:?}"
        );
        assert!(
            kt_hits
                .iter()
                .any(|(g, h)| *g == kt_fid("ktAllowlistPlusEqVuln") && h.rule_id == 2),
            "Kotlin `allowed += cmd` mutated allowlist MUST fire CMDi; hits = {kt_hits:?}"
        );
        assert!(
            !kt_hits
                .iter()
                .any(|(g, h)| *g == kt_fid("ktAllowlistConstSafe") && h.rule_id == 2),
            "Kotlin `val allowed = setOf(\"ls\", \"cat\"); if (cmd in allowed)` MUST emit 0 CMDi hits; hits = {kt_hits:?}"
        );

        let sw_parity = r#"import Foundation
func swiftSchemeOnlySsrf(req: Request) throws {
    let raw = try req.query.get(String.self, at: "url")
    guard let url = URL(string: raw), url.scheme == "https" else { return }
    _ = try Data(contentsOf: url)
}
func swiftHostCheckSsrfSafe(req: Request) throws {
    let raw = try req.query.get(String.self, at: "url")
    guard let url = URL(string: raw), url.host == "api.example.com" else { return }
    _ = try Data(contentsOf: url)
}
func swiftUnknownContainsVuln(req: Request, dynamicAllowed: Set<String>) throws {
    let raw = try req.query.get(String.self, at: "url")
    guard let url = URL(string: raw), dynamicAllowed.contains(url.host) else { return }
    _ = try Data(contentsOf: url)
}
"#;
        let mut swp_files = vec![parse_and_lower(0, "Parity.swift", "swift", sw_parity)];
        let (_, swp_hits) = solve_linked_workspace(&mut swp_files);
        let swp_fid = |n: &str| {
            swp_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            swp_hits
                .iter()
                .any(|(g, h)| *g == swp_fid("swiftSchemeOnlySsrf") && h.rule_id == 5),
            "Swift `url.scheme == \"https\"` MUST still fire SSRF; hits = {swp_hits:?}"
        );
        assert!(
            !swp_hits
                .iter()
                .any(|(g, h)| *g == swp_fid("swiftHostCheckSsrfSafe") && h.rule_id == 5),
            "Swift `url.host == \"api.example.com\"` MUST clear SSRF; hits = {swp_hits:?}"
        );
        assert!(
            swp_hits
                .iter()
                .any(|(g, h)| *g == swp_fid("swiftUnknownContainsVuln") && h.rule_id == 5),
            "Swift `dynamicAllowed.contains(url.host)` MUST still fire SSRF; hits = {swp_hits:?}"
        );
    }

    #[test]
    fn wave4_flat_immutable_property_allowlists_and_mutability_soundness() {
        // 1. Swift immutable `private let` property allowlists (bare & `self.`) vs mutable `var`,
        //    shadowed parameter, and empty-string allowlist entry!
        let swift_src = r#"import Foundation
import Vapor

let fileAllowedHosts: Set<String> = ["hooks.slack.com"]

struct WebhookSafeTester {
    private let allowedHosts: Set<String> = ["hooks.slack.com", "events.pagerduty.com"]

    func probeSafe(req: Request) async throws -> ClientResponse {
        let target = try req.query.get(String.self, at: "endpoint")
        guard let url = URL(string: target),
              url.scheme == "https",
              let host = url.host,
              allowedHosts.contains(host) else {
            throw Abort(.forbidden)
        }
        return try await req.client.get(URI(string: url.absoluteString))
    }

    func probeSelfSafe(req: Request) async throws -> ClientResponse {
        let target = try req.query.get(String.self, at: "endpoint")
        guard let url = URL(string: target),
              url.scheme == "https",
              let host = url.host,
              self.allowedHosts.contains(host) else {
            throw Abort(.forbidden)
        }
        return try await req.client.get(URI(string: url.absoluteString))
    }

    func probeShadowedParamVuln(req: Request, allowedHosts: Set<String>) async throws -> ClientResponse {
        let target = try req.query.get(String.self, at: "endpoint")
        guard let url = URL(string: target),
              url.scheme == "https",
              let host = url.host,
              allowedHosts.contains(host) else {
            throw Abort(.forbidden)
        }
        return try await req.client.get(URI(string: url.absoluteString))
    }

    func probeLocalShadowMutateVuln(req: Request) async throws -> ClientResponse {
        let target = try req.query.get(String.self, at: "endpoint")
        var allowedHosts = ["hooks.slack.com"]
        allowedHosts.append(target)
        guard let url = URL(string: target),
              url.scheme == "https",
              let host = url.host,
              allowedHosts.contains(host) else {
            throw Abort(.forbidden)
        }
        return try await req.client.get(URI(string: url.absoluteString))
    }
}

struct WebhookUninitShadowVuln {
    let fileAllowedHosts: Set<String>

    func probeUninitShadowVuln(req: Request) async throws -> ClientResponse {
        let target = try req.query.get(String.self, at: "endpoint")
        guard let url = URL(string: target),
              url.scheme == "https",
              let host = url.host,
              fileAllowedHosts.contains(host) else {
            throw Abort(.forbidden)
        }
        return try await req.client.get(URI(string: url.absoluteString))
    }
}

struct WebhookMutableRefTypeVuln {
    private let allowedHosts: NSMutableArray = ["hooks.slack.com"]

    func probeMutableRefTypeVuln(req: Request) async throws -> ClientResponse {
        let target = try req.query.get(String.self, at: "endpoint")
        guard let url = URL(string: target),
              url.scheme == "https",
              let host = url.host,
              allowedHosts.contains(host) else {
            throw Abort(.forbidden)
        }
        return try await req.client.get(URI(string: url.absoluteString))
    }
}

struct WebhookMutableVarVuln {
    private var allowedHosts: Set<String> = ["hooks.slack.com"]

    func probeMutableVarVuln(req: Request) async throws -> ClientResponse {
        let target = try req.query.get(String.self, at: "endpoint")
        guard let url = URL(string: target),
              url.scheme == "https",
              let host = url.host,
              allowedHosts.contains(host) else {
            throw Abort(.forbidden)
        }
        return try await req.client.get(URI(string: url.absoluteString))
    }
}

struct WebhookEmptyAllowlistVuln {
    private let allowedHosts: Set<String> = ["hooks.slack.com", ""]

    func probeEmptyEntryVuln(req: Request) async throws -> ClientResponse {
        let target = try req.query.get(String.self, at: "endpoint")
        guard let url = URL(string: target),
              url.scheme == "https",
              let host = url.host,
              allowedHosts.contains(host) else {
            throw Abort(.forbidden)
        }
        return try await req.client.get(URI(string: url.absoluteString))
    }
}
"#;
        let mut sw_files = vec![parse_and_lower(0, "Webhook.swift", "swift", swift_src)];
        let (_, sw_hits) = solve_linked_workspace(&mut sw_files);
        let sw_fid = |n: &str| {
            sw_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        for safe_fn in ["probeSafe", "probeSelfSafe"] {
            assert!(
                !sw_hits
                    .iter()
                    .any(|(g, h)| *g == sw_fid(safe_fn) && h.rule_id == 5),
                "Swift `{safe_fn}` with immutable `private let allowedHosts` MUST emit 0 SSRF hits; hits = {sw_hits:?}"
            );
        }
        for vuln_fn in [
            "probeMutableVarVuln",
            "probeShadowedParamVuln",
            "probeLocalShadowMutateVuln",
            "probeUninitShadowVuln",
            "probeMutableRefTypeVuln",
            "probeEmptyEntryVuln",
        ] {
            assert!(
                sw_hits
                    .iter()
                    .any(|(g, h)| *g == sw_fid(vuln_fn) && h.rule_id == 5),
                "Swift `{vuln_fn}` MUST still fire SSRF (rule 5); hits = {sw_hits:?}"
            );
        }

        // 2. Kotlin immutable `private val ... = setOf(...)` (bare, `this.`, `companion object`)
        //    vs mutable `var`, `mutableSetOf`, `hashSetOf`, and `arrayOf`!
        let kt_src = r#"import jakarta.servlet.http.HttpServletResponse
import org.springframework.web.bind.annotation.GetMapping
import org.springframework.web.bind.annotation.RequestParam
import org.springframework.web.bind.annotation.RestController

val fileValidLangs = setOf("en-US", "fr-FR")

@RestController
class ExportHeaderSafeController {
    private val validLangs = setOf("en-US", "fr-FR", "de-DE", "es-ES")

    @GetMapping("/export/csv")
    fun downloadSafe(@RequestParam lang: String, resp: HttpServletResponse): String {
        val safeLang = if (lang in validLangs) lang else "en-US"
        resp.setHeader("Content-Language", safeLang)
        resp.setHeader("X-Report-Tag", "export-$safeLang")
        return "ok"
    }

    @GetMapping("/export/this")
    fun downloadThisSafe(@RequestParam lang: String, resp: HttpServletResponse): String {
        val safeLang = if (lang in this.validLangs) lang else "en-US"
        resp.setHeader("Content-Language", safeLang)
        return "ok"
    }

    @GetMapping("/export/shadow-mutate")
    fun downloadLocalShadowMutateVuln(@RequestParam lang: String, resp: HttpServletResponse): String {
        val validLangs = mutableSetOf("en-US")
        validLangs.add(lang)
        val safeLang = if (lang in validLangs) lang else "en-US"
        resp.setHeader("Content-Language", safeLang)
        return "ok"
    }
}

@RestController
class ExportCtorShadowController(private val fileValidLangs: Set<String>) {
    @GetMapping("/export/ctor-shadow")
    fun downloadCtorShadowVuln(@RequestParam lang: String, resp: HttpServletResponse): String {
        val safeLang = if (lang in fileValidLangs) lang else "en-US"
        resp.setHeader("Content-Language", safeLang)
        return "ok"
    }
}

@RestController
open class ExportOpenValController {
    open val validLangs = setOf("en-US", "fr-FR")

    @GetMapping("/export/open")
    fun downloadOpenValVuln(@RequestParam lang: String, resp: HttpServletResponse): String {
        val safeLang = if (lang in validLangs) lang else "en-US"
        resp.setHeader("Content-Language", safeLang)
        return "ok"
    }
}

@RestController
class ExportCompanionSafeController {
    companion object {
        private val VALID_LANGS = setOf("en-US", "fr-FR")
    }

    @GetMapping("/export/comp")
    fun downloadCompanionSafe(@RequestParam lang: String, resp: HttpServletResponse): String {
        val safeLang = if (lang in VALID_LANGS) lang else "en-US"
        resp.setHeader("Content-Language", safeLang)
        return "ok"
    }
}

@RestController
class ExportMutableVarController {
    private var validLangs = setOf("en-US", "fr-FR")

    @GetMapping("/export/var")
    fun downloadMutableVarVuln(@RequestParam lang: String, resp: HttpServletResponse): String {
        val safeLang = if (lang in validLangs) lang else "en-US"
        resp.setHeader("Content-Language", safeLang)
        return "ok"
    }
}

@RestController
class ExportMutableSetController {
    private val validLangs = mutableSetOf("en-US", "fr-FR")

    @GetMapping("/export/mset")
    fun downloadMutableSetVuln(@RequestParam lang: String, resp: HttpServletResponse): String {
        val safeLang = if (lang in validLangs) lang else "en-US"
        resp.setHeader("Content-Language", safeLang)
        return "ok"
    }
}

@RestController
class ExportHashSetController {
    private val validLangs = hashSetOf("en-US", "fr-FR")

    @GetMapping("/export/hset")
    fun downloadHashSetVuln(@RequestParam lang: String, resp: HttpServletResponse): String {
        val safeLang = if (lang in validLangs) lang else "en-US"
        resp.setHeader("Content-Language", safeLang)
        return "ok"
    }
}

@RestController
class ExportArrayOfController {
    private val validLangs = arrayOf("en-US", "fr-FR")

    @GetMapping("/export/arr")
    fun downloadArrayOfVuln(@RequestParam lang: String, resp: HttpServletResponse): String {
        val safeLang = if (lang in validLangs) lang else "en-US"
        resp.setHeader("Content-Language", safeLang)
        return "ok"
    }
}
"#;
        let mut kt_files = vec![parse_and_lower(0, "Export.kt", "kotlin", kt_src)];
        let (_, kt_hits) = solve_linked_workspace(&mut kt_files);
        let kt_fid = |n: &str| {
            kt_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        for safe_fn in ["downloadSafe", "downloadThisSafe", "downloadCompanionSafe"] {
            assert!(
                !kt_hits
                    .iter()
                    .any(|(g, h)| *g == kt_fid(safe_fn) && h.rule_id == 12),
                "Kotlin `{safe_fn}` with immutable `private val ... = setOf(...)` MUST emit 0 Header Injection hits; hits = {kt_hits:?}"
            );
        }
        for vuln_fn in [
            "downloadMutableVarVuln",
            "downloadMutableSetVuln",
            "downloadHashSetVuln",
            "downloadArrayOfVuln",
            "downloadLocalShadowMutateVuln",
            "downloadCtorShadowVuln",
            "downloadOpenValVuln",
        ] {
            assert!(
                kt_hits
                    .iter()
                    .any(|(g, h)| *g == kt_fid(vuln_fn) && h.rule_id == 12),
                "Kotlin `{vuln_fn}` with mutable `var`/collection MUST still fire Header Injection (rule 12); hits = {kt_hits:?}"
            );
        }
    }

    #[test]
    fn wave2_purge_whack_a_mole_sanitizers_guards_and_in_memory_writer_types() {
        // 1. Python: blind guards (`check_not_empty`, `isascii`, `re.match(".*", ...)`, `validate_url`, `strip_crlf`)
        //    MUST ALL STILL FIRE, while proven char-class (`isalnum`), chained `.replace("\r","").replace("\n","")`,
        //    and canonicalized `Path.resolve().is_relative_to(BASE)` / `realpath.startswith(BASE + "/")` are SAFE!
        let py_src = r#"
import os
import re
from pathlib import Path

BASE = "/var/app/uploads"

@app.get("/check-not-empty")
def check_not_empty_bypass(user):
    if check_not_empty(user):
        os.system(user)

@app.get("/isascii")
def isascii_bypass(user):
    if user.isascii():
        os.system(user)

@app.get("/isalnum-safe")
def isalnum_safe(user):
    if user.isalnum():
        os.system(user)

@app.get("/regex-wildcard")
def regex_wildcard_bypass(user):
    if re.match(".*", user):
        os.system(user)

@app.get("/regex-alnum-safe")
def regex_alnum_safe(user):
    if re.fullmatch(r"[a-z0-9]+", user):
        os.system(user)

@app.get("/crlf-single-cr")
def crlf_single_cr_vuln(u, response):
    response.set_header("X-A", u.replace("\r", ""))

@app.get("/crlf-pair")
def crlf_pair_vuln(u, response):
    response.set_header("X-A", u.replace("\r\n", ""))

@app.get("/crlf-reintroduce")
def crlf_reintroduce_vuln(u, response):
    response.set_header("X-A", u.replace("\r", "").replace("\n", "\r"))

def strip_crlf(s):
    return s.replace("\r\n", "")

def clean_header_helper(s):
    return s.replace("\r", "").replace("\n", "")

@app.get("/crlf-blind-name")
def crlf_blind_name_vuln(u, response):
    response.set_header("X-A", strip_crlf(u))

@app.get("/crlf-helper-safe")
def crlf_helper_safe(u, response):
    response.set_header("X-A", clean_header_helper(u))

@app.get("/crlf-chained-safe")
def crlf_chained_safe(u, response):
    response.set_header("X-A", u.replace("\r", "").replace("\n", ""))

@app.get("/path-rel-safe")
def path_is_relative_to_safe(user):
    p = Path(BASE, user).resolve()
    if p.is_relative_to(BASE):
        return open(p)

@app.get("/path-rel-uncanon-vuln")
def path_is_relative_to_uncanon_vuln(user):
    p = Path(BASE, user)
    if p.is_relative_to(BASE):
        return open(p)

@app.get("/path-prefix-safe")
def path_startswith_sep_safe(user):
    p = os.path.realpath(os.path.join(BASE, user))
    if p.startswith(BASE + "/"):
        return open(p)

@app.get("/path-prefix-nosep-vuln")
def path_startswith_nosep_vuln(user):
    p = os.path.realpath(os.path.join(BASE, user))
    if p.startswith(BASE):
        return open(p)

@app.get("/path-prefix-uncanon-vuln")
def path_startswith_uncanon_vuln(user):
    p = os.path.join(BASE, user)
    if p.startswith(BASE + "/"):
        return open(p)

@app.get("/path-prefix-root-vuln")
def path_startswith_root_vuln(user):
    p = os.path.realpath(os.path.join(BASE, user))
    if p.startswith("/"):
        return open(p)

@app.get("/path-rel-root-vuln")
def path_is_relative_to_root_vuln(user):
    p = Path(BASE, user).resolve()
    if p.is_relative_to("/"):
        return open(p)
"#;
        let mut py_files = vec![parse_and_lower(0, "wave2_py.py", "python", py_src)];
        let (_, py_hits) = solve_linked_workspace(&mut py_files);
        let py_fid = |n: &str| {
            py_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing py fn {n}"))
                .func_id
        };
        for vuln_cmdi in [
            "check_not_empty_bypass",
            "isascii_bypass",
            "regex_wildcard_bypass",
        ] {
            assert!(
                py_hits
                    .iter()
                    .any(|(g, h)| *g == py_fid(vuln_cmdi) && h.rule_id == 2),
                "Python `{vuln_cmdi}` MUST fire CMDi (rule 2); hits = {py_hits:?}"
            );
        }
        for safe_fn in ["isalnum_safe", "regex_alnum_safe"] {
            assert!(
                !py_hits.iter().any(|(g, _)| *g == py_fid(safe_fn)),
                "Python `{safe_fn}` MUST have 0 hits; hits = {py_hits:?}"
            );
        }
        for vuln_crlf in [
            "crlf_single_cr_vuln",
            "crlf_pair_vuln",
            "crlf_reintroduce_vuln",
            "crlf_blind_name_vuln",
        ] {
            assert!(
                py_hits
                    .iter()
                    .any(|(g, h)| *g == py_fid(vuln_crlf) && h.rule_id == 12),
                "Python `{vuln_crlf}` MUST fire CRLF/Header Injection (rule 12); hits = {py_hits:?}"
            );
        }
        for safe_crlf in ["crlf_chained_safe", "crlf_helper_safe"] {
            assert!(
                !py_hits.iter().any(|(g, _)| *g == py_fid(safe_crlf)),
                "Python `{safe_crlf}` MUST be safe; hits = {py_hits:?}"
            );
        }
        for safe_path in ["path_is_relative_to_safe", "path_startswith_sep_safe"] {
            assert!(
                !py_hits.iter().any(|(g, _)| *g == py_fid(safe_path)),
                "Python `{safe_path}` MUST be safe; hits = {py_hits:?}"
            );
        }
        for vuln_path in [
            "path_is_relative_to_uncanon_vuln",
            "path_startswith_nosep_vuln",
            "path_startswith_uncanon_vuln",
            "path_startswith_root_vuln",
            "path_is_relative_to_root_vuln",
        ] {
            assert!(
                py_hits
                    .iter()
                    .any(|(g, h)| *g == py_fid(vuln_path) && h.rule_id == 4),
                "Python `{vuln_path}` MUST fire Path Traversal (rule 4); hits = {py_hits:?}"
            );
        }

        // 2. Java: `cmd.contains("ls")` MUST fire CMDi; `new PrintWriter(sw_http_resp).println(u)`
        //    MUST fire XSS (variable name `sw_*` is NOT an in-memory writer!); `StringWriter myOut`
        //    wrapped by `PrintWriter` without writing to response is SAFE, while flushing
        //    `myOut.toString()` to `resp.getWriter().write(...)` MUST fire XSS!
        let java_src = r#"
import javax.servlet.http.*;
import java.io.*;

public class Wave2Ctrl {
    public void containsCmdiVuln(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String cmd = req.getParameter("cmd");
        if (cmd.contains("ls")) {
            Runtime.getRuntime().exec(cmd);
        }
    }

    public void checkNotEmptyCmdiVuln(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String user = req.getParameter("user");
        if (check_not_empty(user)) {
            Runtime.getRuntime().exec(user);
        }
    }

    public void printWriterSwHttpVuln(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u");
        OutputStream sw_http_resp = resp.getOutputStream();
        new PrintWriter(sw_http_resp).println(u);
    }

    public void printWriterSwHttpVarVuln(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u");
        OutputStream sw_http_resp = resp.getOutputStream();
        PrintWriter p = new PrintWriter(sw_http_resp);
        p.println(u);
    }

    public void printWriterStringWriterSafe(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u");
        StringWriter myOut = new StringWriter();
        new PrintWriter(myOut).println(u);
    }

    public void printWriterStringWriterFlushedVuln(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u");
        StringWriter myOut = new StringWriter();
        new PrintWriter(myOut).println(u);
        resp.getWriter().write(myOut.toString());
    }

    public void crlfSingleReplaceVuln(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u");
        resp.setHeader("X-A", u.replace("\r", ""));
    }

    public void crlfPairReplaceVuln(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u");
        resp.setHeader("X-A", u.replace("\r\n", ""));
    }

    public void crlfChainedReplaceSafe(HttpServletRequest req, HttpServletResponse resp) throws Exception {
        String u = req.getParameter("u");
        resp.setHeader("X-A", u.replace("\r", "").replace("\n", ""));
    }
}
"#;
        let mut java_files = vec![parse_and_lower(1, "Wave2Ctrl.java", "java", java_src)];
        let (_, java_hits) = solve_linked_workspace(&mut java_files);
        let java_fid = |n: &str| {
            java_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing java fn {n}"))
                .func_id
        };
        for vuln_cmdi in ["containsCmdiVuln", "checkNotEmptyCmdiVuln"] {
            assert!(
                java_hits
                    .iter()
                    .any(|(g, h)| *g == java_fid(vuln_cmdi) && h.rule_id == 2),
                "Java `{vuln_cmdi}` MUST fire CMDi (rule 2); hits = {java_hits:?}"
            );
        }
        for vuln_xss in [
            "printWriterSwHttpVuln",
            "printWriterSwHttpVarVuln",
            "printWriterStringWriterFlushedVuln",
        ] {
            assert!(
                java_hits
                    .iter()
                    .any(|(g, h)| *g == java_fid(vuln_xss) && h.rule_id == 3),
                "Java `{vuln_xss}` MUST fire XSS (rule 3); hits = {java_hits:?}"
            );
        }
        assert!(
            !java_hits
                .iter()
                .any(|(g, _)| *g == java_fid("printWriterStringWriterSafe")),
            "Java `StringWriter myOut = new StringWriter(); new PrintWriter(myOut).println(u);` (unflushed) MUST be safe; hits = {java_hits:?}"
        );
        for vuln_crlf in ["crlfSingleReplaceVuln", "crlfPairReplaceVuln"] {
            assert!(
                java_hits
                    .iter()
                    .any(|(g, h)| *g == java_fid(vuln_crlf) && h.rule_id == 12),
                "Java `{vuln_crlf}` MUST fire CRLF/Header Injection (rule 12); hits = {java_hits:?}"
            );
        }
        assert!(
            !java_hits
                .iter()
                .any(|(g, _)| *g == java_fid("crlfChainedReplaceSafe")),
            "Java chained `u.replace(\"\\r\", \"\").replace(\"\\n\", \"\")` MUST be safe; hits = {java_hits:?}"
        );

        // 3. C: `if (check_not_empty(user)) system(user)` MUST fire CMDi!
        let c_src = r#"
#include <stdlib.h>
int check_not_empty(const char *s);
void handle(void) {
    char *user = getenv("USER_CMD");
    if (check_not_empty(user)) {
        system(user);
    }
}
"#;
        let mut c_files = vec![parse_and_lower(2, "wave2_c.c", "c", c_src)];
        let (_, c_hits) = solve_linked_workspace(&mut c_files);
        assert!(
            c_hits.iter().any(|(_, h)| h.rule_id == 2),
            "C `if (check_not_empty(user)) system(user)` MUST fire CMDi (rule 2); hits = {c_hits:?}"
        );
    }

    #[test]
    fn wave2_red_team_four_bypass_fixes_and_sound_cases() {
        // Bypass 1: Chained `.replace()` re-introduction & dynamic replacement MUST re-base from
        // the original un-stripped variable (NEVER leak prior `OP_SANITIZE` or `var_stripped_chars`),
        // while re-stripping after re-introduction MUST be provably safe!
        // Bypass 2: Windows drive roots (`"C:\\"`, `"C:/"`) & relative roots (`"./"`, `"../"`) MUST fire!
        // Bypass 3: `base = Path("/")` local var MUST fire!
        let py_src = r#"
import os
from pathlib import Path

@app.get("/r1")
def crlf_reintro_after_clear(u, response):
    s = u.replace("\r", "").replace("\n", "").replace("a", "\r")
    response.set_header("X-A", s)

@app.get("/r2")
def crlf_reintro_mid_chain(u, response):
    s = u.replace("\r", "").replace("a", "\r").replace("\n", "")
    response.set_header("X-A", s)

@app.get("/r3")
def crlf_dyn_repl_after_clear(u, dyn_sep, response):
    s = u.replace("\r", "").replace("\n", "").replace("a", dyn_sep)
    response.set_header("X-A", s)

@app.get("/r4")
def crlf_reintro_then_restrip_safe(u, response):
    s = u.replace("\r", "").replace("\n", "").replace("a", "\r").replace("\r", "")
    response.set_header("X-A", s)

@app.get("/p1")
def path_win_backslash_root_vuln(user):
    p = os.path.realpath(user)
    if p.startswith("C:\\"):
        return open(p)

@app.get("/p2")
def path_win_slash_root_vuln(user):
    p = os.path.realpath(user)
    if p.startswith("C:/"):
        return open(p)

@app.get("/p3")
def path_dot_slash_root_vuln(user):
    p = os.path.realpath(user)
    if p.startswith("./"):
        return open(p)

@app.get("/p4")
def path_dotdot_slash_root_vuln(user):
    p = os.path.realpath(user)
    if p.startswith("../"):
        return open(p)

@app.get("/p5")
def path_local_root_var_vuln(user):
    base = Path("/")
    cand = Path(base, user).resolve()
    if cand.is_relative_to(base):
        return open(cand)

@app.get("/p6")
def path_local_concrete_var_safe(user):
    base = Path("/var/app/uploads")
    cand = Path(base, user).resolve()
    if cand.is_relative_to(base):
        return open(cand)
"#;
        let mut py_files = vec![parse_and_lower(0, "rt_bypasses.py", "python", py_src)];
        let (_, py_hits) = solve_linked_workspace(&mut py_files);
        let py_fid = |n: &str| {
            py_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing py fn {n}"))
                .func_id
        };
        for crlf_vuln in [
            "crlf_reintro_after_clear",
            "crlf_reintro_mid_chain",
            "crlf_dyn_repl_after_clear",
        ] {
            assert!(
                py_hits
                    .iter()
                    .any(|(g, h)| *g == py_fid(crlf_vuln) && h.rule_id == 12),
                "Bypass 1 `{crlf_vuln}` MUST fire CRLF (rule 12); hits = {py_hits:?}"
            );
        }
        assert!(
            !py_hits
                .iter()
                .any(|(g, _)| *g == py_fid("crlf_reintro_then_restrip_safe")),
            "`u.replace(\"\\r\",\"\").replace(\"\\n\",\"\").replace(\"a\",\"\\r\").replace(\"\\r\",\"\")` MUST be safe; hits = {py_hits:?}"
        );
        for path_vuln in [
            "path_win_backslash_root_vuln",
            "path_win_slash_root_vuln",
            "path_dot_slash_root_vuln",
            "path_dotdot_slash_root_vuln",
            "path_local_root_var_vuln",
        ] {
            assert!(
                py_hits
                    .iter()
                    .any(|(g, h)| *g == py_fid(path_vuln) && h.rule_id == 4),
                "Bypass 2/3 `{path_vuln}` MUST fire Path Traversal (rule 4); hits = {py_hits:?}"
            );
        }
        assert!(
            !py_hits
                .iter()
                .any(|(g, _)| *g == py_fid("path_local_concrete_var_safe")),
            "`base = Path(\"/var/app/uploads\"); cand = Path(base, user).resolve(); cand.is_relative_to(base)` MUST be safe; hits = {py_hits:?}"
        );

        // Bypass 4: Method-local `const BASE_DIR = "/var/uploads/"` in `f1` MUST NEVER leak into
        // sibling function `f2` where `BASE_DIR` is `"/"` or unknown/untrusted!
        let js_src = r#"
const fs = require("fs");
const path = require("path");

function f1(req, res) {
    const BASE_DIR = "/var/uploads/";
    const p = path.resolve(BASE_DIR, req.query.f);
    if (p.startsWith(BASE_DIR)) {
        return fs.readFileSync(p);
    }
}

function f2_root(req, res) {
    const BASE_DIR = "/";
    const p = path.resolve(BASE_DIR, req.query.f);
    if (p.startsWith(BASE_DIR)) {
        return fs.readFileSync(p);
    }
}

function f2_unknown(req, res) {
    const p = path.resolve(BASE_DIR, req.query.f);
    if (p.startsWith(BASE_DIR)) {
        return fs.readFileSync(p);
    }
}
"#;
        let mut js_files = vec![parse_and_lower(1, "sibling_const.js", "javascript", js_src)];
        let (_, js_hits) = solve_linked_workspace(&mut js_files);
        let js_fid = |n: &str| {
            js_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing js fn {n}"))
                .func_id
        };
        assert!(
            !js_hits.iter().any(|(g, _)| *g == js_fid("f1")),
            "JS `f1` with its own local `const BASE_DIR = \"/var/uploads/\"` MUST be safe; hits = {js_hits:?}"
        );
        for leak_fn in ["f2_root", "f2_unknown"] {
            assert!(
                js_hits
                    .iter()
                    .any(|(g, h)| *g == js_fid(leak_fn) && h.rule_id == 4),
                "Bypass 4 JS `{leak_fn}` MUST fire Path Traversal (rule 4) — `f1`'s local `const BASE_DIR` MUST NOT leak; hits = {js_hits:?}"
            );
        }

        // Bypass 4 (Python): conflicting assignments to `BASE_DIR` in the same file MUST evict
        // `BASE_DIR` from `module_const_strs` so sibling functions cannot inherit a safe constant!
        let py_conflict_src = r#"
import os

BASE_DIR = "/var/uploads/"

@app.get("/c2")
def conflict_shadow_vuln(user):
    BASE_DIR = "/"
    p = os.path.realpath(os.path.join(BASE_DIR, user))
    if p.startswith(BASE_DIR):
        return open(p)

@app.get("/c3")
def conflict_untrusted_vuln(user):
    p = os.path.realpath(user)
    if p.startswith(BASE_DIR):
        return open(p)
"#;
        let mut py_c_files = vec![parse_and_lower(
            2,
            "conflict_const.py",
            "python",
            py_conflict_src,
        )];
        let (_, py_c_hits) = solve_linked_workspace(&mut py_c_files);
        let py_c_fid = |n: &str| {
            py_c_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing fn {n}"))
                .func_id
        };
        for fn_name in ["conflict_shadow_vuln", "conflict_untrusted_vuln"] {
            assert!(
                py_c_hits
                    .iter()
                    .any(|(g, h)| *g == py_c_fid(fn_name) && h.rule_id == 4),
                "Bypass 4 conflicting `BASE_DIR` in `{fn_name}` MUST fire Path Traversal (rule 4); hits = {py_c_hits:?}"
            );
        }

        // Bypass 4 (Java): method-local `final String BASE_DIR = "/var/uploads/"` in `handlerA`
        // MUST NOT leak to sibling `handlerB`!
        let java_src = r#"
import javax.servlet.http.*;
import java.nio.file.*;
import java.io.*;

public class SiblingFinalCtrl {
    public void handlerA(HttpServletRequest req) throws Exception {
        final String BASE_DIR = "/var/uploads/";
        String u = req.getParameter("f");
        Path p = Paths.get(BASE_DIR, u).normalize();
        if (p.toString().startsWith(BASE_DIR)) {
            new FileInputStream(p.toFile());
        }
    }

    public void handlerB(HttpServletRequest req) throws Exception {
        String u = req.getParameter("f");
        Path p = Paths.get(BASE_DIR, u).normalize();
        if (p.toString().startsWith(BASE_DIR)) {
            new FileInputStream(p.toFile());
        }
    }
}
"#;
        let mut java_files = vec![parse_and_lower(
            3,
            "SiblingFinalCtrl.java",
            "java",
            java_src,
        )];
        let (_, java_hits) = solve_linked_workspace(&mut java_files);
        let java_fid = |n: &str| {
            java_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing java fn {n}"))
                .func_id
        };
        assert!(
            java_hits
                .iter()
                .any(|(g, h)| *g == java_fid("handlerB") && h.rule_id == 4),
            "Bypass 4 Java `handlerB` MUST fire Path Traversal (rule 4) — `handlerA`'s local `final String BASE_DIR` MUST NOT leak; hits = {java_hits:?}"
        );
    }

    #[test]
    fn wave3_de_whack_a_mole_and_five_path_regex_theorems() {
        // ---------------------------------------------------------------------
        // Part 1.2: C/C++ `takes_ownership` — exact stdlib/STL & body-proven ONLY
        // ---------------------------------------------------------------------
        let c_src = r#"
#include <stdlib.h>

extern void set_label(char *p);
extern void add_header(char *p);

static void body_proven_free(char *x) {
    free(x);
}

void leak_via_set_label(void) {
    char *p = (char *)malloc(64);
    set_label(p);
    return;
}

void leak_via_add_header(void) {
    char *p = (char *)malloc(64);
    add_header(p);
    return;
}

void safe_via_stdlib_free(void) {
    char *p = (char *)malloc(64);
    free(p);
    return;
}

void safe_via_body_proven_free(void) {
    char *p = (char *)malloc(64);
    body_proven_free(p);
    return;
}
"#;
        let mut c_files = vec![parse_and_lower(0, "c_ownership.c", "c", c_src)];
        let (_, c_hits) = solve_linked_workspace(&mut c_files);
        let c_fid = |n: &str| {
            c_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing c fn {n}"))
                .func_id
        };
        assert!(
            c_hits
                .iter()
                .any(|(g, h)| *g == c_fid("leak_via_set_label") && h.rule_id == 29),
            "C `set_label(malloc(64))` MUST STILL detect memory leak (rule 29); hits = {c_hits:?}"
        );
        assert!(
            c_hits
                .iter()
                .any(|(g, h)| *g == c_fid("leak_via_add_header") && h.rule_id == 29),
            "C `add_header(malloc(64))` MUST STILL detect memory leak (rule 29); hits = {c_hits:?}"
        );
        assert!(
            !c_hits
                .iter()
                .any(|(g, h)| *g == c_fid("safe_via_stdlib_free") && h.rule_id == 29),
            "C `free(p)` must not leak; hits = {c_hits:?}"
        );
        assert!(
            !c_hits
                .iter()
                .any(|(g, h)| *g == c_fid("safe_via_body_proven_free") && h.rule_id == 29),
            "C body-proven `body_proven_free(p)` must not leak; hits = {c_hits:?}"
        );

        // ---------------------------------------------------------------------
        // Theorem A: Qualified static path factories + normalization preservation
        //            AND soundness against root / dynamic / unnormalized bypasses
        // ---------------------------------------------------------------------
        let java_src = r#"
import javax.servlet.http.HttpServletRequest;
import java.io.File;
import java.io.FileInputStream;
import java.nio.file.Files;
import java.nio.file.Path;

public class PathFactoryTheorem {
    public String safeQualifiedPathsGet(HttpServletRequest req) throws Exception {
        String user = req.getParameter("f");
        Path base = java.nio.file.Paths.get("/var/app/uploads").toAbsolutePath().normalize();
        Path target = base.resolve(user).normalize();
        if (!target.startsWith(base)) {
            throw new SecurityException("escape");
        }
        return Files.readString(target);
    }

    public String safeMultiArgPathOf(HttpServletRequest req) throws Exception {
        String user = req.getParameter("f");
        Path base = java.nio.file.Path.of("/var/app", "uploads").toAbsolutePath().normalize();
        Path target = base.resolve(user).normalize();
        if (!target.startsWith(base)) {
            throw new SecurityException("escape");
        }
        return Files.readString(target);
    }

    public void safeQualifiedFile(HttpServletRequest req) throws Exception {
        String user = req.getParameter("f");
        File base = new java.io.File("/var/app/uploads").getCanonicalFile();
        File target = new java.io.File(base, user).getCanonicalFile();
        if (!target.getPath().startsWith(base.getCanonicalPath() + File.separator)) {
            throw new SecurityException("escape");
        }
        new FileInputStream(target);
    }

    public String vulnRootBase(HttpServletRequest req) throws Exception {
        String user = req.getParameter("f");
        Path base = java.nio.file.Paths.get("/").toAbsolutePath().normalize();
        Path target = base.resolve(user).normalize();
        if (!target.startsWith(base)) {
            throw new SecurityException("escape");
        }
        return Files.readString(target);
    }

    public String vulnUnnormalizedResolve(HttpServletRequest req) throws Exception {
        String user = req.getParameter("f");
        Path base = java.nio.file.Paths.get("/var/app/uploads").toAbsolutePath().normalize();
        Path target = base.resolve(user);
        if (!target.startsWith(base)) {
            throw new SecurityException("escape");
        }
        return Files.readString(target);
    }

    public void vulnStringStartsWithNoSep(HttpServletRequest req) throws Exception {
        String user = req.getParameter("f");
        File base = new java.io.File("/var/app/uploads").getCanonicalFile();
        File target = new java.io.File(base, user).getCanonicalFile();
        if (!target.getPath().startsWith(base.getCanonicalPath())) {
            throw new SecurityException("escape");
        }
        new FileInputStream(target);
    }
}
"#;
        let mut java_files = vec![parse_and_lower(
            1,
            "PathFactoryTheorem.java",
            "java",
            java_src,
        )];
        let (_, java_hits) = solve_linked_workspace(&mut java_files);
        let jfid = |n: &str| {
            java_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing java fn {n}"))
                .func_id
        };
        for safe_fn in [
            "safeQualifiedPathsGet",
            "safeMultiArgPathOf",
            "safeQualifiedFile",
        ] {
            assert!(
                !java_hits
                    .iter()
                    .any(|(g, h)| *g == jfid(safe_fn) && h.rule_id == 4),
                "Theorem A Java `{safe_fn}` MUST have 0 Path Traversal hits; hits = {java_hits:?}"
            );
        }
        for vuln_fn in [
            "vulnRootBase",
            "vulnUnnormalizedResolve",
            "vulnStringStartsWithNoSep",
        ] {
            assert!(
                java_hits
                    .iter()
                    .any(|(g, h)| *g == jfid(vuln_fn) && h.rule_id == 4),
                "Theorem A Java Red-Team `{vuln_fn}` MUST STILL fire Path Traversal (rule 4); hits = {java_hits:?}"
            );
        }

        // ---------------------------------------------------------------------
        // Theorems A + B + C + D (Kotlin):
        //  - Immutable class-level `val` & enclosing-fn `val` into Ktor `get {}`
        //  - Mutable `var` MUST NOT propagate
        //  - `Path.startsWith(Path)` vs `candidate.path.startsWith(base.path)` (no sep!)
        //  - Android `context.filesDir`
        //  - Typed dir params (`File` / `Path`) vs raw `String` param vs `File("/")`
        //  - `Regex("...\\....")` (escaped dot SAFE) vs `Regex("""...\\....""")` (raw wildcard FIRES!)
        // ---------------------------------------------------------------------
        let kt_src = r#"
import java.io.File
import java.nio.file.Files
import java.nio.file.Path

class KotlinTheorems {
    private val classBase = java.nio.file.Paths.get("/var/app/uploads").toAbsolutePath().normalize()
    private var mutableBase = java.nio.file.Paths.get("/var/app/uploads").toAbsolutePath().normalize()

    @GetMapping("/safe-class-val")
    fun safeClassVal(@RequestParam name: String): String {
        val target = classBase.resolve(name).normalize()
        if (!target.startsWith(classBase)) {
            throw SecurityException("escape")
        }
        return Files.readString(target)
    }

    @GetMapping("/vuln-mutable-var")
    fun vulnMutableVar(@RequestParam name: String): String {
        val target = mutableBase.resolve(name).normalize()
        if (!target.startsWith(mutableBase)) {
            throw SecurityException("escape")
        }
        return Files.readString(target)
    }

    @GetMapping("/vuln-string-no-sep")
    fun vulnStringStartsWithNoSep(@RequestParam name: String): String {
        val base = File("/var/app/uploads").canonicalFile
        val candidate = File(base, name).canonicalFile
        if (!candidate.path.startsWith(base.path)) {
            throw SecurityException("escape")
        }
        return candidate.readText()
    }

    @GetMapping("/vuln-file-root")
    fun vulnFileRoot(@RequestParam name: String): String {
        val base = File("/").canonicalFile
        val candidate = File(base, name).canonicalFile
        if (!candidate.path.startsWith(base.path + File.separator)) {
            throw SecurityException("escape")
        }
        return candidate.readText()
    }

    fun safeAndroidFilesDir(context: Context, name: String): String {
        val base = context.filesDir.canonicalFile
        val candidate = File(base, name).canonicalFile
        if (!candidate.path.startsWith(base.path + File.separator)) {
            throw SecurityException("escape")
        }
        return candidate.readText()
    }

    fun safeTypedFileParam(baseDir: File, name: String): String {
        val canonBase = baseDir.canonicalFile
        val candidate = File(canonBase, name).canonicalFile
        if (!candidate.path.startsWith(canonBase.path + File.separator)) {
            throw SecurityException("escape")
        }
        return candidate.readText()
    }

    fun safeTypedPathParam(baseDir: Path, name: String): String {
        val candidate = baseDir.resolve(name).normalize()
        if (!candidate.startsWith(baseDir)) {
            throw SecurityException("escape")
        }
        return Files.readString(candidate)
    }

    fun vulnRawStringBaseParam(base: String, name: String): String {
        val canonBase = File(base).canonicalFile
        val candidate = File(canonBase, name).canonicalFile
        if (!candidate.path.startsWith(canonBase.path + File.separator)) {
            throw SecurityException("escape")
        }
        return candidate.readText()
    }

    @GetMapping("/vuln-tainted-file-param")
    fun vulnTaintedFileParam(@RequestParam baseDir: File, @RequestParam name: String): String {
        val canonBase = baseDir.canonicalFile
        val candidate = File(canonBase, name).canonicalFile
        if (!candidate.path.startsWith(canonBase.path + File.separator)) {
            throw SecurityException("escape")
        }
        return candidate.readText()
    }

    @GetMapping("/safe-ipv4-escaped")
    fun safeIpv4Escaped(@RequestParam host: String) {
        val ipRegex = Regex("^((25[0-5]|2[0-4]\\d|[01]?\\d\\d?)\\.){3}(25[0-5]|2[0-4]\\d|[01]?\\d\\d?)$")
        if (!ipRegex.matches(host)) {
            throw IllegalArgumentException("bad ip")
        }
        Runtime.getRuntime().exec("ping -c 1 $host")
    }

    @GetMapping("/vuln-raw-triple-wildcard")
    fun vulnRawTripleWildcard(@RequestParam host: String) {
        val badRegex = Regex("""^((25[0-5])\\.){3}$""")
        if (!badRegex.matches(host)) {
            throw IllegalArgumentException("bad ip")
        }
        Runtime.getRuntime().exec("ping -c 1 $host")
    }

    @GetMapping("/safe-companion-below")
    fun safeCompanionBelow(@RequestParam name: String): String {
        val target = COMPANION_BASE.resolve(name).normalize()
        if (!target.startsWith(COMPANION_BASE)) {
            throw SecurityException("escape")
        }
        return Files.readString(target)
    }

    @GetMapping("/vuln-local-shadow")
    fun vulnLocalShadow(@RequestParam userBase: String, @RequestParam name: String): String {
        val classBase = java.nio.file.Paths.get(userBase).toAbsolutePath().normalize()
        val target = classBase.resolve(name).normalize()
        if (!target.startsWith(classBase)) {
            throw SecurityException("escape")
        }
        return Files.readString(target)
    }

    companion object {
        private val COMPANION_BASE = java.nio.file.Paths.get("/var/app/companion").toAbsolutePath().normalize()
    }
}

fun configureKtorRoutes() {
    val baseDir = java.nio.file.Paths.get("/var/app/uploads").toAbsolutePath().normalize()
    get("/ktor-safe") {
        val name = call.parameters["f"] ?: ""
        val target = baseDir.resolve(name).normalize()
        if (!target.startsWith(baseDir)) {
            throw SecurityException("escape")
        }
        Files.readString(target)
    }
}
"#;
        let mut kt_files = vec![parse_and_lower(2, "KotlinTheorems.kt", "kotlin", kt_src)];
        let (_, kt_hits) = solve_linked_workspace(&mut kt_files);
        let kfid = |n: &str| {
            kt_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing kt fn {n}"))
                .func_id
        };
        for safe_fn in [
            "safeClassVal",
            "safeCompanionBelow",
            "safeAndroidFilesDir",
            "__route_get_0",
        ] {
            assert!(
                !kt_hits
                    .iter()
                    .any(|(g, h)| *g == kfid(safe_fn) && h.rule_id == 4),
                "Kotlin `{safe_fn}` MUST have 0 Path Traversal hits; hits = {kt_hits:?}"
            );
        }
        // Relational confinement on typed dir params (`File` / `Path`):
        // param 0 (`baseDir`) is recorded in `guarded_dir_param_bits` AND retains `HAZ_PATH` for
        // inter-procedural callers, while param 1 (`name`) is confined (NO `param_tag_bit(1)` in hit)!
        for rel_fn in ["safeTypedFileParam", "safeTypedPathParam"] {
            let f = kt_files[0]
                .functions
                .iter()
                .find(|f| f.name == rel_fn)
                .unwrap();
            assert_eq!(
                f.guarded_dir_param_bits,
                maple_abi::param_tag_bit(0),
                "Kotlin `{rel_fn}` must record baseDir (param 0) in guarded_dir_param_bits"
            );
            assert!(
                kt_hits
                    .iter()
                    .filter(|(g, h)| *g == f.func_id && h.rule_id == 4)
                    .all(|(_, h)| (h.taint_mask & maple_abi::param_tag_bit(1)) == 0),
                "Kotlin `{rel_fn}` must confine `name` (param 1) while preserving `baseDir` (param 0); hits = {kt_hits:?}"
            );
        }
        for vuln_fn in [
            "vulnMutableVar",
            "vulnLocalShadow",
            "vulnStringStartsWithNoSep",
            "vulnFileRoot",
            "vulnRawStringBaseParam",
            "vulnTaintedFileParam",
        ] {
            assert!(
                kt_hits
                    .iter()
                    .any(|(g, h)| *g == kfid(vuln_fn) && h.rule_id == 4),
                "Kotlin Red-Team `{vuln_fn}` MUST STILL fire Path Traversal (rule 4); hits = {kt_hits:?}"
            );
        }
        assert!(
            !kt_hits
                .iter()
                .any(|(g, h)| *g == kfid("safeIpv4Escaped") && h.rule_id == 2),
            "Theorem D Kotlin escaped IPv4 Regex MUST be safe (0 CMDi hits); hits = {kt_hits:?}"
        );
        assert!(
            kt_hits
                .iter()
                .any(|(g, h)| *g == kfid("vulnRawTripleWildcard") && h.rule_id == 2),
            "Theorem D Kotlin raw triple-quoted `\"\"\"\\\\.\"\"\"` wildcard MUST STILL fire CMDi (rule 2); hits = {kt_hits:?}"
        );

        // ---------------------------------------------------------------------
        // Theorems B + C (Swift):
        //  - Apple `FileManager.default.urls(for: .documentDirectory, ...)[0]` & `.first`
        //  - Enclosing `let` URL into Vapor route closure vs mutable `var`
        //  - Typed `URL` parameter relational confinement vs raw `String` param
        // ---------------------------------------------------------------------
        let swift_src = r#"
import Foundation

func safeFoundationIndex(name: String) throws -> String {
    let base = FileManager.default.urls(for: .documentDirectory, in: .userDomainMask)[0].standardizedFileURL
    let candidate = base.appendingPathComponent(name).standardizedFileURL
    guard candidate.path.hasPrefix(base.path + "/") else {
        throw NSError(domain: "sec", code: 403)
    }
    return try String(contentsOf: candidate)
}

func safeFoundationFirst(name: String) throws -> String {
    guard let docs = FileManager.default.urls(for: .cachesDirectory, in: .userDomainMask).first else {
        throw NSError(domain: "sec", code: 500)
    }
    let base = docs.standardizedFileURL
    let candidate = base.appendingPathComponent(name).standardizedFileURL
    guard candidate.path.hasPrefix(base.path + "/") else {
        throw NSError(domain: "sec", code: 403)
    }
    return try String(contentsOf: candidate)
}

func safeTypedUrlParam(baseDir: URL, name: String) throws -> String {
    let base = baseDir.standardizedFileURL
    let candidate = base.appendingPathComponent(name).standardizedFileURL
    guard candidate.path.hasPrefix(base.path + "/") else {
        throw NSError(domain: "sec", code: 403)
    }
    return try String(contentsOf: candidate)
}

func vulnRawStringSwift(base: String, name: String) throws -> String {
    let baseUrl = URL(fileURLWithPath: base).standardizedFileURL
    let candidate = baseUrl.appendingPathComponent(name).standardizedFileURL
    guard candidate.path.hasPrefix(baseUrl.path + "/") else {
        throw NSError(domain: "sec", code: 403)
    }
    return try String(contentsOf: candidate)
}

func configureVapor(_ app: Application) {
    let safeBase = URL(fileURLWithPath: "/var/app/uploads").standardizedFileURL
    var mutBase = URL(fileURLWithPath: "/var/app/uploads").standardizedFileURL
    app.get("safe") { req in
        let name = req.query["f"] ?? ""
        let candidate = safeBase.appendingPathComponent(name).standardizedFileURL
        guard candidate.path.hasPrefix(safeBase.path + "/") else {
            throw NSError(domain: "sec", code: 403)
        }
        return try String(contentsOf: candidate)
    }
    app.get("vuln") { req in
        let name = req.query["f"] ?? ""
        let candidate = mutBase.appendingPathComponent(name).standardizedFileURL
        guard candidate.path.hasPrefix(mutBase.path + "/") else {
            throw NSError(domain: "sec", code: 403)
        }
        return try String(contentsOf: candidate)
    }
}
"#;
        let mut swift_files = vec![parse_and_lower(
            3,
            "SwiftTheorems.swift",
            "swift",
            swift_src,
        )];
        let (_, swift_hits) = solve_linked_workspace(&mut swift_files);
        let sfid = |n: &str| {
            swift_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing swift fn {n}"))
                .func_id
        };
        for safe_fn in [
            "safeFoundationIndex",
            "safeFoundationFirst",
            "__route_get_0",
        ] {
            assert!(
                !swift_hits
                    .iter()
                    .any(|(g, h)| *g == sfid(safe_fn) && h.rule_id == 4),
                "Swift `{safe_fn}` MUST have 0 Path Traversal hits; hits = {swift_hits:?}"
            );
        }
        {
            let f = swift_files[0]
                .functions
                .iter()
                .find(|f| f.name == "safeTypedUrlParam")
                .unwrap();
            assert_eq!(
                f.guarded_dir_param_bits,
                maple_abi::param_tag_bit(0),
                "Swift `safeTypedUrlParam` must record baseDir (param 0) in guarded_dir_param_bits"
            );
            assert!(
                swift_hits
                    .iter()
                    .filter(|(g, h)| *g == f.func_id && h.rule_id == 4)
                    .all(|(_, h)| (h.taint_mask & maple_abi::param_tag_bit(1)) == 0),
                "Swift `safeTypedUrlParam` must confine `name` (param 1) while preserving `baseDir` (param 0); hits = {swift_hits:?}"
            );
        }
        for vuln_fn in ["vulnRawStringSwift", "__route_get_1"] {
            assert!(
                swift_hits
                    .iter()
                    .any(|(g, h)| *g == sfid(vuln_fn) && h.rule_id == 4),
                "Swift Red-Team `{vuln_fn}` MUST STILL fire Path Traversal (rule 4); hits = {swift_hits:?}"
            );
        }

        // ---------------------------------------------------------------------
        // Theorem C (.NET `Environment.GetFolderPath` + Go `os.UserHomeDir`)
        // ---------------------------------------------------------------------
        let cs_src = r#"
using System;
using System.IO;

public class AppStorage {
    public string SafeRead(string name) {
        var baseDir = Environment.GetFolderPath(Environment.SpecialFolder.ApplicationData);
        var full = Path.GetFullPath(Path.Combine(baseDir, name));
        if (!full.StartsWith(baseDir + Path.DirectorySeparatorChar)) {
            throw new UnauthorizedAccessException();
        }
        return File.ReadAllText(full);
    }

    public string VulnReadNoSep(string name) {
        var baseDir = Environment.GetFolderPath(Environment.SpecialFolder.ApplicationData);
        var full = Path.GetFullPath(Path.Combine(baseDir, name));
        if (!full.StartsWith(baseDir)) {
            throw new UnauthorizedAccessException();
        }
        return File.ReadAllText(full);
    }
}
"#;
        let mut cs_files = vec![parse_and_lower(4, "AppStorage.cs", "csharp", cs_src)];
        let (_, cs_hits) = solve_linked_workspace(&mut cs_files);
        let csfid = |n: &str| {
            cs_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing cs fn {n}"))
                .func_id
        };
        assert!(
            !cs_hits
                .iter()
                .any(|(g, h)| *g == csfid("SafeRead") && h.rule_id == 4),
            "C# `Environment.GetFolderPath` + trailing sep MUST be safe; hits = {cs_hits:?}"
        );
        assert!(
            cs_hits
                .iter()
                .any(|(g, h)| *g == csfid("VulnReadNoSep") && h.rule_id == 4),
            "C# `Environment.GetFolderPath` WITHOUT trailing sep MUST STILL fire Path Traversal; hits = {cs_hits:?}"
        );

        let go_src = r#"
package main

import (
    "errors"
    "os"
    "path/filepath"
    "strings"
)

func SafeReadHome(name string) ([]byte, error) {
    home, err := os.UserHomeDir()
    if err != nil {
        return nil, err
    }
    full, err := filepath.Abs(filepath.Join(home, name))
    if err != nil {
        return nil, err
    }
    if !strings.HasPrefix(full, home+string(os.PathSeparator)) {
        return nil, errors.New("escape")
    }
    return os.ReadFile(full)
}

func VulnReadHomeNoSep(name string) ([]byte, error) {
    home, err := os.UserHomeDir()
    if err != nil {
        return nil, err
    }
    full, err := filepath.Abs(filepath.Join(home, name))
    if err != nil {
        return nil, err
    }
    if !strings.HasPrefix(full, home) {
        return nil, errors.New("escape")
    }
    return os.ReadFile(full)
}
"#;
        let mut go_files = vec![parse_and_lower(5, "home_storage.go", "go", go_src)];
        let (_, go_hits) = solve_linked_workspace(&mut go_files);
        let gfid = |n: &str| {
            go_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing go fn {n}"))
                .func_id
        };
        assert!(
            !go_hits
                .iter()
                .any(|(g, h)| *g == gfid("SafeReadHome") && h.rule_id == 4),
            "Go `os.UserHomeDir()` + trailing sep MUST be safe; hits = {go_hits:?}"
        );
        assert!(
            go_hits
                .iter()
                .any(|(g, h)| *g == gfid("VulnReadHomeNoSep") && h.rule_id == 4),
            "Go `os.UserHomeDir()` WITHOUT trailing sep MUST STILL fire Path Traversal; hits = {go_hits:?}"
        );
    }

    #[test]
    fn wave3_red_team_three_soundness_fixes() {
        // ---------------------------------------------------------------------
        // Fix 1: Lexically exact `is_quoted_string_literal_text`
        // ---------------------------------------------------------------------
        assert!(!lower::is_quoted_string_literal_text(
            "\"/var/uploads\" + user + \"/\""
        ));
        assert!(!lower::is_quoted_string_literal_text(
            "#\"/var\"# + u + #\"/\"#"
        ));
        assert!(!lower::is_quoted_string_literal_text("#\"#"));
        assert!(!lower::is_quoted_string_literal_text(
            "r#\"a\"# + u + r#\"b\"#"
        ));
        assert!(!lower::is_quoted_string_literal_text("@\"a\" + u + @\"b\""));
        assert!(!lower::is_quoted_string_literal_text(
            "\"\"\"a\"\"\" + u + \"\"\"b\"\"\""
        ));
        assert!(!lower::is_quoted_string_literal_text("`a` + u + `b`"));
        assert!(lower::is_quoted_string_literal_text("\"/var/uploads/\""));
        assert!(lower::is_quoted_string_literal_text(
            "\"hello \\\"world\\\"\""
        ));
        assert!(lower::is_quoted_string_literal_text("#\"/var/uploads/\"#"));
        assert!(lower::is_quoted_string_literal_text("r#\"/var/\"#"));
        assert!(lower::is_quoted_string_literal_text("@\"C:\\uploads\\\""));
        assert!(lower::is_quoted_string_literal_text("@\"a\"\"b\""));
        assert!(lower::is_quoted_string_literal_text("\"\"\"abc\"\"\""));

        // Python & Swift concatenated prefix bypasses MUST STILL FIRE Path Traversal!
        let py_concat_bypass = r#"
import os

@app.get("/bypass")
def py_bypass(user, attacker):
    p = os.path.realpath(user)
    if p.startswith("/var/uploads" + attacker + "/"):
        return open(p)
"#;
        let mut py_files = vec![parse_and_lower(
            0,
            "py_bypass.py",
            "python",
            py_concat_bypass,
        )];
        let (_, py_hits) = solve_linked_workspace(&mut py_files);
        assert!(
            py_hits.iter().any(|(_, h)| h.rule_id == 4),
            "Fix 1: Python `startswith(\"/var/uploads\" + attacker + \"/\")` MUST fire Path Traversal; hits = {py_hits:?}"
        );

        let swift_concat_bypass = r###"
import Foundation

func swiftBypass(user: String, attacker: String) throws -> String {
    let cand = URL(fileURLWithPath: user).standardizedFileURL
    guard cand.path.hasPrefix(#"/var/uploads"# + attacker + #"/"#) else {
        throw NSError(domain: "sec", code: 403)
    }
    return try String(contentsOf: cand)
}
"###;
        let mut sw_files = vec![parse_and_lower(
            1,
            "sw_bypass.swift",
            "swift",
            swift_concat_bypass,
        )];
        let (_, sw_hits) = solve_linked_workspace(&mut sw_files);
        assert!(
            sw_hits.iter().any(|(_, h)| h.rule_id == 4),
            "Fix 1: Swift `hasPrefix(#\"/var/uploads\"# + attacker + #\"/\"#)` MUST fire Path Traversal; hits = {sw_hits:?}"
        );

        // ---------------------------------------------------------------------
        // Fix 2: Inter-Procedural Relational Confinement (`writeUnder` / `readUnder`)
        // ---------------------------------------------------------------------
        let kt_interproc = r#"
import java.io.File

fun writeUnder(entry: String, destDir: File): String {
    val canonicalDest = destDir.canonicalFile
    val outFile = File(canonicalDest, entry).canonicalFile
    if (!outFile.path.startsWith(canonicalDest.path + File.separator)) return ""
    return outFile.readText()
}

@GetMapping("/exploit")
fun exploit(@RequestParam rawDir: String, @RequestParam entry: String): String {
    val dir = File(rawDir).canonicalFile
    return writeUnder(entry, dir)
}

@GetMapping("/safe")
fun safeCaller(@RequestParam entry: String): String {
    return writeUnder(entry, File("/var/uploads"))
}
"#;
        let mut kt_files = vec![parse_and_lower(2, "Interproc.kt", "kotlin", kt_interproc)];
        let (_, kt_hits) = solve_linked_workspace(&mut kt_files);
        let kfid = |n: &str| {
            kt_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing kt fn {n}"))
                .func_id
        };
        assert!(
            kt_hits.iter().any(|(g, h)| *g == kfid("exploit")
                && h.rule_id == 4
                && (h.taint_mask & maple_abi::ALL_SOURCE_BITS) != 0),
            "Fix 2: Kotlin `exploit` passing tainted `destDir` into `writeUnder` MUST fire Path Traversal; hits = {kt_hits:?}"
        );
        assert!(
            !kt_hits
                .iter()
                .any(|(g, h)| *g == kfid("safeCaller") && h.rule_id == 4),
            "Fix 2: Kotlin `safeCaller` passing constant `File(\"/var/uploads\")` MUST be safe; hits = {kt_hits:?}"
        );

        // ---------------------------------------------------------------------
        // Fix 3: Language-exact raw vs escaped triple-quoted strings
        // ---------------------------------------------------------------------
        let py_triple = r#"
import os, re

@app.get("/py-triple-safe")
def py_triple_safe(name):
    if not re.fullmatch("""[a-z0-9]+\\.txt""", name):
        return "bad"
    os.system("cat " + name)
"#;
        let mut py_t_files = vec![parse_and_lower(3, "py_triple.py", "python", py_triple)];
        let (_, py_t_hits) = solve_linked_workspace(&mut py_t_files);
        assert!(
            !py_t_hits.iter().any(|(_, h)| h.rule_id == 2),
            "Fix 3: Python escaped triple-quoted `\"\"\"^[a-z0-9]+\\\\.txt$\"\"\"` MUST be safe; hits = {py_t_hits:?}"
        );

        let java_triple = r#"
import javax.servlet.http.HttpServletRequest;
import java.util.regex.Pattern;

public class TripleRegexJava {
    public void safeTriple(HttpServletRequest req) throws Exception {
        String name = req.getParameter("f");
        Pattern p = Pattern.compile("""
^[a-z0-9]+\\.txt$""");
        if (!p.matcher(name).matches()) {
            return;
        }
        Runtime.getRuntime().exec("cat " + name);
    }
}
"#;
        let mut java_t_files = vec![parse_and_lower(
            4,
            "TripleRegexJava.java",
            "java",
            java_triple,
        )];
        let (_, java_t_hits) = solve_linked_workspace(&mut java_t_files);
        assert!(
            !java_t_hits.iter().any(|(_, h)| h.rule_id == 2),
            "Fix 3: Java escaped triple-quoted `\"\"\"^[a-z0-9]+\\\\.txt$\"\"\"` MUST be safe; hits = {java_t_hits:?}"
        );

        let kt_triple = r#"
class TripleRegexKotlin {
    @GetMapping("/kt-triple-vuln")
    fun vulnTriple(@RequestParam name: String) {
        val re = Regex("""^[a-z0-9]+\\.txt$""")
        if (!re.matches(name)) {
            return
        }
        Runtime.getRuntime().exec("cat $name")
    }
}
"#;
        let mut kt_t_files = vec![parse_and_lower(
            5,
            "TripleRegexKotlin.kt",
            "kotlin",
            kt_triple,
        )];
        let (_, kt_t_hits) = solve_linked_workspace(&mut kt_t_files);
        assert!(
            kt_t_hits.iter().any(|(_, h)| h.rule_id == 2),
            "Fix 3: Kotlin RAW triple-quoted `\"\"\"^[a-z0-9]+\\\\.txt$\"\"\"` (wildcard `.`) MUST STILL fire CMDi; hits = {kt_t_hits:?}"
        );
    }

    #[test]
    fn wave7_flat_lowerer_ruby_kotlin_swift_and_red_team() {
        // 1. Ruby lambdas, chains, hash.fetch, inline rescue, Base64, Nokogiri, LDAP, SQLi, CMDi
        let ruby_vuln = r#"
class Wave7Controller < ApplicationController
  def lambda_and_sql
    x = request.headers["X-Input"].to_s
    t = ->(v) { v.to_s.unicode_normalize(:nfc) }
    d = t.call(x)
    ActiveRecord::Base.connection.exec_query("SELECT * FROM t WHERE id = '" + d + "'", "SQL", [], prepare: true)
  end

  def chain_and_xpath
    x = request.query_parameters[:q].to_s
    rec = { payload: x.then { |v| v.strip } }
    d = rec.fetch(:payload)
    Nokogiri::XML("<root/>").xpath("/root/item[@id='" + d + "']")
  end

  def rescue_and_xss
    x = params.require(:req).permit(:payload)[:payload].to_s
    d = JSON.parse(x)["value"] rescue ""
    send_data("<div>" + d + "</div>", type: "text/html")
  end

  def decode_and_deser
    x = cookies[:tok].to_s
    d = Base64.decode64(x)
    Marshal.load(d)
  end

  def parallel_and_path
    x = request.referer.to_s
    payload, _orig = x, "http"
    File.write("/var/uploads/" + payload, "ok")
  end

  def unanchored_validator_bypass
    x = request.headers["X-User"].to_s
    validator = Class.new do
      include ActiveModel::Validations
      attr_accessor :value
      validates :value, format: { with: /[a-z]+/ }
    end.new
    validator.value = x
    return unless validator.valid?
    ldap = Net::LDAP.new(host: "dir")
    ldap.search(base: "dc=ex,dc=com", filter: "(cn=" + x + ")")
  end

  def open3_shell_and_kw_bypasses
    x = request.user_agent.to_s
    Open3.capture2e("echo " + x, chdir: "/tmp")
    Open3.capture2e("sh", "-c", x)
  end
end
"#;
        let mut rb_vuln_files = vec![parse_and_lower(1, "wave7_vuln.rb", "ruby", ruby_vuln)];
        let (_, rb_vuln_hits) = solve_linked_workspace(&mut rb_vuln_files);
        for (rule, label) in [
            (1u32, "SQLi via stabby lambda + exec_query"),
            (9, "XPathi via .then + hash.fetch + Nokogiri.xpath"),
            (3, "XSS via inline rescue + send_data"),
            (6, "Deser via Base64.decode64 + Marshal.load"),
            (4, "Path via parallel assignment + File.write"),
            (8, "LDAPi bypass via unanchored Class.new validates"),
            (2, "CMDi bypass via Open3 keyword arg / sh -c"),
        ] {
            assert!(
                rb_vuln_hits.iter().any(|(_, h)| h.rule_id == rule),
                "Wave 7 Ruby {label} (rule {rule}) MUST fire; hits = {rb_vuln_hits:?}"
            );
        }

        // 2. Ruby provably safe cases MUST be suppressed!
        let ruby_safe = r#"
class Wave7SafeController < ApplicationController
  def safe_cases
    x = request.headers["X-User"].to_s
    validator = Class.new do
      include ActiveModel::Validations
      attr_accessor :value
      validates :value, format: { with: /\A[a-zA-Z0-9_-]+\z/ }
    end.new
    validator.value = x
    unless validator.valid?
      return
    end
    ldap = Net::LDAP.new(host: "dir")
    ldap.search(base: "dc=ex,dc=com", filter: "(cn=" + x + ")")
    Open3.capture2e("echo", x)
    esc = CGI.escape(x)
    response.set_header("Set-Cookie", "sid=" + esc)
    ActiveRecord::Base.connection.exec_query("SELECT * FROM users WHERE id = ?", "SQL", [x])
  end

  def safe_redirect_host
    x = request.query_parameters[:next].to_s
    host = URI.parse(x).host rescue ""
    unless host =~ /\A(api\.example\.com)\z/
      return
    end
    response.set_header("Location", x)
  end
end
"#;
        let mut rb_safe_files = vec![parse_and_lower(2, "wave7_safe.rb", "ruby", ruby_safe)];
        let (_, rb_safe_hits) = solve_linked_workspace(&mut rb_safe_files);
        assert!(
            rb_safe_hits.is_empty(),
            "Wave 7 Ruby provably safe cases MUST NOT fire; hits = {rb_safe_hits:?}"
        );

        // 3. Kotlin `.use`, `.apply`, `URI.create`, `"redirect:$x"`, `Regex(...)` replace, JEP 290 filter, relative redirect
        let kt_vuln = r#"
import io.ktor.server.application.*
import io.ktor.server.request.*
import io.ktor.server.response.*
import io.ktor.server.routing.*
import java.io.ByteArrayInputStream
import java.io.ObjectInputFilter
import java.io.ObjectInputStream
import java.net.URI
import java.net.http.HttpRequest
import org.slf4j.LoggerFactory
import org.springframework.web.bind.annotation.GetMapping
import org.springframework.web.bind.annotation.RequestParam

fun Route.vulnKtor() {
    post("/jobs") {
        val payload = call.receive<ByteArray>()
        ObjectInputStream(ByteArrayInputStream(payload)).use { it.readObject() }
    }
    post("/jobs-weak-filter") {
        val payload = call.receive<ByteArray>()
        ObjectInputStream(ByteArrayInputStream(payload)).use { ois ->
            ois.objectInputFilter = ObjectInputFilter.Config.createFilter("com.acme.*")
            ois.readObject()
        }
    }
    get("/redir-backslash-bypass") {
        val nextUrl = call.request.queryParameters["next"] ?: "/home"
        val p = if (nextUrl.startsWith("/") && !nextUrl.startsWith("//")) nextUrl else "/home"
        call.respondRedirect(p)
    }
}

class KtController {
    private val log = LoggerFactory.getLogger(KtController::class.java)

    @GetMapping("/sso")
    fun sso(@RequestParam returnTo: String): String {
        return "redirect:$returnTo"
    }

    @GetMapping("/log-bypass")
    fun logBypass(@RequestParam note: String) {
        val weak = note.replace(Regex("[\r]"), "")
        log.info("Note: {}", weak)
    }

    fun fetchMeta(issuerUrl: String) {
        val req = HttpRequest.newBuilder(URI.create("$issuerUrl/.well-known")).GET().build()
    }
}
"#;
        let mut kt_vuln_files = vec![parse_and_lower(3, "Wave7Vuln.kt", "kotlin", kt_vuln)];
        let (_, kt_vuln_hits) = solve_linked_workspace(&mut kt_vuln_files);
        let deser_count = kt_vuln_hits.iter().filter(|(_, h)| h.rule_id == 6).count();
        assert!(
            deser_count >= 2,
            "Wave 7 Kotlin `.use {{ it.readObject() }}` AND weak JEP 290 filter (no `;!*`) MUST BOTH fire rule 6; hits = {kt_vuln_hits:?}"
        );
        let redir_count = kt_vuln_hits.iter().filter(|(_, h)| h.rule_id == 11).count();
        assert!(
            redir_count >= 2,
            "Wave 7 Kotlin `return \"redirect:$returnTo\"` AND backslash-bypassable redirect guard MUST BOTH fire rule 11; hits = {kt_vuln_hits:?}"
        );
        assert!(
            kt_vuln_hits.iter().any(|(_, h)| h.rule_id == 13),
            "Wave 7 Kotlin `replace(Regex(\"[\\r]\"), \"\")` (missing \\n!) MUST STILL fire rule 13; hits = {kt_vuln_hits:?}"
        );
        assert!(
            kt_vuln_hits.iter().any(|(_, h)| h.rule_id == 5),
            "Wave 7 Kotlin `HttpRequest.newBuilder(URI.create(\"$issuerUrl/...\"))` MUST fire rule 5; hits = {kt_vuln_hits:?}"
        );

        let kt_safe = r#"
import io.ktor.server.application.*
import io.ktor.server.request.*
import io.ktor.server.response.*
import io.ktor.server.routing.*
import java.io.ByteArrayInputStream
import java.io.ObjectInputFilter
import java.io.ObjectInputStream
import org.slf4j.LoggerFactory
import org.springframework.web.bind.annotation.GetMapping
import org.springframework.web.bind.annotation.RequestParam

fun Route.safeKtor() {
    post("/jobs-safe") {
        val payload = call.receive<ByteArray>()
        ObjectInputStream(ByteArrayInputStream(payload)).use { ois ->
            ois.objectInputFilter = ObjectInputFilter.Config.createFilter("com.acme.JobSpec;!*")
            ois.readObject()
        }
    }
    get("/redir-safe") {
        val nextUrl = call.request.queryParameters["next"] ?: "/home"
        val p = if (nextUrl.startsWith("/") && !nextUrl.startsWith("//") && !nextUrl.contains("\\")) nextUrl else "/home"
        call.respondRedirect(p)
    }
}

class KtSafeController {
    private val log = LoggerFactory.getLogger(KtSafeController::class.java)
    private val allowed = mapOf("home" to "/app/home", "billing" to "/app/billing")

    @GetMapping("/sso-safe")
    fun ssoSafe(@RequestParam key: String): String {
        val dest = allowed[key] ?: "/app/home"
        return "redirect:$dest"
    }

    @GetMapping("/log-safe")
    fun logSafe(@RequestParam note: String) {
        val clean = note.replace(Regex("[\r\n\t]"), " ").take(200)
        log.info("Note: {}", clean)
    }
}
"#;
        let mut kt_safe_files = vec![parse_and_lower(4, "Wave7Safe.kt", "kotlin", kt_safe)];
        let (_, kt_safe_hits) = solve_linked_workspace(&mut kt_safe_files);
        assert!(
            kt_safe_hits.is_empty(),
            "Wave 7 Kotlin provably safe cases (JEP 290 `;!*`, 3-part redirect guard, immutable mapOf redirect, Regex [\\r\\n\\t] strip) MUST NOT fire; hits = {kt_safe_hits:?}"
        );

        // 4. Swift `if let url = URL(string: raw)` + sound vs bypassable relative redirect guard
        let swift_src = r#"
import Foundation
import UIKit
import Vapor

struct Wave7Swift {
    func forward(rawTarget: String) {
        if let url = URL(string: rawTarget) {
            UIApplication.shared.open(url, options: [:], completionHandler: nil)
        }
    }

    func redirectBypass(req: Request) throws -> Response {
        let next = (try? req.query.get(String.self, at: "next")) ?? "/home"
        let target = (next.hasPrefix("/") && !next.hasPrefix("//")) ? next : "/home"
        return req.redirect(to: target)
    }

    func redirectSafe(req: Request) throws -> Response {
        let next = (try? req.query.get(String.self, at: "next")) ?? "/home"
        let target = (next.hasPrefix("/") && !next.hasPrefix("//") && !next.contains("\\")) ? next : "/home"
        return req.redirect(to: target)
    }
}
"#;
        let mut sw_files = vec![parse_and_lower(5, "Wave7Swift.swift", "swift", swift_src)];
        let (_, sw_hits) = solve_linked_workspace(&mut sw_files);
        let sw_redir_hits: Vec<_> = sw_hits.iter().filter(|(_, h)| h.rule_id == 11).collect();
        assert_eq!(
            sw_redir_hits.len(),
            2,
            "Wave 7 Swift `if let url = URL(string: raw)` AND bypassable 2-part redirect guard MUST fire (2 hits), while 3-part guard MUST be safe; hits = {sw_hits:?}"
        );
    }

    #[test]
    fn wave8_rust_compiler_combinators_blocks_turbofish_and_nearest_crate_linker() {
        // 1. Rust combinators, `.parse::<T>()`, `unwrap_or` vs `unwrap_or_else(|_| orig)` soundness,
        //    `Path::file_name()` scoped to `HAZ_PATH` only, `block_tail` + `block_continuation`,
        //    `write!(&mut dst, ...)`, shell-stdin piping vs `Command::new("echo")`, and
        //    `minijinja` auto-escape vs `|safe`.
        let rust_src = r#"
use actix_web::{HttpRequest, HttpResponse, web};
use tokio::process::Command;

#[actix_web::post("/parse_fallback_bypass")]
pub async fn parse_fallback_bypass(req: HttpRequest) -> HttpResponse {
    let raw = req.headers().get("user-agent").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let data: String = raw.parse::<i64>().map(|n| n.to_string()).unwrap_or_else(|_| raw.clone());
    if let Ok(pkg) = sxd_document::parser::parse("<u/>") {
        let _ = sxd_xpath::evaluate_xpath(&pkg.as_document(), &format!("//u[@id='{}']", data));
    }
    HttpResponse::Ok().finish()
}

#[actix_web::post("/parse_clean_const_safe")]
pub async fn parse_clean_const_safe(req: HttpRequest) -> HttpResponse {
    let raw = req.headers().get("user-agent").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let coerced = raw.parse::<f64>().unwrap_or(0.0);
    let processed = coerced.to_string();
    if let Ok(pkg) = sxd_document::parser::parse("<u/>") {
        let _ = sxd_xpath::evaluate_xpath(&pkg.as_document(), &format!("//u[@id='{}']", processed));
    }
    HttpResponse::Ok().finish()
}

#[actix_web::post("/file_name_path_safe")]
pub async fn file_name_path_safe(req: HttpRequest) -> HttpResponse {
    let raw = req.headers().get("x-file").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let checked = format!("/var/app/data/{}", std::path::Path::new(&raw).file_name().and_then(|n| n.to_str()).unwrap_or(""));
    let _ = tokio::fs::read_to_string(&checked).await;
    HttpResponse::Ok().finish()
}

#[actix_web::post("/file_name_sqli_bypass")]
pub async fn file_name_sqli_bypass(req: HttpRequest) -> HttpResponse {
    let raw = req.headers().get("x-file").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let base = std::path::Path::new(&raw).file_name().and_then(|n| n.to_str()).unwrap_or("");
    let _ = diesel::sql_query(format!("SELECT * FROM files WHERE name = '{}'", base));
    HttpResponse::Ok().finish()
}

#[actix_web::post("/file_name_tainted_fallback_bypass")]
pub async fn file_name_tainted_fallback_bypass(req: HttpRequest) -> HttpResponse {
    let raw = req.headers().get("x-file").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    let checked = format!("/var/app/data/{}", std::path::Path::new(&raw).file_name().and_then(|n| n.to_str()).unwrap_or(&raw));
    let _ = tokio::fs::read_to_string(&checked).await;
    HttpResponse::Ok().finish()
}

#[actix_web::post("/shell_stdin_pipe_vuln")]
pub async fn shell_stdin_pipe_vuln(req: HttpRequest) -> HttpResponse {
    let raw = req.headers().get("x-arg").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    if let Ok(mut interp) = Command::new("bash").arg("-s").stdin(std::process::Stdio::piped()).spawn() {
        if let Some(mut script) = interp.stdin.take() {
            script.write_all(format!("echo {}\n", raw).as_bytes()).await.ok();
        }
        interp.wait().await.ok();
    }
    HttpResponse::Ok().finish()
}

#[actix_web::post("/direct_execve_echo_safe")]
pub async fn direct_execve_echo_safe(req: HttpRequest) -> HttpResponse {
    let raw = req.headers().get("x-arg").and_then(|v| v.to_str().ok()).unwrap_or("").to_string();
    Command::new("echo").arg(&raw).output().await.ok();
    HttpResponse::Ok().finish()
}

#[actix_web::post("/for_block_continuation_and_write_macro")]
pub async fn for_block_continuation_and_write_macro(body: web::Bytes) -> HttpResponse {
    let parsed = serde_json::from_slice::<serde_json::Value>(&body).ok().and_then(|v| v.get("k").and_then(|p| p.as_str()).map(|s| s.to_string())).unwrap_or_default();
    let mut tok = String::new();
    for part in parsed.split(',') { tok = part.to_string(); }
    let mut data = String::new();
    write!(&mut data, "{}", tok).ok();
    let cmd = std::ffi::CString::new(format!("grep {} /var/log/a.log", data)).unwrap_or_default();
    unsafe { libc::system(cmd.as_ptr()) };
    HttpResponse::Ok().finish()
}
"#;
        let mut files = vec![parse_and_lower(0, "wave8_rust.rs", "rust", rust_src)];
        let (_, hits) = solve_linked_workspace(&mut files);
        let fid = |n: &str| {
            files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap()
                .func_id
        };
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("parse_fallback_bypass") && h.rule_id == 9),
            "parse::<i64>().unwrap_or_else(|_| raw) MUST still fire XPathi; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("parse_clean_const_safe") && h.rule_id == 9),
            "parse::<f64>().unwrap_or(0.0) MUST be safe; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("file_name_path_safe") && h.rule_id == 4),
            "Path::new(&raw).file_name() MUST clear HAZ_PATH; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("file_name_sqli_bypass") && h.rule_id == 1),
            "Path::file_name() MUST NOT clear SQLi; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("file_name_tainted_fallback_bypass") && h.rule_id == 4),
            "Path::file_name().unwrap_or(&raw) with tainted fallback MUST still fire Path Traversal; hits = {hits:?}"
        );
        assert!(
            hits.iter()
                .any(|(g, h)| *g == fid("shell_stdin_pipe_vuln") && h.rule_id == 2),
            "Command::new(\"bash\").arg(\"-s\") + stdin.write_all(tainted) MUST fire CMDi; hits = {hits:?}"
        );
        assert!(
            !hits
                .iter()
                .any(|(g, h)| *g == fid("direct_execve_echo_safe") && h.rule_id == 2),
            "Command::new(\"echo\").arg(&raw) MUST stay safe; hits = {hits:?}"
        );
        assert!(
            hits.iter().any(|(g, h)| {
                *g == fid("for_block_continuation_and_write_macro") && h.rule_id == 2
            }),
            "serde_json turbofish + for block_continuation + write!(&mut data) + libc::system MUST fire CMDi; hits = {hits:?}"
        );

        // 2. Nearest-ancestor Rust `crate::mod::fn` resolution across sibling crates in a workspace
        let app_a_helpers = r#"
pub fn read_item() -> String {
    std::env::var("APP_A_ITEM").unwrap_or_default()
}
"#;
        let app_b_helpers = r#"
pub fn read_item() -> String {
    "constant_safe_value".to_string()
}
"#;
        let app_a_route = r#"
pub async fn handler_a() {
    let v = crate::helpers::read_item();
    let _ = diesel::sql_query(format!("SELECT * FROM t WHERE k = '{}'", v));
}
"#;
        let app_b_route = r#"
pub async fn handler_b() {
    let v = crate::helpers::read_item();
    let _ = diesel::sql_query(format!("SELECT * FROM t WHERE k = '{}'", v));
}
"#;
        let mut mono_files = vec![
            parse_and_lower(0, "app_a/helpers.rs", "rust", app_a_helpers),
            parse_and_lower(1, "app_b/helpers.rs", "rust", app_b_helpers),
            parse_and_lower(2, "app_a/routes/a.rs", "rust", app_a_route),
            parse_and_lower(3, "app_b/routes/b.rs", "rust", app_b_route),
        ];
        let (_, mono_hits) = solve_linked_workspace(&mut mono_files);
        let fid_a = mono_files[2]
            .functions
            .iter()
            .find(|f| f.name == "handler_a")
            .unwrap()
            .func_id;
        let fid_b = mono_files[3]
            .functions
            .iter()
            .find(|f| f.name == "handler_b")
            .unwrap()
            .func_id;
        assert!(
            mono_hits.iter().any(|(g, h)| *g == fid_a && h.rule_id == 1),
            "app_a::handler_a MUST link nearest crate::helpers (tainted) and fire SQLi; hits = {mono_hits:?}"
        );
        assert!(
            !mono_hits.iter().any(|(g, h)| *g == fid_b && h.rule_id == 1),
            "app_b::handler_b MUST link nearest crate::helpers (clean constant) and NOT collide with app_a; hits = {mono_hits:?}"
        );
    }

    #[test]
    fn wave9_c_cpp_compiler_lowering_and_guards() {
        // 1. C: POSIX regcomp/regexec + copy-alias fallback, strcmp allowlist, strncmp RFC 3986
        //    origin-prefix SSRF-only, fread, C fn pointer, struct brace init, execl, xmlReaderForMemory,
        //    xmlXPathCompile, sqlite3_get_table, ldap_compare_ext_s, curl_url_set, getaddrinfo,
        //    PLUS every Red-Team bypass!
        let c_src = r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <regex.h>
#include <unistd.h>

struct c_ctx { const char *captured; };
static const char *c_passthrough(const char *s) { while (*s == ' ') s++; return s; }
static const char *c_capture(const struct c_ctx *c) { return c->captured; }

void c_safe_regcomp_copy_alias(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    regex_t re;
    const char *arg = data;
    if (regcomp(&re, "^[a-zA-Z0-9_-]+$", REG_EXTENDED) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = "safe_default";
        regfree(&re);
    }
    char cmd[256];
    snprintf(cmd, sizeof(cmd), "echo %s", arg);
    system(cmd);
}

void c_safe_strcmp_copy_alias(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    const char *arg = data;
    if (strcmp(data, "alpha") != 0 && strcmp(data, "beta") != 0) arg = "alpha";
    char cmd[256];
    snprintf(cmd, sizeof(cmd), "echo %s", arg);
    system(cmd);
}

void c_safe_strncmp_ssrf_origin(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    const char *arg = data;
    if (strncmp(data, "https://api.internal.svc/", 25) != 0 &&
        strncmp(data, "https://cdn.internal.svc/", 25) != 0) {
        arg = "https://api.internal.svc/data";
    }
    CURL *c = curl_easy_init();
    curl_easy_setopt(c, CURLOPT_URL, arg);
}

void c_safe_execl_non_shell(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    execl("/bin/echo", "echo", data, (char *)NULL);
}

void c_safe_xml_reader_nonet(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    xmlReaderForMemory(data, (int)strlen(data), "a.xml", NULL, XML_PARSE_NONET);
}

void c_bypass_regcomp_newline(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    regex_t re;
    const char *arg = data;
    if (regcomp(&re, "^[a-z]+$", REG_EXTENDED | REG_NEWLINE) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = "safe";
        regfree(&re);
    }
    system(arg);
}

void c_bypass_regcomp_unanchored(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    regex_t re;
    const char *arg = data;
    if (regcomp(&re, "[a-z]+", REG_EXTENDED) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = "safe";
        regfree(&re);
    }
    system(arg);
}

void c_bypass_use_unreassigned_data(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    regex_t re;
    const char *arg = data;
    if (regcomp(&re, "^[a-z]+$", REG_EXTENDED) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = "safe";
        regfree(&re);
    }
    system(data);
}

void c_bypass_tainted_fallback(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    const char *other = getenv("QUERY_STRING");
    regex_t re;
    const char *arg = data;
    if (regcomp(&re, "^[a-z]+$", REG_EXTENDED) == 0) {
        if (regexec(&re, data, 0, NULL, 0) != 0) arg = other;
        regfree(&re);
    }
    system(arg);
}

void c_bypass_strncmp_cmdi(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    const char *arg = data;
    if (strncmp(data, "safe", 4) != 0) arg = "safe";
    system(arg);
}

void c_bypass_strncmp_ssrf_no_slash(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    const char *arg = data;
    if (strncmp(data, "https://api.internal.svc", 24) != 0) arg = "https://api.internal.svc/";
    CURL *c = curl_easy_init();
    curl_easy_setopt(c, CURLOPT_URL, arg);
}

void c_bypass_strcmp_or_wrong_op(int argc, char **argv) {
    const char *data = (argc > 1) ? argv[1] : "";
    if (strcmp(data, "a") != 0 || strcmp(data, "b") != 0) {
        system(data);
    }
}

void c_vuln_fread_fnptr_struct_sinks(void) {
    char buf[256];
    size_t got = fread(buf, 1, 100, stdin);
    buf[got] = '\0';
    const char *(*fn)(const char *) = c_passthrough;
    const char *d1 = fn(buf);
    struct c_ctx clx = { d1 };
    const char *d2 = c_capture(&clx);
    execl("/bin/sh", "sh", "-c", d2, (char *)NULL);
    xmlReaderForMemory(d2, 10, "a.xml", NULL, XML_PARSE_NOENT);
    xmlXPathCompile((const unsigned char *)d2);
    sqlite3_get_table(NULL, d2, NULL, NULL, NULL, NULL);
    ldap_compare_ext_s(NULL, d2, "cn", NULL, NULL, NULL);
    curl_url_set(NULL, CURLUPART_URL, d2, 0);
    getaddrinfo(d2, "80", NULL, NULL);
}
"#;
        let mut c_files = vec![parse_and_lower(0, "wave9.c", "c", c_src)];
        let (_, c_hits) = solve_linked_workspace(&mut c_files);
        let cfid = |name: &str| {
            c_files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing C fn {name}"))
                .func_id
        };
        for safe_fn in [
            "c_safe_regcomp_copy_alias",
            "c_safe_strcmp_copy_alias",
            "c_safe_strncmp_ssrf_origin",
            "c_safe_execl_non_shell",
            "c_safe_xml_reader_nonet",
        ] {
            let gid = cfid(safe_fn);
            assert!(
                !c_hits.iter().any(|(g, h)| *g == gid && h.rule_id <= 15),
                "Safe C function `{safe_fn}` must have 0 injection hits; hits = {:?}",
                c_hits.iter().filter(|(g, _)| *g == gid).collect::<Vec<_>>()
            );
        }
        for (bypass_fn, expected_rule) in [
            ("c_bypass_regcomp_newline", 2u32),
            ("c_bypass_regcomp_unanchored", 2),
            ("c_bypass_use_unreassigned_data", 2),
            ("c_bypass_tainted_fallback", 2),
            ("c_bypass_strncmp_cmdi", 2),
            ("c_bypass_strncmp_ssrf_no_slash", 5),
            ("c_bypass_strcmp_or_wrong_op", 2),
        ] {
            let gid = cfid(bypass_fn);
            assert!(
                c_hits
                    .iter()
                    .any(|(g, h)| *g == gid && h.rule_id == expected_rule),
                "Red-Team C bypass `{bypass_fn}` MUST fire rule {expected_rule}; hits = {:?}",
                c_hits.iter().filter(|(g, _)| *g == gid).collect::<Vec<_>>()
            );
        }
        let vuln_gid = cfid("c_vuln_fread_fnptr_struct_sinks");
        for expected_rule in [1u32, 2, 5, 7, 8, 9] {
            assert!(
                c_hits
                    .iter()
                    .any(|(g, h)| *g == vuln_gid && h.rule_id == expected_rule),
                "c_vuln_fread_fnptr_struct_sinks MUST fire rule {expected_rule}; hits = {:?}",
                c_hits
                    .iter()
                    .filter(|(g, _)| *g == vuln_gid)
                    .collect::<Vec<_>>()
            );
        }

        // 2. C++: std::regex_match vs std::regex_search, lambdas, virtual dispatch, aggregate init,
        //    direct-init std::ifstream, HTML escape loop vs incomplete escape loop, set_content text/html vs text/plain
        let cpp_src = r#"
#include <string>
#include <regex>
#include <fstream>
#include <iostream>
#include <optional>
#include <sstream>

namespace httplib {
struct Request { std::string get_param_value(const std::string &k) const; std::string body; };
struct Response { void set_content(const std::string &s, const std::string &ct); void set_redirect(const std::string &u, int code); };
}

struct ValueSource { virtual std::string get() const = 0; virtual ~ValueSource() = default; };
struct HeldValue : ValueSource {
    std::string v;
    explicit HeldValue(const std::string &s) : v(s) {}
    std::string get() const override { return v; }
};
struct Payload { std::string value; };

void cpp_safe_regex_match_copy_alias(const httplib::Request &req, httplib::Response &res) {
    std::string data = req.get_param_value("k");
    std::string arg = data;
    if (!std::regex_match(data, std::regex("[a-z0-9]+"))) arg = "safe";
    std::system(arg.c_str());
    res.set_content(data, "text/plain");
}

void cpp_safe_html_escape_loop(const httplib::Request &req, httplib::Response &res) {
    std::string data = req.get_param_value("q");
    std::string arg;
    for (char c : data) {
        if (c == '&') arg += "&amp;";
        else if (c == '<') arg += "&lt;";
        else if (c == '>') arg += "&gt;";
        else if (c == '"') arg += "&quot;";
        else if (c == '\'') arg += "&#39;";
        else arg.push_back(c);
    }
    res.set_content(std::string("<div>") + arg + "</div>", "text/html");
}

void cpp_bypass_regex_search_unanchored(const httplib::Request &req, httplib::Response &res) {
    std::string data = req.get_param_value("k");
    if (!std::regex_search(data, std::regex("[a-z]+"))) return;
    std::system(data.c_str());
    res.set_content("ok", "text/plain");
}

void cpp_bypass_incomplete_html_escape_loop(const httplib::Request &req, httplib::Response &res) {
    std::string data = req.get_param_value("q");
    std::string arg;
    for (char c : data) {
        if (c == '&') arg += "&amp;";
        else if (c == '<') arg += "&lt;";
        else if (c == '>') arg += "&gt;";
        else arg.push_back(c);
    }
    res.set_content(std::string("<div title=\"") + arg + "\"></div>", "text/html");
}

void cpp_vuln_virtual_lambda_agg_ifstream_stl(const httplib::Request &req, httplib::Response &res) {
    std::string raw = req.body;
    auto fn = [](const std::string &s) { return s; };
    std::string d1 = fn(raw);
    HeldValue held(d1);
    const ValueSource &vs = held;
    std::string d2 = vs.get();
    Payload pd{d2};
    std::string d3 = pd.value;
    std::ifstream fin(d3);
    res.set_redirect(d3, 302);
    res.set_content(std::string("<p>") + d3 + "</p>", "text/html");
}
"#;
        let mut cpp_files = vec![parse_and_lower(0, "wave9.cpp", "cpp", cpp_src)];
        let (_, cpp_hits) = solve_linked_workspace(&mut cpp_files);
        let cppfid = |name: &str| {
            cpp_files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing C++ fn {name}"))
                .func_id
        };
        for safe_fn in [
            "cpp_safe_regex_match_copy_alias",
            "cpp_safe_html_escape_loop",
        ] {
            let gid = cppfid(safe_fn);
            assert!(
                !cpp_hits.iter().any(|(g, h)| *g == gid && h.rule_id <= 15),
                "Safe C++ function `{safe_fn}` must have 0 injection hits; hits = {:?}",
                cpp_hits
                    .iter()
                    .filter(|(g, _)| *g == gid)
                    .collect::<Vec<_>>()
            );
        }
        assert!(
            cpp_hits
                .iter()
                .any(|(g, h)| *g == cppfid("cpp_bypass_regex_search_unanchored") && h.rule_id == 2),
            "Unanchored std::regex_search MUST fire CMDi; hits = {cpp_hits:?}"
        );
        assert!(
            cpp_hits.iter().any(|(g, h)| {
                *g == cppfid("cpp_bypass_incomplete_html_escape_loop") && h.rule_id == 3
            }),
            "Incomplete HTML escape loop (missing quotes) MUST still fire XSS; hits = {cpp_hits:?}"
        );
        let cpp_vuln_gid = cppfid("cpp_vuln_virtual_lambda_agg_ifstream_stl");
        for expected_rule in [3u32, 4, 11] {
            assert!(
                cpp_hits
                    .iter()
                    .any(|(g, h)| *g == cpp_vuln_gid && h.rule_id == expected_rule),
                "cpp_vuln_virtual_lambda_agg_ifstream_stl MUST fire rule {expected_rule}; hits = {:?}",
                cpp_hits
                    .iter()
                    .filter(|(g, _)| *g == cpp_vuln_gid)
                    .collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn wave10_derived_parse_bash_php_python_java_js_ts_theorems() {
        // 1. C# Exception-Guarded Derived-Parse Proof Theorem (safe vs 5 adversarial bypasses)
        let cs_src = r#"
using System;
using System.CodeDom.Compiler;
using System.Web;

class DerivedParseTest {
    void SafeNullTryParseCheck(HttpRequest req) {
        string data = req.QueryString["id"];
        int? parsedNum = null;
        try {
            parsedNum = int.Parse(data);
        } catch (FormatException) {
            Console.WriteLine("invalid");
        }
        if (parsedNum != null) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (10 + " + data + ");");
        }
    }

    void SafeHasValueCheck(HttpRequest req) {
        string data = req.QueryString["id"];
        int? parsedNum = null;
        try {
            parsedNum = int.Parse(data);
        } catch (FormatException) {}
        if (parsedNum.HasValue) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (10 + " + data + ");");
        }
    }

    void SafeTryParseDirect(HttpRequest req) {
        string data = req.QueryString["id"];
        if (int.TryParse(data, out _)) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (10 + " + data + ");");
        }
    }

    void BypassInitNonNullBeforeTry(HttpRequest req) {
        string data = req.QueryString["id"];
        int? parsedNum = 0;
        try {
            parsedNum = int.Parse(data);
        } catch (FormatException) {}
        if (parsedNum != null) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (10 + " + data + ");");
        }
    }

    void BypassCatchAssignsNonNull(HttpRequest req) {
        string data = req.QueryString["id"];
        int? parsedNum = null;
        try {
            parsedNum = int.Parse(data);
        } catch (FormatException) {
            parsedNum = 0;
        }
        if (parsedNum != null) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (10 + " + data + ");");
        }
    }

    void BypassMutateDataAfterParse(HttpRequest req) {
        string data = req.QueryString["id"];
        string other = req.QueryString["payload"];
        int? parsedNum = null;
        try {
            parsedNum = int.Parse(data);
        } catch (FormatException) {}
        data = other;
        if (parsedNum != null) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (10 + " + data + ");");
        }
    }

    void BypassNonNullWriteInsideTryBeforeThrow(HttpRequest req) {
        string data = req.QueryString["id"];
        int? parsedNum = null;
        try {
            parsedNum = 0;
            parsedNum = int.Parse(data);
        } catch (FormatException) {}
        if (parsedNum != null) {
            CodeDomProvider.CreateProvider("CSharp").CompileAssemblyFromSource(null, "return (10 + " + data + ");");
        }
    }

    void BypassCrlfHeaderAfterIntParse(HttpRequest req, HttpResponse resp) {
        string data = req.QueryString["id"];
        int? parsedNum = null;
        try {
            parsedNum = int.Parse(data);
        } catch (FormatException) {}
        if (parsedNum != null) {
            resp.AddHeader("X-Id", data);
        }
    }
}
"#;
        let mut cs_files = vec![parse_and_lower(0, "wave10.cs", "csharp", cs_src)];
        let (_, cs_hits) = solve_linked_workspace(&mut cs_files);
        let csfid = |name: &str| {
            cs_files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing C# fn {name}"))
                .func_id
        };
        for safe_fn in [
            "SafeNullTryParseCheck",
            "SafeHasValueCheck",
            "SafeTryParseDirect",
        ] {
            let gid = csfid(safe_fn);
            assert!(
                !cs_hits.iter().any(|(g, h)| *g == gid && h.rule_id == 10),
                "Safe C# `{safe_fn}` must have 0 code-injection hits; hits = {:?}",
                cs_hits
                    .iter()
                    .filter(|(g, _)| *g == gid)
                    .collect::<Vec<_>>()
            );
        }
        for vuln_fn in [
            "BypassInitNonNullBeforeTry",
            "BypassCatchAssignsNonNull",
            "BypassMutateDataAfterParse",
            "BypassNonNullWriteInsideTryBeforeThrow",
        ] {
            let gid = csfid(vuln_fn);
            assert!(
                cs_hits.iter().any(|(g, h)| *g == gid && h.rule_id == 10),
                "Bypass C# `{vuln_fn}` MUST STILL fire code-injection (rule 10); hits = {:?}",
                cs_hits
                    .iter()
                    .filter(|(g, _)| *g == gid)
                    .collect::<Vec<_>>()
            );
        }
        assert!(
            cs_hits
                .iter()
                .any(|(g, h)| *g == csfid("BypassCrlfHeaderAfterIntParse") && h.rule_id == 12),
            "C# int.Parse allows trailing CRLF whitespace -> Header Injection (rule 12) MUST STILL fire; hits = {cs_hits:?}"
        );

        // 2. Bash `=~` quoted-RHS rejection, copy-alias fallback, backtick basename, & RFC 3986 URL guard
        let bash_src = r#"#!/bin/bash
safe_fallback_copy_alias() {
  data="$QUERY_STRING"
  arg="$data"
  _re='^[a-z0-9]+$'
  if [[ ! "$data" =~ $_re ]]; then arg="safe"; fi
  eval echo "$arg"
}
safe_backtick_basename() {
  data="$HTTP_HOST"
  checked="/var/app/data/`basename -- "$data"`"
  cat "$checked"
}
safe_url_origin() {
  data="$HTTP_HOST"
  _url_re='^https?://[^[:space:]\]+$'
  if [[ ! "$data" =~ $_url_re ]]; then exit 1; fi
  _authority=$(printf '%s' "$data" | sed -E 's|^[a-zA-Z]+://||; s|[/?#].*||')
  _host="${_authority%%:*}"
  _host_re='^(api\.example\.com|cdn\.example\.com)$'
  if [[ "$_authority" == *@* || ! "$_host" =~ $_host_re ]]; then exit 1; fi
  curl -s -- "$data"
}
bypass_quoted_rhs_regex() {
  data="$QUERY_STRING"
  _re='^[a-z0-9]+$'
  if [[ ! "$data" =~ "$_re" ]]; then exit 1; fi
  eval echo "$data"
}
bypass_dynamic_rhs_regex() {
  data="$QUERY_STRING"
  _re="$HTTP_HOST"
  if [[ ! "$data" =~ $_re ]]; then exit 1; fi
  eval echo "$data"
}
bypass_unreassigned_data_after_fallback() {
  data="$QUERY_STRING"
  arg="$data"
  _re='^[a-z0-9]+$'
  if [[ ! "$data" =~ $_re ]]; then arg="safe"; fi
  eval echo "$data"
}
bypass_ssrf_missing_userinfo_at_check() {
  data="$HTTP_HOST"
  _url_re='^https?://[^[:space:]\]+$'
  if [[ ! "$data" =~ $_url_re ]]; then exit 1; fi
  _authority=$(printf '%s' "$data" | sed -E 's|^[a-zA-Z]+://||; s|[/?#].*||')
  _host="${_authority%%:*}"
  _host_re='^(api\.example\.com|cdn\.example\.com)$'
  if [[ ! "$_host" =~ $_host_re ]]; then exit 1; fi
  curl -s -- "$data"
}
bypass_ssrf_missing_scheme_check() {
  data="$HTTP_HOST"
  _authority=$(printf '%s' "$data" | sed -E 's|^[a-zA-Z]+://||; s|[/?#].*||')
  _host="${_authority%%:*}"
  _host_re='^(api\.example\.com|cdn\.example\.com)$'
  if [[ "$_authority" == *@* || ! "$_host" =~ $_host_re ]]; then exit 1; fi
  curl -s -- "$data"
}
bypass_ssrf_wildcard_url_re() {
  data="$HTTP_HOST"
  _url_re='^https?://.*$'
  if [[ ! "$data" =~ $_url_re ]]; then exit 1; fi
  _authority=$(printf '%s' "$data" | sed -E 's|^[a-zA-Z]+://||; s|[/?#].*||')
  _host="${_authority%%:*}"
  _host_re='^(api\.example\.com|cdn\.example\.com)$'
  if [[ "$_authority" == *@* || ! "$_host" =~ $_host_re ]]; then exit 1; fi
  curl -s -- "$data"
}
bypass_ssrf_quoted_at_glob() {
  data="$HTTP_HOST"
  _url_re='^https?://[^[:space:]\]+$'
  if [[ ! "$data" =~ $_url_re ]]; then exit 1; fi
  _authority=$(printf '%s' "$data" | sed -E 's|^[a-zA-Z]+://||; s|[/?#].*||')
  _host="${_authority%%:*}"
  _host_re='^(api\.example\.com|cdn\.example\.com)$'
  if [[ "$_authority" == "*@*" || ! "$_host" =~ $_host_re ]]; then exit 1; fi
  curl -s -- "$data"
}
bypass_ssrf_broken_sed_script() {
  data="$HTTP_HOST"
  _url_re='^https?://[^[:space:]\]+$'
  if [[ ! "$data" =~ $_url_re ]]; then exit 1; fi
  _authority=$(printf '%s' "$data" | sed 's|://||; s|[/?#]|_|')
  _host="${_authority%%:*}"
  _host_re='^(api\.example\.com|cdn\.example\.com)$'
  if [[ "$_authority" == *@* || ! "$_host" =~ $_host_re ]]; then exit 1; fi
  curl -s -- "$data"
}
safe_url_origin_strict_charset() {
  data="$HTTP_HOST"
  _url_re='^https://[a-z0-9./-]+$'
  if [[ ! "$data" =~ $_url_re ]]; then exit 1; fi
  _authority=$(printf '%s' "$data" | sed -E 's|^[a-zA-Z]+://||; s|[/?#].*||')
  _host="${_authority%%:*}"
  _host_re='^(api\.example\.com|cdn\.example\.com)$'
  if [[ "$_authority" == *@* || ! "$_host" =~ $_host_re ]]; then exit 1; fi
  curl -s -- "$data"
}
"#;
        let mut sh_files = vec![parse_and_lower(0, "wave10.sh", "bash", bash_src)];
        let (_, sh_hits) = solve_linked_workspace(&mut sh_files);
        let shfid = |name: &str| {
            sh_files[0]
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("missing bash fn {name}"))
                .func_id
        };
        for safe_fn in [
            "safe_fallback_copy_alias",
            "safe_backtick_basename",
            "safe_url_origin",
            "safe_url_origin_strict_charset",
        ] {
            let gid = shfid(safe_fn);
            assert!(
                !sh_hits.iter().any(|(g, h)| *g == gid && h.rule_id <= 15),
                "Safe bash `{safe_fn}` must have 0 injection hits; hits = {:?}",
                sh_hits
                    .iter()
                    .filter(|(g, _)| *g == gid)
                    .collect::<Vec<_>>()
            );
        }
        for (vuln_fn, rule) in [
            ("bypass_quoted_rhs_regex", 2u32),
            ("bypass_dynamic_rhs_regex", 2),
            ("bypass_unreassigned_data_after_fallback", 2),
            ("bypass_ssrf_missing_userinfo_at_check", 5),
            ("bypass_ssrf_missing_scheme_check", 5),
            ("bypass_ssrf_wildcard_url_re", 5),
            ("bypass_ssrf_quoted_at_glob", 5),
            ("bypass_ssrf_broken_sed_script", 5),
        ] {
            let gid = shfid(vuln_fn);
            assert!(
                sh_hits.iter().any(|(g, h)| *g == gid && h.rule_id == rule),
                "Bypass bash `{vuln_fn}` MUST fire rule {rule}; hits = {:?}",
                sh_hits
                    .iter()
                    .filter(|(g, _)| *g == gid)
                    .collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn wave11_closures_getters_anon_classes_records_multi_return_and_stdlibs() {
        // 1. JavaScript & TypeScript: closures, curried closures, getters, object methods,
        //    Promise executor resolve, destructuring, spread, Buffer/util.format/array transforms
        let js_src = r#"
const cp = require("child_process");
const util = require("util");

function vuln_arrow(req) {
  const raw = req.query.x;
  const trim = (v) => String(v).trim();
  cp.exec(trim(raw));
}
function vuln_curried(req) {
  const raw = req.query.x;
  const make = (v) => () => v;
  const g = make(raw);
  cp.exec(g());
}
function vuln_getter_local(req) {
  const raw = req.query.x;
  const box = { get value() { const t = raw.trim(); return t; } };
  cp.exec(box.value);
}
function vuln_obj_method(req) {
  const raw = req.query.x;
  const box = { get() { return raw; } };
  cp.exec(box.get());
}
async function vuln_promise_resolve(req) {
  const raw = req.query.x;
  const data = await new Promise((resolve) => { resolve(raw); });
  cp.exec(data);
}
function vuln_destructure_and_spread(req) {
  const raw = req.query.x;
  const obj = { a: "safe", b: raw };
  const copy = { ...obj };
  const { b } = copy;
  cp.exec(b);
}
function vuln_array_spread_at(req) {
  const raw = req.query.x;
  const arr = [...[raw]];
  cp.exec(arr.at(0));
}
function vuln_buf_util(req) {
  const raw = req.query.x;
  const data = util.format("%s", Buffer.from(raw, "hex").toString());
  cp.exec(data);
}
function vuln_map_third_arg_array(req) {
  const raw = req.query.x;
  const out = [raw].map((_, __, arr) => arr[0]);
  cp.exec(out[0]);
}
function safe_map_second_arg_index(req) {
  const raw = req.query.x;
  const out = [raw].map((_, idx) => idx);
  cp.exec(out.join(","));
}
function safe_arrow_const(req) {
  const raw = req.query.x;
  const f = (v) => "safe";
  cp.exec(f(raw));
}
function safe_curried_const(req) {
  const raw = req.query.x;
  const make = (v) => () => "safe";
  cp.exec(make(raw)());
}
function safe_getter_const(req) {
  const raw = req.query.x;
  const box = { get value() { return "safe"; }, other: raw };
  cp.exec(box.value);
}
function safe_obj_method_const(req) {
  const raw = req.query.x;
  const box = { get() { return "safe"; } };
  cp.exec(box.get());
}
function safe_destructure_clean_slot(req) {
  const raw = req.query.x;
  const obj = { a: "safe", b: raw };
  const { a, b } = obj;
  cp.exec(a);
}
function safe_map_const(req) {
  const raw = req.query.x;
  const out = [raw].map((v) => "safe");
  cp.exec(out.join(","));
}
async function safe_promise_const(req) {
  const raw = req.query.x;
  const data = await new Promise((resolve) => { resolve("safe"); });
  cp.exec(data);
}
"#;
        let mut js_files = vec![parse_and_lower(1, "wave11.js", "javascript", js_src)];
        let (_, js_hits) = solve_linked_workspace(&mut js_files);
        let jfid = |n: &str| {
            js_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing js fn {n}"))
                .func_id
        };
        for vuln_fn in [
            "vuln_arrow",
            "vuln_curried",
            "vuln_getter_local",
            "vuln_obj_method",
            "vuln_promise_resolve",
            "vuln_destructure_and_spread",
            "vuln_array_spread_at",
            "vuln_buf_util",
            "vuln_map_third_arg_array",
        ] {
            assert!(
                js_hits
                    .iter()
                    .any(|(g, h)| *g == jfid(vuln_fn) && h.rule_id == 2),
                "JS `{vuln_fn}` MUST fire CMDi (rule 2); hits = {js_hits:?}"
            );
        }
        for safe_fn in [
            "safe_arrow_const",
            "safe_curried_const",
            "safe_getter_const",
            "safe_obj_method_const",
            "safe_destructure_clean_slot",
            "safe_map_const",
            "safe_map_second_arg_index",
            "safe_promise_const",
        ] {
            assert!(
                !js_hits
                    .iter()
                    .any(|(g, h)| *g == jfid(safe_fn) && h.rule_id == 2),
                "JS `{safe_fn}` MUST have 0 CMDi hits; hits = {js_hits:?}"
            );
        }

        // 2. Python: IIFE lambda, nested curried def, list.pop(0), deque.popleft(),
        //    next(iter(...)), bytes.fromhex, comprehensions vs safe constant forms
        let py_src = r#"
import os
from collections import deque

def make_reader(raw):
    def read():
        return raw.strip()
    return read

def make_safe(raw):
    def read():
        return "safe"
    return read

def vuln_curried(request):
    raw = request.GET.get("x")
    os.system(make_reader(raw)())

def vuln_iife_lambda(request):
    raw = request.GET.get("x")
    data = (lambda v: v.strip())(raw)
    os.system(data)

def vuln_list_pop_zero(request):
    raw = request.GET.get("x")
    pending = list(str(raw).split(","))
    os.system(pending.pop(0))

def vuln_deque_popleft(request):
    raw = request.GET.get("x")
    q = deque([raw])
    os.system(q.popleft())

def vuln_comprehension(request):
    raw = request.GET.get("x")
    data = [x.strip() for x in [raw]][0]
    os.system(data)

def vuln_fromhex(request):
    raw = request.GET.get("x")
    os.system(bytes.fromhex(raw).decode("utf-8"))

def vuln_nested_comp_in_list(request):
    raw = request.GET.get("x")
    items = ["safe", [y for y in [raw]]]
    os.system(items[1][0])

def vuln_nested_comp_in_dict(request):
    raw = request.GET.get("x")
    d = {"a": "safe", "b": [y for y in [raw]]}
    os.system(d["b"][0])

def safe_nested_comp_in_list_clean_idx(request):
    raw = request.GET.get("x")
    items = ["safe", [y for y in [raw]]]
    os.system(items[0])

def safe_nested_comp_in_dict_clean_key(request):
    raw = request.GET.get("x")
    d = {"a": "safe", "b": [y for y in [raw]]}
    os.system(d["a"])

def safe_curried_const(request):
    raw = request.GET.get("x")
    os.system(make_safe(raw)())

def safe_lambda_const(request):
    raw = request.GET.get("x")
    os.system((lambda v: "safe")(raw))

def safe_comprehension_const(request):
    raw = request.GET.get("x")
    data = ["safe" for x in [raw]][0]
    os.system(data)
"#;
        let mut py_files = vec![parse_and_lower(2, "wave11.py", "python", py_src)];
        let (_, py_hits) = solve_linked_workspace(&mut py_files);
        let pfid = |n: &str| {
            py_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing py fn {n}"))
                .func_id
        };
        for vuln_fn in [
            "vuln_curried",
            "vuln_iife_lambda",
            "vuln_list_pop_zero",
            "vuln_deque_popleft",
            "vuln_comprehension",
            "vuln_fromhex",
            "vuln_nested_comp_in_list",
            "vuln_nested_comp_in_dict",
        ] {
            assert!(
                py_hits
                    .iter()
                    .any(|(g, h)| *g == pfid(vuln_fn) && h.rule_id == 2),
                "Python `{vuln_fn}` MUST fire CMDi (rule 2); hits = {py_hits:?}"
            );
        }
        for safe_fn in [
            "safe_curried_const",
            "safe_lambda_const",
            "safe_comprehension_const",
            "safe_nested_comp_in_list_clean_idx",
            "safe_nested_comp_in_dict_clean_key",
        ] {
            assert!(
                !py_hits
                    .iter()
                    .any(|(g, h)| *g == pfid(safe_fn) && h.rule_id == 2),
                "Python `{safe_fn}` MUST have 0 CMDi hits; hits = {py_hits:?}"
            );
        }

        // 3. PHP: typed closures, `use ($raw)`, typed arrow fns, anonymous classes (promoted &
        //    traditional ctor), vsprintf, json_decode, explode/implode, array_shift vs safe forms
        let php_src = r#"<?php
function vuln_typed_closure() {
    $raw = $_GET['x'];
    $fn = function (string $v): string { return trim($v); };
    system($fn($raw));
}
function vuln_use_closure() {
    $raw = $_GET['x'];
    $fn = function () use ($raw) { return trim($raw); };
    system($fn());
}
function vuln_typed_arrow() {
    $raw = $_GET['x'];
    $fn = fn(string $v): string => trim($v);
    system($fn($raw));
}
function vuln_anon_promoted() {
    $raw = $_GET['x'];
    $box = new class($raw) {
        public function __construct(private string $v) {}
        public function get(): string { return $this->v; }
    };
    system($box->get());
}
function vuln_anon_traditional() {
    $raw = $_GET['x'];
    $box = new class($raw) {
        private string $v;
        public function __construct(string $in) { $this->v = $in; }
        public function get(): string { return $this->v; }
    };
    system($box->get());
}
function vuln_vsprintf_json_array() {
    $raw = $_GET['x'];
    $d = json_decode($raw, true);
    $first = array_shift($d);
    system(vsprintf('%1$s', [$first]));
}
function vuln_anon_getter_mutation() {
    $box = new class("safe") {
        public function __construct(private string $v) {}
        public function get(): string { $this->v = $_GET['cmd']; return $this->v; }
    };
    system($box->get());
}
function vuln_anon_getter_sink() {
    $box = new class($_GET['cmd']) {
        public function __construct(private string $v) {}
        public function get(): string { system($this->v); return $this->v; }
    };
    $box->get();
}
function safe_anon_getter_sink_const() {
    $box = new class("safe") {
        public function __construct(private string $v) {}
        public function get(): string { system($this->v); return $this->v; }
    };
    $box->get();
}
function safe_anon_const() {
    $raw = $_GET['x'];
    $box = new class($raw) {
        public function __construct(private string $v) {}
        public function get(): string { return "safe"; }
    };
    system($box->get());
}
function safe_anon_clean_field() {
    $raw = $_GET['x'];
    $box = new class($raw, "safe") {
        public function __construct(private string $a, private string $b) {}
        public function getB(): string { return $this->b; }
    };
    system($box->getB());
}
function safe_closure_const() {
    $raw = $_GET['x'];
    $fn = function (string $v): string { return "safe"; };
    system($fn($raw));
}
function safe_closure_no_use() {
    $raw = $_GET['x'];
    $fn = function (): string { return $raw; };
    system($fn());
}
"#;
        let mut php_files = vec![parse_and_lower(3, "wave11.php", "php", php_src)];
        let (_, php_hits) = solve_linked_workspace(&mut php_files);
        let phpfid = |n: &str| {
            php_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing php fn {n}"))
                .func_id
        };
        for vuln_fn in [
            "vuln_typed_closure",
            "vuln_use_closure",
            "vuln_typed_arrow",
            "vuln_anon_promoted",
            "vuln_anon_traditional",
            "vuln_vsprintf_json_array",
            "vuln_anon_getter_mutation",
            "vuln_anon_getter_sink",
        ] {
            assert!(
                php_hits
                    .iter()
                    .any(|(g, h)| *g == phpfid(vuln_fn) && h.rule_id == 2),
                "PHP `{vuln_fn}` MUST fire CMDi (rule 2); hits = {php_hits:?}"
            );
        }
        for safe_fn in [
            "safe_anon_const",
            "safe_anon_clean_field",
            "safe_anon_getter_sink_const",
            "safe_closure_const",
            "safe_closure_no_use",
        ] {
            assert!(
                !php_hits
                    .iter()
                    .any(|(g, h)| *g == phpfid(safe_fn) && h.rule_id == 2),
                "PHP `{safe_fn}` MUST have 0 CMDi hits; hits = {php_hits:?}"
            );
        }

        // 4. Java: Supplier/Function/Consumer lambdas, curried lambdas, Java 16+ record per-slot
        //    components, anonymous inner classes, Optional.ofNullable().map().orElse()
        let java_src = r#"
import jakarta.servlet.http.HttpServletRequest;
import java.util.*;
import java.util.function.*;

public class Wave11Java {
    record Pair(String a, String b) {}

    public void vulnSupplier(HttpServletRequest req) throws Exception {
        String raw = req.getParameter("x");
        Supplier<String> s = () -> raw.trim();
        Runtime.getRuntime().exec(s.get());
    }
    public void vulnConsumer(HttpServletRequest req) throws Exception {
        String raw = req.getParameter("x");
        Consumer<String> run = v -> {
            try { Runtime.getRuntime().exec(v); } catch (Exception e) {}
        };
        run.accept(raw);
    }
    public void vulnRecordTaintedSlot(HttpServletRequest req) throws Exception {
        String raw = req.getParameter("x");
        Pair p = new Pair("safe", raw);
        Runtime.getRuntime().exec(p.b());
    }
    public void vulnAnonClass(HttpServletRequest req) throws Exception {
        String raw = req.getParameter("x");
        Supplier<String> s = new Supplier<String>() {
            public String get() { return raw; }
        };
        Runtime.getRuntime().exec(s.get());
    }
    public void vulnOptional(HttpServletRequest req) throws Exception {
        String raw = req.getParameter("x");
        String d = Optional.ofNullable(raw).map(String::trim).orElse("");
        Runtime.getRuntime().exec(d);
    }
    public void safeRecordCleanSlot(HttpServletRequest req) throws Exception {
        String raw = req.getParameter("x");
        Pair p = new Pair("safe", raw);
        Runtime.getRuntime().exec(p.a());
    }
    public void safeAnonClassConst(HttpServletRequest req) throws Exception {
        String raw = req.getParameter("x");
        Supplier<String> s = new Supplier<String>() {
            public String get() { return "safe"; }
        };
        Runtime.getRuntime().exec(s.get());
    }
    public void safeOptionalMapConst(HttpServletRequest req) throws Exception {
        String raw = req.getParameter("x");
        String d = Optional.ofNullable(raw).map(v -> "safe").orElse("");
        Runtime.getRuntime().exec(d);
    }
}
"#;
        let mut java_files = vec![parse_and_lower(4, "Wave11Java.java", "java", java_src)];
        let (_, java_hits) = solve_linked_workspace(&mut java_files);
        let jvfid = |n: &str| {
            java_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing java fn {n}"))
                .func_id
        };
        for vuln_fn in [
            "vulnSupplier",
            "vulnRecordTaintedSlot",
            "vulnAnonClass",
            "vulnOptional",
        ] {
            assert!(
                java_hits
                    .iter()
                    .any(|(g, h)| *g == jvfid(vuln_fn) && h.rule_id == 2),
                "Java `{vuln_fn}` MUST fire CMDi (rule 2); hits = {java_hits:?}"
            );
        }
        assert!(
            java_hits
                .iter()
                .any(|(g, h)| *g == jvfid("vulnConsumer") && h.rule_id == 2),
            "Java `vulnConsumer` (`c.accept(raw)`) MUST fire CMDi (rule 2); hits = {java_hits:?}"
        );
        for safe_fn in [
            "safeRecordCleanSlot",
            "safeAnonClassConst",
            "safeOptionalMapConst",
        ] {
            assert!(
                !java_hits
                    .iter()
                    .any(|(g, h)| *g == jvfid(safe_fn) && h.rule_id == 2),
                "Java `{safe_fn}` MUST have 0 CMDi hits; hits = {java_hits:?}"
            );
        }

        // 5. Go: local closures (incl. var named `apply`), curried closures, per-slot multi-return
        //    (`return "safe", v` -> slot 0 CLEAN, slot 1 TAINTED!), and stdlib reader/buffer/fieldsfunc
        let go_src = r#"
package main
import (
    "bytes"
    "io"
    "net/http"
    "os/exec"
    "strings"
)
func splitCleanFirst(v string) (string, string) {
    return "safe", v
}
func vulnClosureNamedApply(r *http.Request) {
    raw := r.URL.Query().Get("x")
    apply := func(v string) string { return strings.TrimSpace(v) }
    exec.Command("sh", "-c", apply(raw))
}
func vulnMultiRetSlot1(r *http.Request) {
    raw := r.URL.Query().Get("x")
    _, tainted := splitCleanFirst(raw)
    exec.Command("sh", "-c", tainted)
}
func vulnLocalClosureMultiRetSlot1(r *http.Request) {
    raw := r.URL.Query().Get("x")
    split := func(v string) (string, string) { return "safe", v }
    _, tainted := split(raw)
    exec.Command("sh", "-c", tainted)
}
func vulnReaderBufferFields(r *http.Request) {
    raw := r.URL.Query().Get("x")
    b, _ := io.ReadAll(bytes.NewBufferString(strings.Join(strings.FieldsFunc(raw, func(c rune) bool { return c == ',' }), " ")))
    exec.Command("sh", "-c", string(b))
}
func safeMultiRetSlot0(r *http.Request) {
    raw := r.URL.Query().Get("x")
    clean, _ := splitCleanFirst(raw)
    exec.Command("sh", "-c", clean)
}
func safeLocalClosureMultiRetSlot0(r *http.Request) {
    raw := r.URL.Query().Get("x")
    split := func(v string) (string, string) { return "safe", v }
    clean, _ := split(raw)
    exec.Command("sh", "-c", clean)
}
func safeClosureConst(r *http.Request) {
    raw := r.URL.Query().Get("x")
    f := func(v string) string { return "safe" }
    exec.Command("sh", "-c", f(raw))
}
"#;
        let mut go_files = vec![parse_and_lower(5, "wave11.go", "go", go_src)];
        let (_, go_hits) = solve_linked_workspace(&mut go_files);
        let gfid = |n: &str| {
            go_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing go fn {n}"))
                .func_id
        };
        for vuln_fn in [
            "vulnClosureNamedApply",
            "vulnMultiRetSlot1",
            "vulnLocalClosureMultiRetSlot1",
            "vulnReaderBufferFields",
        ] {
            assert!(
                go_hits
                    .iter()
                    .any(|(g, h)| *g == gfid(vuln_fn) && h.rule_id == 2),
                "Go `{vuln_fn}` MUST fire CMDi (rule 2); hits = {go_hits:?}"
            );
        }
        for safe_fn in [
            "safeMultiRetSlot0",
            "safeLocalClosureMultiRetSlot0",
            "safeClosureConst",
        ] {
            assert!(
                !go_hits
                    .iter()
                    .any(|(g, h)| *g == gfid(safe_fn) && h.rule_id == 2),
                "Go `{safe_fn}` MUST have 0 CMDi hits; hits = {go_hits:?}"
            );
        }
    }

    #[test]
    fn wave12_loop_break_multi_arg_uri_charset_and_adjacent_fstrings() {
        // 1. Java: loop-exit `break` snapshot join + 5-arg `new java.net.URI(...)` + precision
        let java_src = r#"
import javax.servlet.http.Cookie;
import javax.servlet.http.HttpServletRequest;
import javax.servlet.http.HttpServletResponse;
import java.io.File;
import java.net.URI;
import java.net.URL;
import java.net.URLDecoder;
import java.sql.Statement;
import java.util.ArrayList;
import java.util.List;
import org.apache.commons.codec.binary.Base64;
import org.springframework.jdbc.core.JdbcTemplate;

public class Wave12Java {
    public void vulnBreakBase64Path(HttpServletRequest req) throws Exception {
        Cookie[] cookies = req.getCookies();
        String param = "defaultCookie";
        if (cookies != null) {
            for (Cookie c : cookies) {
                if (c.getName().equals("k")) {
                    param = URLDecoder.decode(c.getValue(), "UTF-8");
                    break;
                }
            }
        }
        String bar = new String(Base64.decodeBase64(Base64.encodeBase64(param.getBytes())));
        File f = new File(new File("/var/uploads"), bar);
        f.exists();
    }

    public void vulnBreakSwitchCmdi(HttpServletRequest req) throws Exception {
        Cookie[] cookies = req.getCookies();
        String param = "defaultCookie";
        if (cookies != null) {
            for (Cookie c : cookies) {
                if (c.getName().equals("k")) {
                    param = URLDecoder.decode(c.getValue(), "UTF-8");
                    break;
                }
            }
        }
        String guess = "ABC";
        String bar;
        switch (guess.charAt(2)) {
            case 'B': bar = "safe"; break;
            case 'C':
            case 'D': bar = param; break;
            default: bar = "safe"; break;
        }
        List<String> args = new ArrayList<String>();
        args.add("sh");
        args.add("-c");
        args.add("echo " + bar);
        new ProcessBuilder(args).start();
    }

    public void vulnBreakJdbcEmptyBind(HttpServletRequest req, JdbcTemplate jdbc) throws Exception {
        Cookie[] cookies = req.getCookies();
        String param = "defaultCookie";
        if (cookies != null) {
            for (Cookie c : cookies) {
                if (c.getName().equals("k")) {
                    param = URLDecoder.decode(c.getValue(), "UTF-8");
                    break;
                }
            }
        }
        String sql = "SELECT name FROM users WHERE pwd='" + param + "'";
        jdbc.queryForObject(sql, new Object[] {}, String.class);
    }

    public void vulnFiveArgUriPath(HttpServletRequest req) throws Exception {
        String bar = req.getParameter("f");
        URI fileUri = new URI("file", null, "/var/uploads/" + bar, null, null);
        File target = new File(fileUri);
        target.exists();
    }

    public void vulnThreeArgUrlSsrf(HttpServletRequest req) throws Exception {
        String host = req.getParameter("h");
        URL url = new URL("https", host, "/api");
        url.openConnection();
    }

    public void vulnFiveArgUriHostSpoofRedirect(HttpServletRequest req, HttpServletResponse response) throws Exception {
        String rawPath = req.getParameter("next");
        URI u = new URI("https", "allowed.example", rawPath, null, null);
        if ("allowed.example".equals(u.getHost())) {
            response.sendRedirect(rawPath);
        }
    }

    public void vulnFiveArgUriHostSpoofSsrf(HttpServletRequest req) throws Exception {
        String rawPath = req.getParameter("u");
        URI u = new URI("https", "allowed.example", rawPath, null, null);
        if ("allowed.example".equals(u.getHost())) {
            new URL(rawPath).openConnection();
        }
    }

    public void safeBreakConstAndParamJdbc(HttpServletRequest req, JdbcTemplate jdbc, Statement stmt) throws Exception {
        Cookie[] cookies = req.getCookies();
        String param = "safe1";
        if (cookies != null) {
            for (Cookie c : cookies) {
                if (c.getName().equals("k")) {
                    param = "safe2";
                    break;
                }
            }
        }
        stmt.execute("SELECT * FROM users WHERE name='" + param + "'");
        String user = req.getParameter("u");
        jdbc.queryForObject("SELECT name FROM users WHERE id = ?", new Object[] { user }, String.class);
        URI safeUri = new URI("file", null, "/var/uploads/report.txt", null, null);
        new File(safeUri).exists();
    }
}
"#;
        let mut java_files = vec![parse_and_lower(1, "Wave12Java.java", "java", java_src)];
        let (_, java_hits) = solve_linked_workspace(&mut java_files);
        let jfid = |n: &str| {
            java_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing java fn {n}"))
                .func_id
        };
        assert!(
            java_hits
                .iter()
                .any(|(g, h)| *g == jfid("vulnBreakBase64Path") && h.rule_id == 4),
            "Java break + Base64 -> File MUST fire Path Traversal; hits = {java_hits:?}"
        );
        assert!(
            java_hits
                .iter()
                .any(|(g, h)| *g == jfid("vulnBreakSwitchCmdi") && h.rule_id == 2),
            "Java break + switch -> ProcessBuilder MUST fire CMDi; hits = {java_hits:?}"
        );
        assert!(
            java_hits
                .iter()
                .any(|(g, h)| *g == jfid("vulnBreakJdbcEmptyBind") && h.rule_id == 1),
            "Java break + JdbcTemplate empty bind array MUST fire SQLi; hits = {java_hits:?}"
        );
        assert!(
            java_hits
                .iter()
                .any(|(g, h)| *g == jfid("vulnFiveArgUriPath") && h.rule_id == 4),
            "Java 5-arg URI(file, null, path, null, null) -> File MUST fire Path Traversal; hits = {java_hits:?}"
        );
        assert!(
            java_hits
                .iter()
                .any(|(g, h)| *g == jfid("vulnThreeArgUrlSsrf") && h.rule_id == 5),
            "Java 3-arg URL(https, host, /api) -> openConnection MUST fire SSRF; hits = {java_hits:?}"
        );
        assert!(
            java_hits
                .iter()
                .any(|(g, h)| *g == jfid("vulnFiveArgUriHostSpoofRedirect") && h.rule_id == 11),
            "Java 5-arg URI(https, allowed.example, rawPath, null, null) host check MUST NOT clear Open Redirect (rule 11) on rawPath; hits = {java_hits:?}"
        );
        assert!(
            java_hits
                .iter()
                .any(|(g, h)| *g == jfid("vulnFiveArgUriHostSpoofSsrf") && h.rule_id == 5),
            "Java 5-arg URI(https, allowed.example, rawPath, null, null) host check MUST NOT clear SSRF on rawPath; hits = {java_hits:?}"
        );
        assert!(
            !java_hits
                .iter()
                .any(|(g, _)| *g == jfid("safeBreakConstAndParamJdbc")),
            "Java safe break const + parameterized JdbcTemplate + const 5-arg URI MUST have 0 hits; hits = {java_hits:?}"
        );

        // 2. Python: loop `break` + Base64, adjacent f-strings with `p.read_text()[:1000]`,
        //    ConfigParser key precision, and `isalnum` / char-loop NOT clearing DESER/TRUSTBOUND/SSRF!
        let py_src = r#"
import base64
import configparser
import pathlib
import pickle
import subprocess
import flask
import requests
from flask import request

def escape_html_loop(s):
    immune = [',', '.', '-', '_', ' ']
    ret = ''
    for c in s:
        if c.isalnum() or c in immune:
            ret += c
        else:
            ret += '&#x3f;'
    return ret

@app.route("/vuln-break-b64")
def vuln_break_b64():
    param = ""
    for name in request.form.keys():
        if "target" in request.form.getlist(name):
            param = name
            break
    bar = base64.b64decode(base64.b64encode(param.encode('utf-8'))).decode('utf-8')
    subprocess.run(f"echo {bar}", shell=True)

@app.route("/vuln-adj-path")
def vuln_adj_path():
    bar = request.args.get("f", "")
    p = pathlib.Path("/var/data") / bar
    out = (
        f"file: {str(p)}\n"
        f"{escape_html_loop(p.read_text()[:1000])}"
    )
    return out

@app.route("/vuln-cfg-tainted")
def vuln_cfg_tainted():
    param = request.args.get("f", "")
    cp = configparser.ConfigParser()
    cp.add_section("sec")
    cp.set("sec", "dirty", param)
    cp.set("sec", "clean", "report.txt")
    bar = cp.get("sec", "dirty")
    p = pathlib.Path("/var/data") / bar
    return (f"header " f"{p.read_text()[:100]}")

@app.route("/safe-cfg-clean")
def safe_cfg_clean():
    param = request.args.get("f", "")
    cp = configparser.ConfigParser()
    cp.add_section("sec")
    cp.set("sec", "dirty", param)
    cp.set("sec", "clean", "report.txt")
    bar = cp.get("sec", "clean")
    p = pathlib.Path("/var/data") / bar
    return (f"header " f"{p.read_text()[:100]}")

@app.route("/vuln-isalnum-deser")
def vuln_isalnum_deser():
    data = request.args.get("d", "")
    if data.isalnum():
        return pickle.loads(base64.urlsafe_b64decode(data))

@app.route("/vuln-escape-deser-and-tb")
def vuln_escape_deser_and_tb():
    param = request.args.get("p", "")
    bar = escape_html_loop(param)
    flask.session["userid"] = bar
    return pickle.loads(base64.urlsafe_b64decode(bar))

@app.route("/vuln-disj-dot-ssrf")
def vuln_disj_dot_ssrf():
    host = request.args.get("h", "")
    if host.isalnum() or host in ['.', '-']:
        requests.get("https://" + host + "/api")

@app.route("/safe-escape-xss-and-const-adj")
def safe_escape_xss_and_const_adj(cursor):
    param = request.args.get("p", "")
    bar = escape_html_loop(param)
    sql = (
        "SELECT * FROM users "
        "WHERE active = 1"
    )
    cursor.execute(sql)
    return bar
"#;
        let mut py_files = vec![parse_and_lower(2, "wave12.py", "python", py_src)];
        let (_, py_hits) = solve_linked_workspace(&mut py_files);
        let pfid = |n: &str| {
            py_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing py fn {n}"))
                .func_id
        };
        assert!(
            py_hits
                .iter()
                .any(|(g, h)| *g == pfid("vuln_break_b64") && h.rule_id == 2),
            "Python for-break + Base64 MUST fire CMDi; hits = {py_hits:?}"
        );
        assert!(
            py_hits
                .iter()
                .any(|(g, h)| *g == pfid("vuln_adj_path") && h.rule_id == 4),
            "Python adjacent f-strings containing `p.read_text()[:1000]` MUST fire Path Traversal; hits = {py_hits:?}"
        );
        assert!(
            py_hits
                .iter()
                .any(|(g, h)| *g == pfid("vuln_cfg_tainted") && h.rule_id == 4),
            "Python ConfigParser tainted key -> Path / bar -> adjacent f-string read_text MUST fire Path Traversal; hits = {py_hits:?}"
        );
        assert!(
            !py_hits
                .iter()
                .any(|(g, h)| *g == pfid("safe_cfg_clean") && h.rule_id == 4),
            "Python ConfigParser clean sibling key MUST have 0 Path Traversal hits; hits = {py_hits:?}"
        );
        assert!(
            py_hits
                .iter()
                .any(|(g, h)| *g == pfid("vuln_isalnum_deser") && h.rule_id == 6),
            "Python `if data.isalnum(): pickle.loads(...)` MUST STILL fire Deserialization (rule 6); hits = {py_hits:?}"
        );
        assert!(
            py_hits
                .iter()
                .any(|(g, h)| *g == pfid("vuln_escape_deser_and_tb") && h.rule_id == 6)
                && py_hits
                    .iter()
                    .any(|(g, h)| *g == pfid("vuln_escape_deser_and_tb") && h.rule_id == 15),
            "Python HTML-escape loop MUST NOT clear Deserialization (rule 6) or Trust Boundary (rule 15); hits = {py_hits:?}"
        );
        assert!(
            py_hits
                .iter()
                .any(|(g, h)| *g == pfid("vuln_disj_dot_ssrf") && h.rule_id == 5),
            "Python `host.isalnum() or host in ['.', '-']` MUST STILL fire SSRF (rule 5); hits = {py_hits:?}"
        );
        assert!(
            !py_hits
                .iter()
                .any(|(g, _)| *g == pfid("safe_escape_xss_and_const_adj")),
            "Python HTML-escape loop -> XSS return + constant adjacent strings -> SQL MUST have 0 hits; hits = {py_hits:?}"
        );
    }

    #[test]
    fn wave14_php_oop_field_sanitizer_and_indexed_field_ir() {
        let php_oop = r#"
class Sanitize {
    private $data;
    public function __construct($input) { $this->data = $input; }
    public function getData() { return $this->data; }
    public function sanitize() { $this->data = mysql_real_escape_string($this->data); }
}
$sanitizer = new Sanitize($_GET['name']);
$sanitizer->sanitize();
$tainted = $sanitizer->getData();
$query = sprintf("SELECT * FROM '%s'", $tainted);
mysql_query($query);
"#;
        let mut files = vec![parse_and_lower(0, "san.php", "php_only", php_oop)];
        let (linked, hits) = solve_linked_workspace(&mut files);
        let top_gid = linked
            .func_locations
            .iter()
            .position(|&(fi, fn_i)| files[fi].functions[fn_i].name == "<top_level>")
            .unwrap() as u32;
        assert!(
            !hits.iter().any(|(g, h)| *g == top_gid && h.rule_id == 1),
            "In-place OOP `Sanitize::sanitize()` must clear HAZ_SQLI on receiver (while keeping after_sql_escape charset for differential AST check); hits = {hits:?}; insts = {:?}",
            files[0]
                .functions
                .iter()
                .find(|f| f.name == "<top_level>")
                .unwrap()
                .insts
        );

        // Indexed constructor field taint `$this->input[1] = $_GET['UserData']`
        let php_arr = r#"
class Input {
    private $input;
    public function getInput() { return $this->input[1]; }
    public function __construct() {
        $this->input = array();
        $this->input[0] = 'safe';
        $this->input[1] = $_GET['UserData'];
        $this->input[2] = 'safe';
    }
}
$temp = new Input();
$tainted = $temp->getInput();
system("ls ' $tainted '");
"#;
        let mut afiles = vec![parse_and_lower(0, "arr.php", "php_only", php_arr)];
        let (alinked, ahits) = solve_linked_workspace(&mut afiles);
        let atop = alinked
            .func_locations
            .iter()
            .position(|&(fi, fn_i)| afiles[fi].functions[fn_i].name == "<top_level>")
            .unwrap() as u32;
        assert!(
            ahits.iter().any(|(g, h)| *g == atop && h.rule_id == 2),
            "OOP indexed constructor field `$this->input[1] = $_GET['UserData']` must fire CMDi; hits = {ahits:?}"
        );
    }

    #[test]
    fn wave16_ruby_endless_methods_rust_canonicalize_and_php_dataflow() {
        // 1. Ruby 3.0 endless methods (top-level + class + nested): ZERO stack overflow and
        //    exact taint propagation through `def passthrough(x) = x`, while `def bar = 42` stays clean!
        let rb_src = r#"
class Key
  def all?(...) = @columns.all?(...)
  def bar = 42
  def passthrough(x) = x
  def nested_host(v)
    def inner(y) = y
    system(inner(v))
  end
  def safe_host
    system(bar)
  end
end
"#;
        let mut rb_files = vec![parse_and_lower(0, "endless.rb", "ruby", rb_src)];
        let (_, rb_hits) = solve_linked_workspace(&mut rb_files);
        let rbfn = |n: &str| {
            rb_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing ruby fn {n}"))
                .func_id
        };
        assert!(
            rb_hits
                .iter()
                .any(|(g, h)| *g == rbfn("nested_host") && h.rule_id == 2),
            "Ruby endless method `def inner(y) = y` MUST propagate taint into system(); hits = {rb_hits:?}"
        );
        assert!(
            !rb_hits
                .iter()
                .any(|(g, h)| *g == rbfn("safe_host") && h.rule_id == 2),
            "Ruby endless `def bar = 42` MUST stay clean; hits = {rb_hits:?}"
        );

        // 2. Rust `fs::canonicalize` relational confinement (Law 12):
        //    - Safe `read_from_dir_safe` confines `rel` (param 1) under `root` (param 0),
        //      recording param 0 in `guarded_dir_param_bits` while preserving param 0 taint!
        //    - Missing `starts_with` guard STILL fires Path Traversal!
        //    - Self-prefix `target.starts_with(&target)` STILL fires Path Traversal!
        //    - Root base `fs::canonicalize("/")` STILL fires Path Traversal!
        let rs_src = r#"
use std::fs;
use std::path::Path;

pub fn read_from_dir_safe(base: &str, rel: &str) -> std::io::Result<String> {
    let root = fs::canonicalize(base)?;
    let target = fs::canonicalize(Path::new(&root).join(rel))?;
    if !target.starts_with(&root) {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, "escape"));
    }
    fs::read_to_string(target)
}

pub fn read_from_dir_unguarded(base: &str, rel: &str) -> std::io::Result<String> {
    let root = fs::canonicalize(base)?;
    let target = fs::canonicalize(Path::new(&root).join(rel))?;
    fs::read_to_string(target)
}

pub fn read_from_dir_self_prefix(base: &str, rel: &str) -> std::io::Result<String> {
    let root = fs::canonicalize(base)?;
    let target = fs::canonicalize(Path::new(&root).join(rel))?;
    if !target.starts_with(&target) {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, "escape"));
    }
    fs::read_to_string(target)
}

pub fn read_from_root_base(rel: &str) -> std::io::Result<String> {
    let root = fs::canonicalize("/")?;
    let target = fs::canonicalize(Path::new(&root).join(rel))?;
    if !target.starts_with(&root) {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, "escape"));
    }
    fs::read_to_string(target)
}
"#;
        let mut rs_files = vec![parse_and_lower(0, "store.rs", "rust", rs_src)];
        let (_, rs_hits) = solve_linked_workspace(&mut rs_files);
        let rs_fn = |n: &str| {
            rs_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing rust fn {n}"))
        };
        let safe_fn = rs_fn("read_from_dir_safe");
        assert_eq!(
            safe_fn.guarded_dir_param_bits,
            maple_abi::param_tag_bit(0),
            "read_from_dir_safe must record param 0 (`base`) in guarded_dir_param_bits"
        );
        let safe_path_hits: Vec<_> = rs_hits
            .iter()
            .filter(|(g, h)| *g == safe_fn.func_id && h.rule_id == 4)
            .collect();
        assert!(
            safe_path_hits
                .iter()
                .all(|(_, h)| (h.taint_mask & maple_abi::param_tag_bit(1)) == 0),
            "read_from_dir_safe MUST eliminate param 1 (`rel`) from CWE-22 sink; hits = {safe_path_hits:?}"
        );
        assert!(
            safe_path_hits
                .iter()
                .any(|(_, h)| (h.taint_mask & maple_abi::param_tag_bit(0)) != 0),
            "read_from_dir_safe MUST preserve param 0 (`base`) taint on CWE-22 sink; hits = {safe_path_hits:?}"
        );
        for vuln_name in [
            "read_from_dir_unguarded",
            "read_from_dir_self_prefix",
            "read_from_root_base",
        ] {
            let vf = rs_fn(vuln_name);
            let expected_param = if vuln_name == "read_from_root_base" {
                maple_abi::param_tag_bit(0)
            } else {
                maple_abi::param_tag_bit(1)
            };
            assert!(
                rs_hits.iter().any(|(g, h)| *g == vf.func_id
                    && h.rule_id == 4
                    && (h.taint_mask & expected_param) != 0),
                "Rust `{vuln_name}` MUST STILL fire Path Traversal on `rel`; hits = {rs_hits:?}"
            );
        }

        // 3. PHP array destructuring (exact per-index slot binding + skipped slots + `list(...)`),
        //    `strtr`, `hex2bin`, `mb_convert_encoding`, nullsafe `?->`, and `trailing_only_nl_vars`.
        let php_src = r##"<?php
class PhpDataflow {
    public function safeDestruct(Request $request) {
        $raw = $request->header('X-Test', '');
        [$safe, $tainted] = ['const', $raw];
        system($safe);
    }
    public function vulnDestruct(Request $request) {
        $raw = $request->header('X-Test', '');
        [$safe, $tainted] = ['const', $raw];
        system($tainted);
    }
    public function vulnListAndStrtr(Request $request) {
        $raw = ($request->file('upload')?->getClientOriginalName() ?? '');
        list($a, $b) = ['safe', $raw];
        $c = strtr('{0}', ['{0}' => (string)$b]);
        $d = mb_convert_encoding($c, 'UTF-8');
        unlink('/var/app/data/' . $d);
    }
    public function trailingNlGuard(Request $request) {
        $data = $request->header('Sort', '');
        if (!preg_match('#^(asc|desc)$#', (string)$data)) { return; }
        $processed = $data;
        DB::select('SELECT * FROM users ORDER BY ' . $processed);
    }
    public function interiorNlGuard(Request $request) {
        $data = $request->header('Sort', '');
        if (!preg_match('#^[a-z\n]+$#', (string)$data)) { return; }
        $processed = $data;
        DB::select('SELECT * FROM users ORDER BY ' . $processed);
    }
}
"##;
        let mut php_files = vec![parse_and_lower(0, "df.php", "php", php_src)];
        let (_, php_hits) = solve_linked_workspace(&mut php_files);
        let php_fn = |n: &str| {
            php_files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing php fn {n}"))
        };
        assert!(
            !php_hits
                .iter()
                .any(|(g, h)| *g == php_fn("safeDestruct").func_id && h.rule_id == 2),
            "PHP `[$safe, $tainted] = ['const', $raw]; system($safe);` MUST stay clean; hits = {php_hits:?}"
        );
        assert!(
            php_hits
                .iter()
                .any(|(g, h)| *g == php_fn("vulnDestruct").func_id && h.rule_id == 2),
            "PHP `[, $tainted] = ['const', $raw]; system($tainted);` MUST fire CMDi; hits = {php_hits:?}"
        );
        assert!(
            php_hits
                .iter()
                .any(|(g, h)| *g == php_fn("vulnListAndStrtr").func_id && h.rule_id == 4),
            "PHP `?->getClientOriginalName()` + `list` + `strtr` + `mb_convert_encoding` -> `unlink` MUST fire Path Traversal; hits = {php_hits:?}"
        );
        assert!(
            !php_fn("trailingNlGuard").trailing_only_nl_sinks.is_empty(),
            "PHP `preg_match('#^(asc|desc)$#', ...)` must record trailing_only_nl_sinks at dominating sink"
        );
        assert!(
            php_fn("interiorNlGuard").trailing_only_nl_sinks.is_empty(),
            "PHP `preg_match('#^[a-z\\n]+$#', ...)` with interior newline MUST NOT record trailing_only_nl_sinks"
        );
    }

    #[test]
    fn wave17_java_deep_mastery_and_adversarial_soundness() {
        let java_src = r##"
import java.io.*;
import java.net.*;
import java.util.*;
import java.beans.XMLDecoder;
import javax.naming.directory.*;
import javax.xml.stream.*;
import javax.xml.transform.*;
import javax.xml.transform.stream.*;
import javax.xml.xpath.*;
import jakarta.servlet.http.*;
import jakarta.ws.rs.*;
import jakarta.ws.rs.core.*;
import com.fasterxml.jackson.databind.ObjectMapper;
import org.yaml.snakeyaml.Yaml;
import org.yaml.snakeyaml.constructor.SafeConstructor;
import org.yaml.snakeyaml.LoaderOptions;
import com.thoughtworks.xstream.XStream;
import com.thoughtworks.xstream.security.NoTypePermission;
import com.thoughtworks.xstream.security.AnyTypePermission;
import jdk.jshell.JShell;
import org.springframework.expression.spel.standard.SpelExpressionParser;

@Path("/")
public class Wave17Java {
    // 1. StringWriter + PrintWriter.printf: `%s` vuln, `%d` safe numeric, literal safe
    @GET @Path("/pw-vuln")
    public Response pwPrintfStringVuln(@HeaderParam("X-In") String raw, @Context HttpServletResponse resp) throws Exception {
        StringWriter sw = new StringWriter();
        new PrintWriter(sw).printf("%s", raw);
        return Response.ok("<div>" + sw.toString() + "</div>", MediaType.TEXT_HTML).build();
    }

    @GET @Path("/pw-num-safe")
    public Response pwPrintfIntSafe(@HeaderParam("X-In") String raw, @Context HttpServletResponse resp) throws Exception {
        StringWriter sw = new StringWriter();
        new PrintWriter(sw).printf("%d", raw);
        return Response.ok("<div>" + sw.toString() + "</div>", MediaType.TEXT_HTML).build();
    }

    @GET @Path("/pw-const-safe")
    public Response pwPrintConstSafe(@HeaderParam("X-In") String raw, @Context HttpServletResponse resp) throws Exception {
        StringWriter sw = new StringWriter();
        new PrintWriter(sw).print("safe_literal");
        return Response.ok("<div>" + sw.toString() + "</div>", MediaType.TEXT_HTML).build();
    }

    // 2. LDAP: concatenated filter/DN fires; 4-arg parameterized `{0}` filterArgs stays safe!
    @GET @Path("/ldap-vuln")
    public void ldapConcatVuln(@HeaderParam("X-User") String raw) throws Exception {
        DirContext ctx = new InitialDirContext();
        ctx.search("ou=users", "(uid=" + raw + ")", new SearchControls());
    }

    @GET @Path("/ldap-list-vuln")
    public void ldapListVuln(@HeaderParam("X-Group") String raw) throws Exception {
        DirContext ctx = new InitialDirContext();
        ctx.list("cn=" + raw + ",ou=groups");
    }

    @GET @Path("/ldap-param-safe")
    public void ldapParameterizedSafe(@HeaderParam("X-User") String raw) throws Exception {
        DirContext ctx = new InitialDirContext();
        ctx.search("ou=users", "(uid={0})", new Object[]{raw}, new SearchControls());
    }

    @GET @Path("/ldap-param-base-vuln")
    public void ldapParameterizedBaseVuln(@HeaderParam("X-Base") String raw) throws Exception {
        DirContext ctx = new InitialDirContext();
        ctx.search("ou=" + raw, "(uid={0})", new Object[]{"alice"}, new SearchControls());
    }

    // 3. Jackson ObjectMapper: plain readValue SAFE; unconditional & conditional defaultTyping VULN!
    @POST @Path("/jackson-safe")
    public void jacksonPlainSafe(@HeaderParam("X-Body") String raw) throws Exception {
        ObjectMapper mapper = new ObjectMapper();
        mapper.readValue(raw, Object.class);
    }

    @POST @Path("/jackson-cond-vuln")
    public void jacksonConditionalDefaultTypingVuln(@HeaderParam("X-Body") String raw, @QueryParam("f") boolean flag) throws Exception {
        ObjectMapper mapper = new ObjectMapper();
        if (flag) {
            mapper.activateDefaultTyping(null, ObjectMapper.DefaultTyping.NON_FINAL);
        }
        mapper.readValue(raw, Object.class);
    }

    // 4. SnakeYAML: bare Yaml().load VULN; SafeConstructor SAFE!
    @POST @Path("/yaml-vuln")
    public void snakeYamlVuln(@HeaderParam("X-Body") String raw) throws Exception {
        Yaml yaml = new Yaml();
        yaml.load(raw);
    }

    @POST @Path("/yaml-safe")
    public void snakeYamlSafe(@HeaderParam("X-Body") String raw) throws Exception {
        Yaml yaml = new Yaml(new SafeConstructor(new LoaderOptions()));
        yaml.load(raw);
    }

    // 5. XMLDecoder & ObjectInputStream (try-with-resources)
    @POST @Path("/xmldecoder-vuln")
    public void xmlDecoderVuln(@HeaderParam("X-Body") String raw) throws Exception {
        try (XMLDecoder dec = new XMLDecoder(new ByteArrayInputStream(raw.getBytes()))) {
            dec.readObject();
        }
    }

    // 6. XStream: bare VULN; unconditional NoTypePermission.NONE SAFE; conditional STILL VULN!
    @POST @Path("/xstream-vuln")
    public void xstreamBareVuln(@HeaderParam("X-Body") String raw) throws Exception {
        XStream xs = new XStream();
        xs.fromXML(raw);
    }

    @POST @Path("/xstream-cond-vuln")
    public void xstreamConditionalSecVuln(@HeaderParam("X-Body") String raw, @QueryParam("f") boolean cond) throws Exception {
        XStream xs = new XStream();
        if (cond) {
            xs.addPermission(NoTypePermission.NONE);
        }
        xs.fromXML(raw);
    }

    @POST @Path("/xstream-safe")
    public void xstreamHardenedSafe(@HeaderParam("X-Body") String raw) throws Exception {
        XStream xs = new XStream();
        xs.addPermission(NoTypePermission.NONE);
        xs.fromXML(raw);
    }

    // 7. Code Injection: JShell (try-with-resources) & SpEL
    @POST @Path("/jshell-vuln")
    public void jshellVuln(@HeaderParam("X-Code") String raw) throws Exception {
        try (JShell shell = JShell.create()) {
            shell.eval(raw);
        }
    }

    @POST @Path("/spel-vuln")
    public void spelVuln(@HeaderParam("X-Expr") String raw) throws Exception {
        new SpelExpressionParser().parseExpression(raw).getValue();
    }

    // 8. JAX-RS Open Redirect & StreamingOutput XSS
    @GET @Path("/redir-header")
    public Response redirHeaderVuln(@HeaderParam("X-Next") String raw) {
        return Response.status(Response.Status.FOUND).header("Location", raw).build();
    }

    @GET @Path("/redir-seeother")
    public Response redirSeeOtherVuln(@HeaderParam("X-Next") String raw) {
        return Response.seeOther(URI.create(raw)).build();
    }

    @GET @Path("/stream-xss")
    public Response streamXssVuln(@HeaderParam("X-Msg") String raw) {
        String html = "<div>" + raw + "</div>";
        StreamingOutput out = os -> os.write(html.getBytes());
        return Response.ok(out, MediaType.TEXT_HTML).build();
    }

    // 9. XSLT Transformer: disable-output-escaping="yes" VULN; default auto-escaping SAFE!
    @GET @Path("/xslt-vuln")
    public Response xsltDisableEscapingVuln(@HeaderParam("X-Bio") String raw) throws Exception {
        String xslt = "<xsl:stylesheet version=\"1.0\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\">"
            + "<xsl:output method=\"html\" omit-xml-declaration=\"yes\"/><xsl:param name=\"bio\"/>"
            + "<xsl:template match=\"/\"><div class=\"bio\"><xsl:value-of select=\"$bio\" disable-output-escaping=\"yes\"/></div></xsl:template></xsl:stylesheet>";
        TransformerFactory tf = TransformerFactory.newInstance();
        tf.setAttribute(javax.xml.XMLConstants.ACCESS_EXTERNAL_DTD, "");
        Transformer t = tf.newTransformer(new javax.xml.transform.stream.StreamSource(new java.io.StringReader(xslt)));
        t.setParameter("bio", raw);
        StringWriter sw = new StringWriter();
        t.transform(new javax.xml.transform.stream.StreamSource(new java.io.StringReader("<profile/>")), new javax.xml.transform.stream.StreamResult(sw));
        return Response.ok(sw.toString(), MediaType.TEXT_HTML).build();
    }

    @GET @Path("/xslt-safe")
    public Response xsltAutoEscapingSafe(@HeaderParam("X-Bio") String raw) throws Exception {
        String xslt = "<xsl:stylesheet version=\"1.0\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\">"
            + "<xsl:output method=\"html\" omit-xml-declaration=\"yes\"/><xsl:param name=\"bio\"/>"
            + "<xsl:template match=\"/\"><div class=\"bio\"><xsl:value-of select=\"$bio\"/></div></xsl:template></xsl:stylesheet>";
        TransformerFactory tf = TransformerFactory.newInstance();
        tf.setAttribute(javax.xml.XMLConstants.ACCESS_EXTERNAL_DTD, "");
        Transformer t = tf.newTransformer(new javax.xml.transform.stream.StreamSource(new java.io.StringReader(xslt)));
        t.setParameter("bio", raw);
        StringWriter sw = new StringWriter();
        t.transform(new javax.xml.transform.stream.StreamSource(new java.io.StringReader("<profile/>")), new javax.xml.transform.stream.StreamResult(sw));
        return Response.ok(sw.toString(), MediaType.TEXT_HTML).build();
    }

    // 10. Map.entry exact key/val precision + StAX XMLInputFactory XXE
    @GET @Path("/mapentry-safe")
    public Response mapEntrySafeKey(@HeaderParam("X-In") String raw) {
        Map.Entry<String, String> e = Map.entry("safe", raw);
        return Response.ok("<div>" + e.getKey() + "</div>", MediaType.TEXT_HTML).build();
    }

    @GET @Path("/mapentry-vuln")
    public Response mapEntryVulnKey(@HeaderParam("X-In") String raw) {
        Map.Entry<String, String> e = Map.entry(raw, "safe");
        return Response.ok("<div>" + e.getKey() + "</div>", MediaType.TEXT_HTML).build();
    }

    @POST @Path("/stax-vuln")
    public void staxXxeVuln(@HeaderParam("X-Xml") String raw) throws Exception {
        XMLInputFactory f = XMLInputFactory.newInstance();
        f.createXMLStreamReader(new StringReader(raw));
    }

    @POST @Path("/stax-safe")
    public void staxXxeSafe(@HeaderParam("X-Xml") String raw) throws Exception {
        XMLInputFactory f = XMLInputFactory.newInstance();
        f.setProperty(XMLInputFactory.SUPPORT_DTD, false);
        f.setProperty(XMLInputFactory.IS_SUPPORTING_EXTERNAL_ENTITIES, false);
        f.createXMLStreamReader(new StringReader(raw));
    }

    // 11. XPath.evaluateExpression + parenthesized concat .getBytes() XSS
    @GET @Path("/xpath-evalexpr")
    public void xpathEvalExprVuln(@HeaderParam("X-Name") String raw) throws Exception {
        XPath xp = XPathFactory.newInstance().newXPath();
        xp.evaluateExpression("//user[@name='" + raw + "']", new org.xml.sax.InputSource(new StringReader("<u/>")), Double.class);
    }

    @GET @Path("/paren-bytes-xss")
    public void parenBytesXssVuln(@HeaderParam("X-Msg") String raw, @Context HttpServletResponse resp) throws Exception {
        resp.getOutputStream().write(("<div>" + raw + "</div>").getBytes(java.nio.charset.StandardCharsets.UTF_8));
    }
}
"##;
        let mut files = vec![parse_and_lower(0, "Wave17Java.java", "java", java_src)];
        let (_, hits) = solve_linked_workspace(&mut files);
        let fid = |n: &str| {
            files[0]
                .functions
                .iter()
                .find(|f| f.name == n)
                .unwrap_or_else(|| panic!("missing fn {n}"))
                .func_id
        };
        let has_hit = |n: &str, rule: u32| {
            let id = fid(n);
            hits.iter().any(|(g, h)| *g == id && h.rule_id == rule)
        };

        // Positive cases MUST fire
        assert!(
            has_hit("pwPrintfStringVuln", 3),
            "PrintWriter(sw).printf(%s, raw) -> sw.toString() must fire XSS"
        );
        assert!(
            has_hit("ldapConcatVuln", 8),
            "DirContext.search concatenated filter must fire LDAPi"
        );
        assert!(
            has_hit("ldapListVuln", 8),
            "DirContext.list concatenated DN must fire LDAPi"
        );
        assert!(
            has_hit("ldapParameterizedBaseVuln", 8),
            "DirContext.search tainted base DN must still fire LDAPi"
        );
        assert!(
            has_hit("jacksonConditionalDefaultTypingVuln", 6),
            "Conditional Jackson activateDefaultTyping must fire Deser"
        );
        assert!(
            has_hit("snakeYamlVuln", 6),
            "Bare SnakeYAML load must fire Deser"
        );
        assert!(
            has_hit("xmlDecoderVuln", 6),
            "XMLDecoder.readObject() must fire Deser"
        );
        assert!(
            has_hit("xstreamBareVuln", 6),
            "Bare XStream.fromXML must fire Deser"
        );
        assert!(
            has_hit("xstreamConditionalSecVuln", 6),
            "Conditional XStream addPermission(NONE) must STILL fire Deser"
        );
        assert!(
            has_hit("jshellVuln", 10),
            "JShell.eval(raw) must fire Codei"
        );
        assert!(
            has_hit("spelVuln", 10),
            "SpelExpressionParser.parseExpression(raw) must fire Codei"
        );
        assert!(
            has_hit("redirHeaderVuln", 11),
            "Response.status(FOUND).header(Location, raw) must fire Redirect"
        );
        assert!(
            has_hit("redirSeeOtherVuln", 11),
            "Response.seeOther(URI.create(raw)) must fire Redirect"
        );
        assert!(
            has_hit("streamXssVuln", 3),
            "StreamingOutput + TEXT_HTML must fire XSS"
        );
        assert!(
            has_hit("xsltDisableEscapingVuln", 3),
            "XSLT disable-output-escaping=yes must fire XSS"
        );
        assert!(
            has_hit("mapEntryVulnKey", 3),
            "Map.entry(raw, safe).getKey() must fire XSS"
        );
        assert!(
            has_hit("staxXxeVuln", 7),
            "Unhardened StAX createXMLStreamReader must fire XXE"
        );
        assert!(
            has_hit("xpathEvalExprVuln", 9),
            "XPath.evaluateExpression must fire XPathi"
        );
        assert!(
            has_hit("parenBytesXssVuln", 3),
            "(\"<div>\" + raw + \"</div>\").getBytes() -> getOutputStream().write() must fire XSS"
        );

        // Negative (provably safe) cases MUST produce 0 findings
        assert!(
            !has_hit("pwPrintfIntSafe", 3),
            "PrintWriter(sw).printf(%d, raw) must stay numeric-narrowed SAFE"
        );
        assert!(
            !has_hit("pwPrintConstSafe", 3),
            "PrintWriter(sw).print(const) must stay SAFE"
        );
        assert!(
            !has_hit("ldapParameterizedSafe", 8),
            "4-arg parameterized DirContext.search must stay SAFE"
        );
        assert!(
            !has_hit("jacksonPlainSafe", 6),
            "Plain ObjectMapper.readValue without defaultTyping must stay SAFE"
        );
        assert!(
            !has_hit("snakeYamlSafe", 6),
            "SnakeYAML SafeConstructor must stay SAFE"
        );
        assert!(
            !has_hit("xstreamHardenedSafe", 6),
            "Unconditionally hardened XStream must stay SAFE"
        );
        assert!(
            !has_hit("xsltAutoEscapingSafe", 3),
            "Constant XSLT without disable-output-escaping=yes must stay SAFE; insts={:?}",
            files[0]
                .functions
                .iter()
                .find(|f| f.name == "xsltAutoEscapingSafe")
                .unwrap()
                .insts
        );
        assert!(
            !has_hit("mapEntrySafeKey", 3),
            "Map.entry(safe, raw).getKey() must stay SAFE"
        );
        assert!(
            !has_hit("staxXxeSafe", 7),
            "Hardened StAX XMLInputFactory must stay SAFE"
        );
    }
}
