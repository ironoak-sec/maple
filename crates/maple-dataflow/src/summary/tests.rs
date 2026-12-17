//! Unit tests for the unified MIR summary engine (real Ironoak CST -> HIR -> MIR -> Summary).

use ironoak::{Language, Parser};
use ironoak_hir::{BinOp, lower_to_hir};
use maple_abi::{HAZ_SQLI, HAZ_XSS};

use super::*;
use maple_ir::MirModule;
use maple_ir::lower::lower_hir_to_mir;

fn parse_lower(file_id: u32, path: &str, lang_name: &'static str, source: &str) -> MirModule {
    let lang = Language::by_name(lang_name).expect("valid ironoak language");
    let mut parser = Parser::new(lang);
    let tree = parser.parse(source).expect("parse succeeds");
    let hir = lower_to_hir(lang_name, &tree, source);
    lower_hir_to_mir(file_id, path, &hir, source)
}

fn summary_by_name<'a>(ws: &'a WorkspaceSummaries, name: &str) -> &'a MirFnSummary {
    ws.by_key
        .values()
        .find(|s| s.qualified_name == name || s.name == name)
        .unwrap_or_else(|| {
            let names: Vec<_> = ws.by_key.values().map(|s| &s.qualified_name).collect();
            panic!("summary `{name}` not found; available: {names:?}")
        })
}

#[test]
fn intra_file_helper_return_c_and_csharp() {
    let c_src = r#"
#include <stdlib.h>

static char * fetch_input(void) {
    return getenv("USER_INPUT");
}

char * entry_point(void) {
    char * data = fetch_input();
    return data;
}
"#;
    let c_mod = parse_lower(0, "helper.c", "c", c_src);
    let c_ws = build_workspace_summaries(&[c_mod]);
    assert!(c_ws.resolved_edges >= 1);
    assert!(
        summary_by_name(&c_ws, "fetch_input").ret.is_tainted(),
        "C helper must summarize as returning Tainted"
    );
    assert!(
        summary_by_name(&c_ws, "entry_point").ret.is_tainted(),
        "C caller must compose Tainted return from intra-file helper"
    );

    let cs_src = r#"
class Service {
    private string ReadInput() {
        return Console.ReadLine();
    }

    public string Run() {
        string data = ReadInput();
        return data;
    }
}
"#;
    let cs_mod = parse_lower(0, "Service.cs", "csharp", cs_src);
    let cs_ws = build_workspace_summaries(&[cs_mod]);
    assert!(cs_ws.resolved_edges >= 1);
    assert!(
        summary_by_name(&cs_ws, "Service::ReadInput")
            .ret
            .is_tainted(),
        "C# ReadInput must return Tainted"
    );
    assert!(
        summary_by_name(&cs_ws, "Service::Run").ret.is_tainted(),
        "C# Run must compose Tainted return from intra-file sibling method"
    );
}

#[test]
fn intra_file_static_global_sink_and_write_c() {
    let src = r#"
#include <stdlib.h>

static char * shared_cmd;

static void run_sink(void) {
    char * data = shared_cmd;
    system(data);
}

void entry(void) {
    char * data = getenv("CMD");
    shared_cmd = data;
    run_sink();
}
"#;
    let m = parse_lower(0, "static_global.c", "c", src);
    let ws = build_workspace_summaries(&[m]);

    let sink_sum = summary_by_name(&ws, "run_sink");
    assert!(
        sink_sum.sink_triggers.iter().any(|t| matches!(
            t,
            SinkTrigger::Global { global_name, template }
                if global_name == "shared_cmd" && template.rule_id == 2
        )),
        "expected SinkTrigger::Global(shared_cmd, rule=2), got: {:?}",
        sink_sum.sink_triggers
    );

    let entry_sum = summary_by_name(&ws, "entry");
    assert!(
        entry_sum
            .global_writes
            .iter()
            .any(|w| w.global_name == "shared_cmd" && w.effect.is_tainted()),
        "expected GlobalWrite(shared_cmd, Tainted), got: {:?}",
        entry_sum.global_writes
    );
}

#[test]
fn intra_file_private_class_field_csharp() {
    let src = r#"
class Handler {
    private string queryData;

    private void RunSink() {
        string data = queryData;
        SqlCommand cmd = new SqlCommand("SELECT * FROM users WHERE id = '" + data + "'", null);
    }

    public void Run() {
        string data = Console.ReadLine();
        queryData = data;
        RunSink();
    }
}
"#;
    let m = parse_lower(0, "Handler.cs", "csharp", src);
    let ws = build_workspace_summaries(&[m]);

    let sink_sum = summary_by_name(&ws, "Handler::RunSink");
    assert!(
        sink_sum.sink_triggers.iter().any(|t| matches!(
            t,
            SinkTrigger::ThisField { field, template }
                if field == "queryData" && template.rule_id == 1
        )),
        "expected SinkTrigger::ThisField(queryData, rule=1), got: {:?}",
        sink_sum.sink_triggers
    );

    let run_sum = summary_by_name(&ws, "Handler::Run");
    assert!(
        run_sum
            .this_field_writes
            .iter()
            .any(|fw| fw.field == "queryData" && fw.effect.is_tainted()),
        "expected FieldWrite(queryData, Tainted), got: {:?}",
        run_sum.this_field_writes
    );
}

#[test]
fn php_oop_constructor_to_getter_composes_taint() {
    let src = r#"<?php
class Input {
    private $input;
    public function __construct() {
        $this->input = $_GET['user'];
    }
    public function getInput() {
        return $this->input;
    }
}
$temp = new Input();
$tainted = $temp->getInput();
"#;
    let m = parse_lower(0, "input.php", "php", src);
    let ws = build_workspace_summaries(&[m]);

    let ctor = summary_by_name(&ws, "Input::__construct");
    assert!(
        ctor.this_field_writes
            .iter()
            .any(|fw| fw.field == "input" && fw.index.is_none() && fw.effect.is_tainted()),
        "constructor must record FieldWrite(input, Tainted); got {:?}",
        ctor.this_field_writes
    );

    let getter = summary_by_name(&ws, "Input::getInput");
    assert_eq!(
        getter.ret,
        ValueEffect::ThisFieldRead("input".to_string()),
        "getter must record ThisFieldRead(input)"
    );

    let module_sum = summary_by_name(&ws, "<module>");
    assert!(
        module_sum
            .global_writes
            .iter()
            .any(|gw| gw.global_name.trim_start_matches('$') == "tainted" && gw.effect.is_tainted()),
        "expected composed tainted `$tainted` write in <module>; got {:?}",
        module_sum.global_writes
    );
}

#[test]
fn php_oop_indexed_array_field_composes_cleanly() {
    let src = r#"<?php
class InputBag {
    private $input;
    public function __construct() {
        $this->input[0] = "constant";
        $this->input[1] = $_GET['id'];
    }
    public function getTainted() {
        return $this->input[1];
    }
    public function getSafe() {
        return $this->input[0];
    }
}
$bag = new InputBag();
$a = $bag->getTainted();
$b = $bag->getSafe();
"#;
    let m = parse_lower(0, "bag.php", "php", src);
    let ws = build_workspace_summaries(&[m]);

    let ctor = summary_by_name(&ws, "InputBag::__construct");
    assert!(
        ctor.this_field_writes
            .iter()
            .any(|fw| fw.field == "input" && fw.index == Some(1) && fw.effect.is_tainted()),
        "expected FieldWrite(input, Some(1), Tainted); got {:?}",
        ctor.this_field_writes
    );

    let module_sum = summary_by_name(&ws, "<module>");
    assert!(
        module_sum
            .global_writes
            .iter()
            .any(|gw| gw.global_name.trim_start_matches('$') == "a" && gw.effect.is_tainted()),
        "expected `$a` to compose to Tainted; got {:?}",
        module_sum.global_writes
    );
    assert!(
        module_sum.global_writes.iter().any(|gw| {
            gw.global_name.trim_start_matches('$') == "b"
                && matches!(gw.effect, ValueEffect::ConstStr(ref s) if s == "constant")
        }),
        "expected `$b` at index 0 to stay ConstStr(\"constant\"); got {:?}",
        module_sum.global_writes
    );
}

#[test]
fn cpp_reference_out_parameter_records_and_composes() {
    let src = r#"
#include <stdlib.h>

void fill_source(char * &data) {
    data = getenv("INPUT");
}

char * caller_fn(void) {
    char * buf = nullptr;
    fill_source(buf);
    return buf;
}
"#;
    let m = parse_lower(0, "ref_out.cpp", "cpp", src);
    let ws = build_workspace_summaries(&[m]);

    let fill = summary_by_name(&ws, "fill_source");
    assert!(
        fill.out_param_writes
            .iter()
            .any(|w| w.param_idx == 0 && w.effect.is_tainted()),
        "expected OutParamWrite(0, Tainted) on C++ ref param; got {:?}",
        fill.out_param_writes
    );

    let caller = summary_by_name(&ws, "caller_fn");
    assert!(
        caller.ret.is_tainted(),
        "caller_fn must compose Tainted from C++ ref out-param; got {:?}",
        caller.ret
    );
}

#[test]
fn cross_file_two_file_source_to_sink_resolves_and_composes() {
    let src_a = r#"
#include "sink.h"
#include <stdlib.h>

void dispatch(char * x) {
    exec_target(x);
}
"#;
    let src_b = r#"
#include <stdlib.h>

void exec_target(char * cmd) {
    system(cmd);
}
"#;
    let mod_a = parse_lower(0, "src/caller.c", "c", src_a);
    let mod_b = parse_lower(1, "src/sink.c", "c", src_b);
    let ws = build_workspace_summaries(&[mod_a, mod_b]);

    assert!(ws.resolved_edges >= 1);
    let target_sum = summary_by_name(&ws, "exec_target");
    assert!(target_sum.sink_triggers.iter().any(|t| matches!(
        t,
        SinkTrigger::Param { param_idx: 0, template } if template.rule_id == 2
    )));

    let dispatch_sum = summary_by_name(&ws, "dispatch");
    assert!(
        dispatch_sum.sink_triggers.iter().any(|t| matches!(
            t,
            SinkTrigger::Param { param_idx: 0, template } if template.rule_id == 2
        )),
        "cross-file caller `dispatch` must compose SinkTrigger::Param(0) from `exec_target`; got {:?}",
        dispatch_sum.sink_triggers
    );
}

#[test]
fn cross_file_allocator_and_free_wrapper_compose() {
    let src_alloc = r#"
#include <stdlib.h>

int * make_buf(int n) {
    int * p = (int *)malloc(n * sizeof(int));
    if (!p) {
        return NULL;
    }
    return p;
}

void release_buf(int * p) {
    free(p);
}
"#;
    let src_user = r#"
int * make_fixed_buf(void) {
    return make_buf(16);
}

void cleanup_wrapper(int * ptr) {
    release_buf(ptr);
}
"#;
    let m1 = parse_lower(0, "alloc.c", "c", src_alloc);
    let m2 = parse_lower(1, "user.c", "c", src_user);
    let ws = build_workspace_summaries(&[m1, m2]);

    let make_buf = summary_by_name(&ws, "make_buf");
    assert!(
        matches!(
            make_buf.ret,
            ValueEffect::Alloc {
                kind: AllocKind::Malloc,
                cap_param: Some((0, 4)),
                ..
            }
        ),
        "expected Alloc(Malloc, cap_param=Some((0, 4))), got {:?}",
        make_buf.ret
    );

    let fixed = summary_by_name(&ws, "make_fixed_buf");
    assert!(
        matches!(
            fixed.ret,
            ValueEffect::Alloc {
                kind: AllocKind::Malloc,
                cap_elems: Some(64),
                ..
            }
        ),
        "expected composed Alloc(Malloc, cap_elems=Some(64)), got {:?}",
        fixed.ret
    );

    let cleanup = summary_by_name(&ws, "cleanup_wrapper");
    assert!(
        cleanup
            .param_frees
            .iter()
            .any(|f| f.param_idx == 0 && f.kind == AllocKind::Malloc),
        "expected composed ParamFree(0, Malloc); got {:?}",
        cleanup.param_frees
    );
}

#[test]
fn mutual_recursion_cycle_terminates_cleanly_via_tarjan_scc() {
    let src = r#"
#include <stdlib.h>

char * ping(int n);
char * pong(int n);

char * ping(int n) {
    if (n <= 0) {
        return getenv("SEED");
    }
    return pong(n - 1);
}

char * pong(int n) {
    if (n <= 0) {
        return "done";
    }
    return ping(n - 1);
}
"#;
    let m = parse_lower(0, "cycle.c", "c", src);
    let ws = build_workspace_summaries(&[m]);

    assert!(
        summary_by_name(&ws, "ping").ret.is_tainted(),
        "ping returns Tainted in base case"
    );
    assert!(
        summary_by_name(&ws, "pong").ret.is_tainted(),
        "pong must compose Tainted through mutual recursion SCC"
    );
}

#[test]
fn single_file_identical_to_multi_file_engine() {
    let src = r#"
#include <stdlib.h>

static char * source_fn(void) {
    return getenv("X");
}

static void sink_fn(char * p) {
    system(p);
}

char * passthrough(void) {
    return source_fn();
}

void wrap_sink(char * q) {
    sink_fn(q);
}
"#;
    let m_single = parse_lower(0, "single.c", "c", src);
    let ws_single = build_workspace_summaries(&[m_single]);

    let m_pair_a = parse_lower(0, "single.c", "c", src);
    let m_pair_b = parse_lower(1, "other.c", "c", "void unrelated(void) {}");
    let ws_multi = build_workspace_summaries(&[m_pair_a, m_pair_b]);

    assert_eq!(
        summary_by_name(&ws_single, "passthrough").ret,
        summary_by_name(&ws_multi, "passthrough").ret
    );
    assert_eq!(
        summary_by_name(&ws_single, "wrap_sink").sink_triggers,
        summary_by_name(&ws_multi, "wrap_sink").sink_triggers
    );
    assert!(summary_by_name(&ws_single, "passthrough").ret.is_tainted());
    assert!(
        !summary_by_name(&ws_single, "wrap_sink")
            .sink_triggers
            .is_empty()
    );
}

#[test]
fn ambiguous_cross_file_short_names_never_guess() {
    let src_a = "void dup(char * x) { system(x); }";
    let src_b = "void dup(char * x) {}";
    let src_caller = "void caller(char * a) { dup(a); }";

    let ma = parse_lower(0, "a.c", "c", src_a);
    let mb = parse_lower(1, "b.c", "c", src_b);
    let mc = parse_lower(2, "c.c", "c", src_caller);
    let modules = [ma, mb, mc];
    let ws = build_workspace_summaries(&modules);

    assert_eq!(
        ws.resolve_call(2, None, None, "dup", &modules),
        None,
        "Tier 4 must never guess when multiple unrelated files define `dup`"
    );
    assert!(
        summary_by_name(&ws, "caller").sink_triggers.is_empty(),
        "ambiguous callee must not attach speculative sink triggers"
    );
}

#[test]
fn behavioral_sanitizer_probing_verifies_custom_escape_without_name_guessing() {
    let src = r#"
def mystery_transform(s):
    s = s.replace("<", "&lt;")
    s = s.replace(">", "&gt;")
    s = s.replace("\"", "&quot;")
    s = s.replace("'", "&#39;")
    return s

def broken_transform(s):
    return s.replace("<", "&lt;")
"#;
    let m = parse_lower(0, "san.py", "python", src);
    let ws = build_workspace_summaries(&[m]);

    let good = summary_by_name(&ws, "mystery_transform");
    let good_mask = good
        .behavioral_sanitizer_clear_mask
        .get(&0)
        .copied()
        .unwrap_or(0);
    assert_ne!(
        good_mask & HAZ_XSS,
        0,
        "complete HTML escaper must behaviorally clear HAZ_XSS; got mask={good_mask:#x}"
    );
    assert_eq!(
        good_mask & HAZ_SQLI,
        0,
        "HTML escaper must NOT clear HAZ_SQLI; got mask={good_mask:#x}"
    );

    let broken = summary_by_name(&ws, "broken_transform");
    let broken_mask = broken
        .behavioral_sanitizer_clear_mask
        .get(&0)
        .copied()
        .unwrap_or(0);
    assert_eq!(
        broken_mask & HAZ_XSS,
        0,
        "incomplete escaper missing quotes must NOT clear HAZ_XSS; got mask={broken_mask:#x}"
    );
}

#[test]
fn param_fault_templates_extract_null_deref_div_by_zero_and_oob() {
    let src = r#"
int risky(int * p, int d, int idx) {
    int arr[8];
    int v = *p;
    int q = 100 / d;
    arr[idx] = v + q;
    return arr[0];
}
"#;
    let m = parse_lower(0, "faults.c", "c", src);
    let ws = build_workspace_summaries(&[m]);
    let f = summary_by_name(&ws, "risky");

    assert!(
        f.fault_templates
            .iter()
            .any(|t| matches!(t, ParamFaultTemplate::NullDeref { param_idx: 0, .. })),
        "expected NullDeref on param 0; got {:?}",
        f.fault_templates
    );
    assert!(
        f.fault_templates.iter().any(|t| matches!(
            t,
            ParamFaultTemplate::DivByZero {
                param_idx: 1,
                is_float: false,
                ..
            }
        )),
        "expected DivByZero on param 1; got {:?}",
        f.fault_templates
    );
    assert!(
        f.fault_templates.iter().any(|t| matches!(
            t,
            ParamFaultTemplate::OobAccess {
                param_idx: 2,
                cap_elems: 8,
                is_write: true,
                ..
            }
        )),
        "expected OobAccess(param=2, cap=8, write=true); got {:?}",
        f.fault_templates
    );
}

#[test]
fn c_function_pointer_indirect_call_composes_sink() {
    let src = r#"
#include <stdlib.h>

typedef void (*sink_fp_t)(char *);

static void exec_sink(char * cmd) {
    system(cmd);
}

void dispatch_via_fp(char * input) {
    sink_fp_t funcPtr = exec_sink;
    funcPtr(input);
}
"#;
    let m = parse_lower(0, "fp.c", "c", src);
    let ws = build_workspace_summaries(&[m]);
    let disp = summary_by_name(&ws, "dispatch_via_fp");
    assert!(
        disp.sink_triggers.iter().any(|t| matches!(
            t,
            SinkTrigger::Param { param_idx: 0, template } if template.rule_id == 2
        )),
        "function-pointer call must compose SinkTrigger::Param(0); got {:?}",
        disp.sink_triggers
    );
}

#[test]
fn php_oop_constructor_with_tainted_arg_forwards_to_getter() {
    let src = r#"<?php
class Boxed {
    private $val;
    public function __construct($v) {
        $this->val = $v;
    }
    public function readVal() {
        return $this->val;
    }
}
$b = new Boxed($_GET['q']);
$res = $b->readVal();
"#;
    let m = parse_lower(0, "boxed.php", "php", src);
    let ws = build_workspace_summaries(&[m]);

    let ctor = summary_by_name(&ws, "Boxed::__construct");
    assert!(
        ctor.this_field_writes
            .iter()
            .any(|fw| fw.field == "val" && fw.effect == ValueEffect::Param(0)),
        "constructor must record FieldWrite(val, Param(0)); got {:?}",
        ctor.this_field_writes
    );

    let module_sum = summary_by_name(&ws, "<module>");
    assert!(
        module_sum
            .global_writes
            .iter()
            .any(|gw| gw.global_name.trim_start_matches('$') == "res" && gw.effect.is_tainted()),
        "expected `$res` to compose Tainted through ctor arg -> getter; got {:?}",
        module_sum.global_writes
    );
}

#[test]
fn c_union_alias_propagates_taint_across_members() {
    let src = r#"
#include <stdlib.h>

typedef union {
    char * first;
    char * second;
} PtrUnion;

char * union_relay(void) {
    PtrUnion u;
    u.first = getenv("U");
    return u.second;
}
"#;
    let m = parse_lower(0, "union_relay.c", "c", src);
    let ws = build_workspace_summaries(&[m]);
    assert!(
        summary_by_name(&ws, "union_relay").ret.is_tainted(),
        "union write to `first` must propagate Tainted to read of `second`"
    );
}

// =============================================================================
// Universal Inter-Procedural Shape 1: Numeric & Float Ranges + Fault Templates
// =============================================================================

#[test]
fn numeric_range_return_field_and_fault_templates_java() {
    let src = r#"
import java.util.ArrayList;

class NumericFlow {
    private int storedCount;
    private double storedDivisor;

    private int readExternalInt() {
        String raw = System.getenv("N");
        return Integer.parseInt(raw);
    }

    private byte maxByteHelper() {
        return Byte.MAX_VALUE;
    }

    public int relayExternal() {
        int v = readExternalInt();
        storedCount = v;
        return v;
    }

    private void addSink(int p) {
        int res = p + 1;
    }

    private void narrowSink(int p) {
        byte b = (byte)p;
    }

    private void allocSink(int p) {
        ArrayList<String> list = new ArrayList<String>(p);
    }

    private void fieldOpsSink() {
        int doubled = storedCount * 2;
        double q = 100.0 / storedDivisor;
    }

    private void guardedAddSink(byte p) {
        if (p < Byte.MAX_VALUE) {
            byte r = (byte)(p + 1);
        }
    }
}
"#;
    let m = parse_lower(0, "NumericFlow.java", "java", src);
    let ws = build_workspace_summaries(&[m]);

    let reader = summary_by_name(&ws, "NumericFlow::readExternalInt");
    let nr = reader
        .ret_num_range
        .as_ref()
        .expect("Integer.parseInt(env) must record ret_num_range");
    assert!(nr.external);
    assert!(nr.may_be_zero);
    assert_eq!(nr.lo, i128::from(i32::MIN));
    assert_eq!(nr.hi, i128::from(i32::MAX));

    let max_b = summary_by_name(&ws, "NumericFlow::maxByteHelper");
    let mb_nr = max_b
        .ret_num_range
        .as_ref()
        .expect("Byte.MAX_VALUE helper must record ret_num_range");
    assert_eq!(mb_nr.lo, 127);
    assert_eq!(mb_nr.hi, 127);
    assert!(!mb_nr.external);

    let relay = summary_by_name(&ws, "NumericFlow::relayExternal");
    assert!(
        relay.ret_num_range.as_ref().is_some_and(|r| r.external),
        "caller must compose external ret_num_range from helper; got {:?}",
        relay.ret_num_range
    );
    assert!(
        relay
            .this_field_num_writes
            .iter()
            .any(|(f, r)| f == "storedCount" && r.external),
        "storing composed numeric range into `this.storedCount` must record this_field_num_writes; got {:?}",
        relay.this_field_num_writes
    );

    let add_sink = summary_by_name(&ws, "NumericFlow::addSink");
    assert!(
        add_sink.numeric_fault_templates.iter().any(|t| matches!(
            t,
            NumericFaultTemplate::IntOverflow {
                param_idx: 0,
                op: BinOp::Add,
                rhs_const: Some(1),
                ..
            }
        )),
        "expected IntOverflow(param=0, Add, rhs=Some(1)); got {:?}",
        add_sink.numeric_fault_templates
    );

    let narrow_sink = summary_by_name(&ws, "NumericFlow::narrowSink");
    assert!(
        narrow_sink.numeric_fault_templates.iter().any(|t| matches!(
            t,
            NumericFaultTemplate::NarrowingCast {
                param_idx: 0,
                dst_ty: MirType::Int { bits: 8, .. },
                ..
            }
        )),
        "expected NarrowingCast(param=0, 8-bit); got {:?}",
        narrow_sink.numeric_fault_templates
    );

    let alloc_sink = summary_by_name(&ws, "NumericFlow::allocSink");
    assert!(
        alloc_sink
            .numeric_fault_templates
            .iter()
            .any(|t| matches!(t, NumericFaultTemplate::AllocSize { param_idx: 0, .. })),
        "expected AllocSize(param=0) for new ArrayList(p); got {:?}",
        alloc_sink.numeric_fault_templates
    );

    let field_sink = summary_by_name(&ws, "NumericFlow::fieldOpsSink");
    assert!(
        field_sink.numeric_fault_templates.iter().any(|t| matches!(
            t,
            NumericFaultTemplate::FieldIntOverflow { field, op: BinOp::Mul, rhs_const: Some(2), .. }
                if field == "storedCount"
        )),
        "expected FieldIntOverflow(storedCount, Mul, 2); got {:?}",
        field_sink.numeric_fault_templates
    );
    assert!(
        field_sink.numeric_fault_templates.iter().any(|t| matches!(
            t,
            NumericFaultTemplate::FieldDivByZero { field, is_float: true, .. }
                if field == "storedDivisor"
        )),
        "expected FieldDivByZero(storedDivisor, is_float=true); got {:?}",
        field_sink.numeric_fault_templates
    );

    let guarded = summary_by_name(&ws, "NumericFlow::guardedAddSink");
    assert!(
        !guarded
            .numeric_fault_templates
            .iter()
            .any(|t| matches!(t, NumericFaultTemplate::IntOverflow { .. })),
        "upper-guarded `p < Byte.MAX_VALUE` must NOT emit IntOverflow; got {:?}",
        guarded.numeric_fault_templates
    );
}

#[test]
fn numeric_scanf_and_global_fault_templates_c() {
    let src = r#"
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>

static int shared_num;

static int read_int_helper(void) {
    int n = 0;
    fscanf(stdin, "%d", &n);
    shared_num = n;
    return n;
}

static void global_div_sink(void) {
    int q = 100 / shared_num;
}

static void global_overflow_sink(void) {
    int r = shared_num + 1;
}

static void guarded_global_div(void) {
    if (shared_num != 0) {
        int q = 100 / shared_num;
    }
}
"#;
    let m = parse_lower(0, "num_c.c", "c", src);
    let ws = build_workspace_summaries(&[m]);

    let reader = summary_by_name(&ws, "read_int_helper");
    assert!(
        reader
            .ret_num_range
            .as_ref()
            .is_some_and(|r| r.external && r.may_be_zero),
        "fscanf(%d, &n) must propagate external NumRangeEffect to return; got {:?}",
        reader.ret_num_range
    );
    assert!(
        reader
            .global_num_writes
            .iter()
            .any(|(g, r)| g == "shared_num" && r.external),
        "storing fscanf int into `shared_num` must record global_num_writes; got {:?}",
        reader.global_num_writes
    );

    let gdiv = summary_by_name(&ws, "global_div_sink");
    assert!(
        gdiv.numeric_fault_templates.iter().any(|t| matches!(
            t,
            NumericFaultTemplate::GlobalDivByZero { global_name, is_float: false, .. }
                if global_name == "shared_num"
        )),
        "expected GlobalDivByZero(shared_num); got {:?}",
        gdiv.numeric_fault_templates
    );

    let govf = summary_by_name(&ws, "global_overflow_sink");
    assert!(
        govf.numeric_fault_templates.iter().any(|t| matches!(
            t,
            NumericFaultTemplate::GlobalIntOverflow { global_name, op: BinOp::Add, rhs_const: Some(1), .. }
                if global_name == "shared_num"
        )),
        "expected GlobalIntOverflow(shared_num, Add, 1); got {:?}",
        govf.numeric_fault_templates
    );

    let guarded = summary_by_name(&ws, "guarded_global_div");
    assert!(
        guarded.numeric_fault_templates.is_empty(),
        "guarded `if (shared_num != 0)` must NOT emit GlobalDivByZero; got {:?}",
        guarded.numeric_fault_templates
    );
}

// =============================================================================
// Universal Inter-Procedural Shape 2: Pointer-Buffer Taint & C Exec/File Sinks
// =============================================================================

#[test]
fn c_pointer_offset_buffer_writes_propagate_to_return_out_param_and_global() {
    let src = r#"
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>

static char * global_buf;

char * recv_into_offset(int sock, char * data) {
    size_t len = strlen(data);
    recv(sock, (char *)(data + len), 100 - len - 1, 0);
    return data;
}

void store_from_fgets(void) {
    char local_buf[128] = "";
    char * data = local_buf;
    size_t len = strlen(data);
    fgets(data + len, 128 - len, stdin);
    global_buf = data;
}

void exec_param_sh(char * cmd) {
    execl("/bin/sh", "/bin/sh", "-c", cmd, NULL);
}

void exec_global_array(void) {
    char * args[] = { "/bin/sh", "-c", global_buf, NULL };
    execv("/bin/sh", args);
}

void exec_safe_non_shell(char * arg) {
    char * args[] = { "/bin/ls", arg, NULL };
    execv("/bin/ls", args);
}

void open_param_file(char * path) {
    fopen(path, "r");
}
"#;
    let m = parse_lower(0, "buf_taint.c", "c", src);
    let ws = build_workspace_summaries(&[m]);

    let recv_fn = summary_by_name(&ws, "recv_into_offset");
    assert!(
        recv_fn.ret.is_tainted(),
        "recv into `(char *)(data + len)` must taint returned `data`; got {:?}",
        recv_fn.ret
    );
    assert!(
        recv_fn
            .out_param_writes
            .iter()
            .any(|w| w.param_idx == 1 && w.effect.is_tainted()),
        "recv into `(char *)(data + len)` must record OutParamWrite(1, Tainted); got {:?}",
        recv_fn.out_param_writes
    );

    let fgets_fn = summary_by_name(&ws, "store_from_fgets");
    assert!(
        fgets_fn
            .global_writes
            .iter()
            .any(|gw| gw.global_name == "global_buf" && gw.effect.is_tainted()),
        "fgets into `data + len` then `global_buf = data` must record GlobalWrite(Tainted); got {:?}",
        fgets_fn.global_writes
    );

    let exec_sh = summary_by_name(&ws, "exec_param_sh");
    assert!(
        exec_sh.sink_triggers.iter().any(|t| matches!(
            t,
            SinkTrigger::Param { param_idx: 0, template } if template.rule_id == 2
        )),
        "execl(\"/bin/sh\", ..., cmd, NULL) must record SinkTrigger::Param(0, rule=2); got {:?}",
        exec_sh.sink_triggers
    );

    let exec_arr = summary_by_name(&ws, "exec_global_array");
    assert!(
        exec_arr.sink_triggers.iter().any(|t| matches!(
            t,
            SinkTrigger::Global { global_name, template }
                if global_name == "global_buf" && template.rule_id == 2
        )),
        "execv(\"/bin/sh\", args) with global_buf must record SinkTrigger::Global(global_buf, rule=2); got {:?}",
        exec_arr.sink_triggers
    );

    let exec_safe = summary_by_name(&ws, "exec_safe_non_shell");
    assert!(
        exec_safe.sink_triggers.is_empty(),
        "execv(\"/bin/ls\", args) with constant non-shell binary must NOT record sink trigger; got {:?}",
        exec_safe.sink_triggers
    );

    let open_fn = summary_by_name(&ws, "open_param_file");
    assert!(
        open_fn.sink_triggers.iter().any(|t| matches!(
            t,
            SinkTrigger::Param { param_idx: 0, template } if template.rule_id == 4
        )),
        "fopen(path, \"r\") must record SinkTrigger::Param(0, rule=4); got {:?}",
        open_fn.sink_triggers
    );
}

// =============================================================================
// Universal Inter-Procedural Shape 3: Mutable Global Control-Flag Guards
// =============================================================================

#[test]
fn mutable_global_flag_not_pruned_and_records_sink_guard_c() {
    let src = r#"
#include <stdlib.h>

static int activeFlag = 0;
static int disabledFlag = 1;
#define ALWAYS_OFF 0

static void guarded_sink(char * data) {
    if (activeFlag) {
        system(data);
    }
}

static void negated_sink(char * data) {
    if (!disabledFlag) {
        system(data);
    }
}

static void const_dead_sink(char * data) {
    if (ALWAYS_OFF) {
        system(data);
    }
}

void trigger_enabled(char * input) {
    activeFlag = 1;
    guarded_sink(input);
}

void trigger_disabled(char * input) {
    activeFlag = 0;
    guarded_sink(input);
}
"#;
    let m = parse_lower(0, "global_guard.c", "c", src);
    let ws = build_workspace_summaries(&[m]);

    let gs = summary_by_name(&ws, "guarded_sink");
    let sink_span = gs
        .sink_triggers
        .iter()
        .find_map(|t| match t {
            SinkTrigger::Param {
                param_idx: 0,
                template,
            } if template.rule_id == 2 => Some(template.span),
            _ => None,
        })
        .expect("non-const `static int activeFlag = 0` must NOT prune `if (activeFlag)` branch");
    assert_eq!(
        gs.sink_guards.get(&sink_span),
        Some(&("activeFlag".to_string(), true)),
        "expected sink_guards[span] == (activeFlag, true); got {:?}",
        gs.sink_guards
    );

    let ns = summary_by_name(&ws, "negated_sink");
    let neg_span = ns
        .sink_triggers
        .iter()
        .find_map(|t| match t {
            SinkTrigger::Param {
                param_idx: 0,
                template,
            } if template.rule_id == 2 => Some(template.span),
            _ => None,
        })
        .expect("non-const `if (!disabledFlag)` must NOT be pruned");
    assert_eq!(
        ns.sink_guards.get(&neg_span),
        Some(&("disabledFlag".to_string(), false)),
        "expected sink_guards[span] == (disabledFlag, false); got {:?}",
        ns.sink_guards
    );

    let dead = summary_by_name(&ws, "const_dead_sink");
    assert!(
        dead.sink_triggers.is_empty(),
        "compile-time `static const int ALWAYS_OFF = 0` MUST still prune dead branch; got {:?}",
        dead.sink_triggers
    );

    let enabled = summary_by_name(&ws, "trigger_enabled");
    assert!(
        enabled.sink_triggers.iter().any(|t| matches!(
            t,
            SinkTrigger::Param { param_idx: 0, template } if template.rule_id == 2
        )),
        "caller setting `activeFlag = 1` before calling `guarded_sink` must lift sink trigger; got {:?}",
        enabled.sink_triggers
    );

    let disabled = summary_by_name(&ws, "trigger_disabled");
    assert!(
        disabled.sink_triggers.is_empty(),
        "caller setting `activeFlag = 0` before calling `guarded_sink` must suppress sink trigger; got {:?}",
        disabled.sink_triggers
    );
}

#[test]
fn parallel_workspace_summary_extraction_is_bit_for_bit_deterministic() {
    const NUM_FILES: usize = 15; // 15 files x 10 functions = 150 functions (>= 128 parallel threshold)

    let mut mods = Vec::with_capacity(NUM_FILES);
    for i in 0..NUM_FILES {
        let prev = (i + NUM_FILES - 1) % NUM_FILES;
        let src = format!(
            r#"
#include <stdlib.h>

char * src_leaf_{i}(void) {{
    return getenv("INPUT_{i}");
}}

void sink_leaf_{i}(char * cmd) {{
    system(cmd);
}}

const char * pure_leaf_{i}(void) {{
    return "const_{i}";
}}

int unresolved_only_{i}(int x) {{
    return external_unknown_{i}(x);
}}

char * intra_src_relay_{i}(void) {{
    return src_leaf_{i}();
}}

void intra_sink_wrap_{i}(char * arg) {{
    sink_leaf_{i}(arg);
}}

char * cross_src_relay_{i}(void) {{
    return src_leaf_{prev}();
}}

void cross_sink_wrap_{i}(char * arg) {{
    sink_leaf_{prev}(arg);
}}

char * cycle_a_{i}(int n) {{
    if (n <= 0) {{
        return getenv("CYCLE_{i}");
    }}
    return cycle_b_{i}(n - 1);
}}

char * cycle_b_{i}(int n) {{
    if (n <= 0) {{
        return "base_{i}";
    }}
    return cycle_a_{i}(n - 1);
}}
"#
        );
        mods.push(parse_lower(i as u32, &format!("mod_{i}.c"), "c", &src));
    }

    let ws_seq = compose::build_workspace_summaries_with_workers(&mods, 1);
    let ws_par = compose::build_workspace_summaries_with_workers(&mods, 4);
    let ws_auto = build_workspace_summaries(&mods);

    assert!(
        ws_seq.by_key.len() >= 150,
        "expected >= 150 functions to exercise parallel threshold; got {}",
        ws_seq.by_key.len()
    );
    assert!(
        ws_seq.resolved_edges >= NUM_FILES * 6,
        "expected intra-file, cross-file, and cyclic edges; got {}",
        ws_seq.resolved_edges
    );

    // Exact bit-for-bit parity between 1-worker, 4-worker, and auto-parallel builds.
    assert_eq!(ws_par.resolved_edges, ws_seq.resolved_edges);
    assert_eq!(ws_par.called_fns, ws_seq.called_fns);
    assert_eq!(ws_par.by_key.len(), ws_seq.by_key.len());
    for (key, seq_sum) in &ws_seq.by_key {
        let par_sum = ws_par
            .by_key
            .get(key)
            .unwrap_or_else(|| panic!("missing key {key:?} in parallel summaries"));
        assert_eq!(
            par_sum, seq_sum,
            "summary mismatch for `{}` ({key:?}) between parallel and sequential builds",
            seq_sum.qualified_name
        );
    }

    assert_eq!(ws_auto.resolved_edges, ws_seq.resolved_edges);
    assert_eq!(ws_auto.called_fns, ws_seq.called_fns);
    assert_eq!(ws_auto.by_key, ws_seq.by_key);

    // Sanity-check key semantic results across leaf, cross-file, and cyclic SCCs.
    assert_eq!(
        summary_by_name(&ws_par, "pure_leaf_0").ret,
        ValueEffect::ConstStr("const_0".to_string())
    );
    assert!(
        summary_by_name(&ws_par, "cross_src_relay_7")
            .ret
            .is_tainted()
    );
    assert!(
        summary_by_name(&ws_par, "cross_sink_wrap_7")
            .sink_triggers
            .iter()
            .any(|t| matches!(
                t,
                SinkTrigger::Param { param_idx: 0, template } if template.rule_id == 2
            ))
    );
    assert!(summary_by_name(&ws_par, "cycle_b_3").ret.is_tainted());
    assert!(
        summary_by_name(&ws_par, "unresolved_only_5")
            .sink_triggers
            .is_empty()
    );
}
