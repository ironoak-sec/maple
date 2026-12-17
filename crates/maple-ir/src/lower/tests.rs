//! Unit tests for HIR -> MIR lowering (Real Ironoak CST -> HIR -> MIR pipeline + CFG invariant checker).

use ironoak::{Language, Parser};
use ironoak_hir::lower_to_hir;

use crate::ir::{
    AllocKind, BlockId, Callee, LocalId, MirFn, MirInstKind, MirModule, MirTerm, MirType, Operand,
    Place, Rvalue,
};

use super::lower_hir_to_mir;

pub(super) fn parse_and_lower(lang_name: &'static str, source: &str) -> MirModule {
    let lang = Language::by_name(lang_name).expect("valid ironoak language");
    let mut parser = Parser::new(lang);
    let tree = parser.parse(source).expect("parse succeeds");
    let hir = lower_to_hir(lang_name, &tree, source);
    let module = lower_hir_to_mir(0, "test_file", &hir, source);
    verify_module_invariants(&module);
    module
}

pub(super) fn verify_module_invariants(module: &MirModule) {
    let num_globals = module.globals.len();
    for f in &module.functions {
        assert!(
            !f.blocks.is_empty(),
            "function {} must have at least an entry block",
            f.qualified_name
        );
        let num_blocks = f.blocks.len();
        let num_locals = f.locals.len();

        for &pid in &f.params {
            assert!(
                pid.index() < num_locals,
                "param {:?} out of range in {}",
                pid,
                f.qualified_name
            );
        }

        for (bi, bb) in f.blocks.iter().enumerate() {
            assert_eq!(bb.id, BlockId(bi as u32));
            for inst in &bb.insts {
                verify_inst_ids(&inst.kind, num_locals, num_globals, &f.qualified_name);
            }
            for succ in bb.term.successors() {
                assert!(
                    succ.index() < num_blocks,
                    "successor {:?} out of range ({num_blocks}) in {}",
                    succ,
                    f.qualified_name
                );
            }
            if let MirTerm::Branch { cond, .. } = &bb.term {
                verify_operand_ids(cond, num_locals, num_globals, &f.qualified_name);
            }
            if let MirTerm::Return(Some(op), _) = &bb.term {
                verify_operand_ids(op, num_locals, num_globals, &f.qualified_name);
            }
        }

        let rpo = f.rpo_order();
        assert!(
            !rpo.is_empty() && rpo[0] == BlockId(0),
            "RPO must start at BlockId(0) in {}",
            f.qualified_name
        );
        let preds = f.predecessors();
        assert_eq!(preds.len(), num_blocks);
    }
}

fn verify_inst_ids(kind: &MirInstKind, num_locals: usize, num_globals: usize, fn_name: &str) {
    match kind {
        MirInstKind::Assign { dest, rvalue } => {
            assert!(dest.index() < num_locals, "dest {dest:?} OOB in {fn_name}");
            match rvalue {
                Rvalue::Use(op)
                | Rvalue::UnaryOp { operand: op, .. }
                | Rvalue::Cast { operand: op, .. }
                | Rvalue::Alloc { count: op, .. } => {
                    verify_operand_ids(op, num_locals, num_globals, fn_name);
                }
                Rvalue::BinaryOp { left, right, .. } => {
                    verify_operand_ids(left, num_locals, num_globals, fn_name);
                    verify_operand_ids(right, num_locals, num_globals, fn_name);
                }
                Rvalue::AddrOf(p) => verify_place_ids(p, num_locals, num_globals, fn_name),
                Rvalue::StringConcat(ops) | Rvalue::ArrayLit(ops) => {
                    for op in ops {
                        verify_operand_ids(op, num_locals, num_globals, fn_name);
                    }
                }
                Rvalue::Format { fmt, args } => {
                    verify_operand_ids(fmt, num_locals, num_globals, fn_name);
                    for op in args {
                        verify_operand_ids(op, num_locals, num_globals, fn_name);
                    }
                }
                Rvalue::MapLit(entries) => {
                    for (k, v) in entries {
                        if let Some(ko) = k {
                            verify_operand_ids(ko, num_locals, num_globals, fn_name);
                        }
                        verify_operand_ids(v, num_locals, num_globals, fn_name);
                    }
                }
                Rvalue::Closure { captures, .. } => {
                    for cap in captures {
                        assert!(cap.index() < num_locals, "capture {cap:?} OOB in {fn_name}");
                    }
                }
                Rvalue::SizeOf(_) | Rvalue::RawExpr(_) => {}
            }
        }
        MirInstKind::Store { place, value } => {
            verify_place_ids(place, num_locals, num_globals, fn_name);
            verify_operand_ids(value, num_locals, num_globals, fn_name);
        }
        MirInstKind::Call {
            dest, callee, args, ..
        } => {
            if let Some(d) = dest {
                assert!(d.index() < num_locals, "call dest {d:?} OOB in {fn_name}");
            }
            match callee {
                Callee::Direct(_) => {}
                Callee::Method { receiver, .. } => {
                    verify_operand_ids(receiver, num_locals, num_globals, fn_name);
                }
                Callee::Indirect(op) => {
                    verify_operand_ids(op, num_locals, num_globals, fn_name);
                }
            }
            for a in args {
                verify_operand_ids(a, num_locals, num_globals, fn_name);
            }
        }
        MirInstKind::Nop => {}
    }
}

fn verify_operand_ids(op: &Operand, num_locals: usize, num_globals: usize, fn_name: &str) {
    if let Operand::Copy(p) = op {
        verify_place_ids(p, num_locals, num_globals, fn_name);
    }
}

fn verify_place_ids(place: &Place, num_locals: usize, num_globals: usize, fn_name: &str) {
    match place {
        Place::Local(id) => {
            assert!(id.index() < num_locals, "local {id:?} OOB in {fn_name}");
        }
        Place::Global(gid) => {
            assert!(gid.index() < num_globals, "global {gid:?} OOB in {fn_name}");
        }
        Place::Field { base, .. } | Place::UnionAlias(base) | Place::Deref(base) => {
            verify_place_ids(base, num_locals, num_globals, fn_name);
        }
        Place::Index { base, index } => {
            verify_place_ids(base, num_locals, num_globals, fn_name);
            verify_operand_ids(index, num_locals, num_globals, fn_name);
        }
    }
}

pub(super) fn find_fn<'a>(m: &'a MirModule, name: &str) -> &'a MirFn {
    m.functions
        .iter()
        .find(|f| f.name == name || f.qualified_name == name)
        .unwrap_or_else(|| {
            let names: Vec<_> = m.functions.iter().map(|f| &f.qualified_name).collect();
            panic!("function `{name}` not found; available: {names:?}")
        })
}

#[test]
fn c_union_lowers_to_union_alias() {
    let src = r#"
typedef union {
    int unionFirst;
    int unionSecond;
} myUnionType;

int transfer(int data) {
    myUnionType myUnion;
    myUnion.unionFirst = data;
    int out = myUnion.unionSecond;
    return out;
}
"#;
    let m = parse_and_lower("c", src);
    assert!(m.unions.contains("myUnionType"));
    let f = find_fn(&m, "transfer");
    let union_local = f
        .locals
        .iter()
        .find(|l| l.name == "myUnion")
        .expect("myUnion local");
    assert!(union_local.is_union);

    let mut saw_union_store = false;
    let mut saw_union_read = false;
    for bb in &f.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Store {
                    place: Place::UnionAlias(base),
                    ..
                } if **base == Place::Local(union_local.id) => {
                    saw_union_store = true;
                }
                MirInstKind::Assign {
                    rvalue: Rvalue::Use(Operand::Copy(Place::UnionAlias(base))),
                    ..
                } if **base == Place::Local(union_local.id) => {
                    saw_union_read = true;
                }
                _ => {}
            }
        }
    }
    assert!(
        saw_union_store,
        "expected UnionAlias store in {:#?}",
        f.blocks
    );
    assert!(
        saw_union_read,
        "expected UnionAlias read in {:#?}",
        f.blocks
    );
}

#[test]
fn c_sizeof_ptr_deref_is_strictly_unevaluated() {
    let src = r#"
#include <stdlib.h>
void alloc_test(void) {
    int *goodInt = NULL;
    size_t sz = sizeof(*goodInt);
    size_t int_sz = sizeof(int);
}
"#;
    let m = parse_and_lower("c", src);
    let f = find_fn(&m, "alloc_test");

    let mut saw_sizeof_int = 0usize;
    let mut saw_any_deref = false;
    for bb in &f.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign {
                    rvalue:
                        Rvalue::SizeOf(MirType::Int {
                            bits: 32,
                            signed: true,
                        }),
                    ..
                } => saw_sizeof_int += 1,
                MirInstKind::Assign {
                    rvalue: Rvalue::Use(Operand::Copy(Place::Deref(_))),
                    ..
                } => saw_any_deref = true,
                _ => {}
            }
        }
    }
    assert!(
        saw_sizeof_int >= 2,
        "expected SizeOf(i32) for both sizeof(*goodInt) and sizeof(int); blocks={:#?}",
        f.blocks
    );
    assert!(
        !saw_any_deref,
        "sizeof(*goodInt) MUST NOT emit any Deref instruction!"
    );
}

#[test]
fn cpp_local_reference_and_ref_param_lower_to_addrof_and_deref() {
    let src = r#"
void assign_ref(char * &data) {
    data = 0;
}

int local_ref_demo(void) {
    int x = 1;
    int &r = x;
    r = 5;
    return r;
}
"#;
    let m = parse_and_lower("cpp", src);

    let f_param = find_fn(&m, "assign_ref");
    let data_param = f_param
        .locals
        .iter()
        .find(|l| l.name == "data")
        .expect("data param");
    assert!(data_param.is_param && data_param.is_ref_param);
    let has_ref_param_store = f_param.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Store {
                    place: Place::Deref(inner),
                    ..
                } if **inner == Place::Local(data_param.id)
            )
        })
    });
    assert!(
        has_ref_param_store,
        "expected Store to Deref(Local(data)) in {:#?}",
        f_param.blocks
    );

    let f_local = find_fn(&m, "local_ref_demo");
    let x_loc = f_local.locals.iter().find(|l| l.name == "x").expect("x");
    let r_loc = f_local.locals.iter().find(|l| l.name == "r").expect("r");
    assert!(r_loc.is_ref_param);

    let mut saw_addrof_x = false;
    let mut saw_deref_store = false;
    for bb in &f_local.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::AddrOf(Place::Local(src_id)),
                } if *dest == r_loc.id && *src_id == x_loc.id => {
                    saw_addrof_x = true;
                }
                MirInstKind::Store {
                    place: Place::Deref(inner),
                    ..
                } if **inner == Place::Local(r_loc.id) => {
                    saw_deref_store = true;
                }
                _ => {}
            }
        }
    }
    assert!(saw_addrof_x, "expected AddrOf(x) for `int &r = x`");
    assert!(saw_deref_store, "expected Store to Deref(r) for `r = 5`");
}

#[test]
fn c_short_circuit_and_splits_branches() {
    let src = r#"
int bounded(int a) {
    if (a >= 0 && a <= 5) {
        return 1;
    }
    return 0;
}
"#;
    let m = parse_and_lower("c", src);
    let f = find_fn(&m, "bounded");
    let branch_count = f
        .blocks
        .iter()
        .filter(|bb| matches!(bb.term, MirTerm::Branch { .. }))
        .count();
    assert!(
        branch_count >= 2,
        "expected chained Branch blocks for `a >= 0 && a <= 5`, got {branch_count}: {:#?}",
        f.blocks
    );
}

#[test]
fn c_do_while_zero_and_for_break_continue_cfg() {
    let src = r#"
int loops(int n) {
    int sum = 0;
    do {
        sum += 1;
    } while (0);
    for (int i = 0; i < n; i++) {
        if (i == 2) {
            continue;
        }
        if (i == 5) {
            break;
        }
        sum += i;
    }
    return sum;
}
"#;
    let m = parse_and_lower("c", src);
    let f = find_fn(&m, "loops");
    assert!(f.blocks.len() >= 8);
    // Verify RPO reaches entry and return blocks.
    let rpo = f.rpo_order();
    assert_eq!(rpo[0], BlockId(0));
    assert!(
        rpo.iter()
            .any(|bb| matches!(f.blocks[bb.index()].term, MirTerm::Return(Some(_), _)))
    );
}

#[test]
fn c_define_alias_and_string_literal_expansion() {
    let src = r#"
#define EXEC_CMD run_cmd
#define GREETING "hello "
#define BUF_LEN 64

void run_it(void) {
    char buf[BUF_LEN] = "";
    EXEC_CMD(GREETING);
}
"#;
    let m = parse_and_lower("c", src);
    assert_eq!(
        m.defines.get("EXEC_CMD").map(String::as_str),
        Some("run_cmd")
    );
    assert_eq!(
        m.defines.get("GREETING").map(String::as_str),
        Some("\"hello \"")
    );

    let f = find_fn(&m, "run_it");
    let buf = f
        .locals
        .iter()
        .find(|l| l.name == "buf")
        .expect("buf local");
    assert_eq!(buf.stack_array_len, Some(64));

    let mut saw_stack_alloc = false;
    let mut saw_expanded_call = false;
    for bb in &f.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign {
                    dest,
                    rvalue:
                        Rvalue::Alloc {
                            kind: AllocKind::Stack,
                            count: Operand::ConstInt(64, _),
                            elem_bytes: 1,
                            ..
                        },
                } if *dest == buf.id => {
                    saw_stack_alloc = true;
                }
                MirInstKind::Call {
                    callee: Callee::Direct(name),
                    args,
                    ..
                } if name == "run_cmd"
                    && matches!(args.first(), Some(Operand::ConstStr(s)) if s == "hello ") =>
                {
                    saw_expanded_call = true;
                }
                _ => {}
            }
        }
    }
    assert!(
        saw_stack_alloc,
        "expected Stack Alloc(64, 1) for buf[BUF_LEN]"
    );
    assert!(
        saw_expanded_call,
        "expected EXEC_CMD(GREETING) -> run_cmd(\"hello \"); blocks={:#?}",
        f.blocks
    );
}

#[test]
fn c_define_sizeof_arithmetic_macro() {
    let src = r#"
#define CHAR_ARRAY_SIZE (3 * sizeof(int) + 2)

size_t compute_size(void) {
    return CHAR_ARRAY_SIZE;
}
"#;
    let m = parse_and_lower("c", src);
    let f = find_fn(&m, "compute_size");
    let saw_sizeof = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::SizeOf(MirType::Int {
                        bits: 32,
                        signed: true
                    }),
                    ..
                }
            )
        })
    });
    assert!(saw_sizeof, "expected SizeOf(int) from macro expansion");
}

#[test]
fn csharp_class_field_lowers_to_this_field() {
    let src = r#"
class Holder {
    private float dataBad;

    public float BadSink() {
        float d = dataBad;
        dataBad = d + 1.0f;
        return d;
    }
}
"#;
    let m = parse_and_lower("csharp", src);
    assert_eq!(m.classes.len(), 1);
    assert_eq!(m.classes[0].name, "Holder");

    let f = find_fn(&m, "Holder::BadSink");
    assert!(f.is_method);
    assert_eq!(f.params[0], LocalId(0));
    assert_eq!(f.locals[0].name, "this");

    let mut saw_field_read = false;
    let mut saw_field_write = false;
    for bb in &f.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign {
                    rvalue: Rvalue::Use(Operand::Copy(Place::Field { base, field })),
                    ..
                } if **base == Place::Local(LocalId(0)) && field == "dataBad" => {
                    saw_field_read = true;
                }
                MirInstKind::Store {
                    place: Place::Field { base, field },
                    ..
                } if **base == Place::Local(LocalId(0)) && field == "dataBad" => {
                    saw_field_write = true;
                }
                _ => {}
            }
        }
    }
    assert!(
        saw_field_read,
        "expected read of this.dataBad in {:#?}",
        f.blocks
    );
    assert!(
        saw_field_write,
        "expected store to this.dataBad in {:#?}",
        f.blocks
    );
}

#[test]
fn java_class_field_and_new_object() {
    let src = r#"
class Box {
    private int value;
    public Box(int v) {
        value = v;
    }
    public int get() {
        return value;
    }
}
class Main {
    public int run() {
        Box b = new Box(42);
        return b.get();
    }
}
"#;
    let m = parse_and_lower("java", src);
    let run = find_fn(&m, "Main::run");
    let saw_alloc = run.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::Alloc {
                        kind: AllocKind::Object,
                        class_name: Some(c),
                        ..
                    },
                    ..
                } if c == "Box"
            )
        })
    });
    let saw_ctor_call = run.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Call {
                    is_new: true,
                    callee: Callee::Method { .. },
                    ..
                }
            )
        })
    });
    assert!(saw_alloc, "expected Object Alloc for `new Box(42)`");
    assert!(saw_ctor_call, "expected constructor Call with is_new=true");
}

#[test]
fn php_class_construct_new_and_method_call() {
    let src = r#"<?php
class Input {
    private $val;
    public function __construct($v) {
        $this->val = $v;
    }
    public function getInput() {
        return $this->val;
    }
}
$temp = new Input("abc");
$out = $temp->getInput();
"#;
    let m = parse_and_lower("php", src);
    assert!(m.classes.iter().any(|c| c.name == "Input"));
    let ctor = find_fn(&m, "Input::__construct");
    assert!(ctor.is_constructor);
    let module_fn = find_fn(&m, "<module>");

    let saw_new = module_fn.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Call {
                    is_new: true,
                    callee: Callee::Method { method, .. },
                    ..
                } if method == "__construct"
            )
        })
    });
    let saw_get = module_fn.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Call {
                    is_new: false,
                    callee: Callee::Method { method, .. },
                    ..
                } if method == "getInput"
            )
        })
    });
    assert!(saw_new, "expected __construct call in <module>");
    assert!(saw_get, "expected getInput() method call in <module>");
}

#[test]
fn python_match_try_except_and_module_fn() {
    let src = r#"
def classify(x):
    try:
        match x:
            case 1:
                res = "one"
            case 2 | 3:
                res = "small"
            case _:
                res = "other"
    except ValueError as e:
        res = "err"
    finally:
        done = True
    return res

val = classify(2)
"#;
    let m = parse_and_lower("python", src);
    let f = find_fn(&m, "classify");
    assert!(f.blocks.len() >= 6);
    let mod_fn = find_fn(&m, "<module>");
    assert!(!mod_fn.blocks.is_empty());
}

#[test]
fn c_switch_fallthrough_and_default() {
    let src = r#"
int sw(int x) {
    int y = 0;
    switch (x) {
        case 1:
        case 2:
            y = 10;
            break;
        case 3:
            y = 20;
        default:
            y += 1;
            break;
    }
    return y;
}
"#;
    let m = parse_and_lower("c", src);
    let f = find_fn(&m, "sw");
    let branches = f
        .blocks
        .iter()
        .filter(|bb| matches!(bb.term, MirTerm::Branch { .. }))
        .count();
    assert!(branches >= 2, "expected switch comparison branches");
}

#[test]
fn c_function_pointer_indirect_call() {
    let src = r#"
void target_fn(int x) {}

void invoke(void (*cb)(int), int v) {
    cb(v);
    (*cb)(v);
}
"#;
    let m = parse_and_lower("c", src);
    let f = find_fn(&m, "invoke");
    let indirect_calls = f
        .blocks
        .iter()
        .flat_map(|bb| bb.insts.iter())
        .filter(|i| {
            matches!(
                i.kind,
                MirInstKind::Call {
                    callee: Callee::Indirect(_),
                    ..
                }
            )
        })
        .count();
    assert!(
        indirect_calls >= 2,
        "expected indirect calls for cb(v) and (*cb)(v), got {indirect_calls}; locals={:#?}, blocks={:#?}",
        f.locals,
        f.blocks
    );
}

#[test]
fn js_closure_template_ternary_and_destructure() {
    let src = r#"
function demo(prefix, flag) {
    const fn = (x) => `${prefix}:${x}`;
    const [a, b] = [1, 2];
    const picked = flag ? fn(a) : fn(b);
    return picked;
}
"#;
    let m = parse_and_lower("javascript", src);
    let f = find_fn(&m, "demo");
    // Closure lifted into sibling MirFn.
    assert!(
        m.functions
            .iter()
            .any(|lf| lf.qualified_name.contains("<closure#")),
        "expected lifted closure MirFn"
    );
    // Template literal lowered into StringConcat in closure.
    let closure_fn = m
        .functions
        .iter()
        .find(|lf| lf.qualified_name.contains("<closure#"))
        .unwrap();
    let has_concat = closure_fn.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::StringConcat(_),
                    ..
                }
            )
        })
    });
    assert!(has_concat, "expected StringConcat for template literal");
    // Closure call emits Indirect call.
    let has_indirect = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                i.kind,
                MirInstKind::Call {
                    callee: Callee::Indirect(_),
                    ..
                }
            )
        })
    });
    assert!(
        has_indirect,
        "expected Indirect call for closure local `fn`"
    );
}

#[test]
fn c_pointer_deref_store_and_sizeof_stack_array() {
    let src = r#"
size_t array_and_deref(int *p) {
    int arr[10] = {0};
    *p = 42;
    return sizeof(arr);
}
"#;
    let m = parse_and_lower("c", src);
    let f = find_fn(&m, "array_and_deref");
    let p_loc = f.locals.iter().find(|l| l.name == "p").expect("p param");

    let has_deref_store = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Store {
                    place: Place::Deref(inner),
                    value: Operand::ConstInt(42, _),
                } if **inner == Place::Local(p_loc.id)
            )
        })
    });
    assert!(
        has_deref_store,
        "expected Store to Deref(Local(p)) for `*p = 42`"
    );

    let returns_40 = f
        .blocks
        .iter()
        .any(|bb| matches!(&bb.term, MirTerm::Return(Some(Operand::ConstInt(40, _)), _)));
    assert!(returns_40, "expected `sizeof(arr)` to fold to ConstInt(40)");
}

#[test]
fn csharp_ref_and_out_params_lower_to_deref() {
    let src = r#"
class Ops {
    public void Update(out int x, ref int y) {
        x = 10;
        y = y + 1;
    }
}
"#;
    let m = parse_and_lower("csharp", src);
    let f = find_fn(&m, "Ops::Update");
    let x_loc = f.locals.iter().find(|l| l.name == "x").expect("x param");
    let y_loc = f.locals.iter().find(|l| l.name == "y").expect("y param");
    assert!(
        x_loc.is_ref_param,
        "out param `x` must be marked is_ref_param"
    );
    assert!(
        y_loc.is_ref_param,
        "ref param `y` must be marked is_ref_param"
    );

    let stores_x_deref = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Store {
                    place: Place::Deref(inner),
                    ..
                } if **inner == Place::Local(x_loc.id)
            )
        })
    });
    assert!(stores_x_deref, "expected Store to Deref(Local(x))");
}

#[test]
fn cpp_new_scalar_and_new_array_alloc_kinds() {
    let src = r#"
void allocs(int n) {
    int *one = new int(7);
    char *buf = new char[n];
}
"#;
    let m = parse_and_lower("cpp", src);
    let f = find_fn(&m, "allocs");
    let has_scalar = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::Alloc {
                        kind: AllocKind::NewScalar,
                        elem_bytes: 4,
                        ..
                    },
                    ..
                }
            )
        })
    });
    let has_array = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::Alloc {
                        kind: AllocKind::NewArray,
                        elem_bytes: 1,
                        ..
                    },
                    ..
                }
            )
        })
    });
    assert!(
        has_scalar,
        "expected AllocKind::NewScalar for `new int(7)` in {:#?}",
        f.blocks
    );
    assert!(
        has_array,
        "expected AllocKind::NewArray for `new char[n]` in {:#?}",
        f.blocks
    );
}
