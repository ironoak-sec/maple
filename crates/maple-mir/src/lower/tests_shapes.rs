//! Unit tests for the 4 upstream language-lowering shapes:
//! 1. Enhanced `for-each` loop element binding (`Place::Index { base, index: 0 }`)
//! 2. PHP / Ruby backtick shell-execution syntax (`` `...` `` -> `shell_exec(...)`)
//! 3. C++ `namespace Foo` free functions, `#define` / POSIX macros & stack-array init
//! 4. Pre/post `++`/`--` exact integer bit-width preservation (`i8`/`u8`/`i16`)

use ironoak_hir::{BinOp, HirExpr, HirFile, HirFn, HirParam, HirStmt, HirTarget, Span};

use crate::ir::{AllocKind, Callee, MirInstKind, MirType, Operand, Place, Rvalue};

use super::lower_hir_to_mir;
use super::tests::{find_fn, parse_and_lower, verify_module_invariants};

// =============================================================================
// Upstream Lowering Shape 1: Enhanced `for-each` Loop Element Binding
// =============================================================================

#[test]
fn foreach_loop_binds_element_via_index_zero_across_languages() {
    // Java enhanced-for over method return (`for (Cookie c : request.getCookies())`)
    let java_src = r#"
class Handler {
    void process(Request request) {
        for (Cookie c : request.getCookies()) {
            useCookie(c);
        }
    }
}
"#;
    let m_java = parse_and_lower("java", java_src);
    let f_java = find_fn(&m_java, "Handler::process");
    let c_loc = f_java
        .locals
        .iter()
        .find(|l| l.name == "c")
        .expect("enhanced-for var `c`");
    let java_binds_index_zero = f_java.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Use(Operand::Copy(Place::Index { index, .. })),
                } if *dest == c_loc.id && matches!(index.as_ref(), Operand::ConstInt(0, _))
            )
        })
    });
    assert!(
        java_binds_index_zero,
        "Java enhanced-for must bind `c` via Place::Index(_, 0); blocks={:#?}",
        f_java.blocks
    );

    // Python `for item in items:`
    let py_src = r#"
def scan(items):
    for item in items:
        sink(item)
"#;
    let m_py = parse_and_lower("python", py_src);
    let f_py = find_fn(&m_py, "scan");
    let items_loc = f_py
        .locals
        .iter()
        .find(|l| l.name == "items")
        .expect("items");
    let item_loc = f_py.locals.iter().find(|l| l.name == "item").expect("item");
    let py_binds_index_zero = f_py.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Use(Operand::Copy(Place::Index { base, index })),
                } if *dest == item_loc.id
                    && **base == Place::Local(items_loc.id)
                    && matches!(index.as_ref(), Operand::ConstInt(0, _))
            )
        })
    });
    assert!(
        py_binds_index_zero,
        "Python for-in must bind `item` via Place::Index(Local(items), 0); blocks={:#?}",
        f_py.blocks
    );

    // JS `for (const x of arr)`
    let js_src = r#"
function walk(arr) {
    for (const x of arr) {
        consume(x);
    }
}
"#;
    let m_js = parse_and_lower("javascript", js_src);
    let f_js = find_fn(&m_js, "walk");
    let arr_loc = f_js.locals.iter().find(|l| l.name == "arr").expect("arr");
    let x_loc = f_js.locals.iter().find(|l| l.name == "x").expect("x");
    let js_binds_index_zero = f_js.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Use(Operand::Copy(Place::Index { base, index })),
                } if *dest == x_loc.id
                    && **base == Place::Local(arr_loc.id)
                    && matches!(index.as_ref(), Operand::ConstInt(0, _))
            )
        })
    });
    assert!(
        js_binds_index_zero,
        "JS for-of must bind `x` via Place::Index(Local(arr), 0); blocks={:#?}",
        f_js.blocks
    );

    // C# `foreach (var elem in list)`
    let cs_src = r#"
class Runner {
    void Run(string[] items) {
        foreach (string elem in items) {
            Use(elem);
        }
    }
}
"#;
    let m_cs = parse_and_lower("csharp", cs_src);
    let f_cs = find_fn(&m_cs, "Runner::Run");
    let elem_loc = f_cs.locals.iter().find(|l| l.name == "elem").expect("elem");
    let cs_binds_index_zero = f_cs.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Use(Operand::Copy(Place::Index { index, .. })),
                } if *dest == elem_loc.id && matches!(index.as_ref(), Operand::ConstInt(0, _))
            )
        })
    });
    assert!(
        cs_binds_index_zero,
        "C# foreach must bind `elem` via Place::Index(_, 0); blocks={:#?}",
        f_cs.blocks
    );

    // Rust `for x in xs`
    let rs_src = r#"
fn iter_rs(xs: &[i32]) {
    for x in xs {
        sink(x);
    }
}
"#;
    let m_rs = parse_and_lower("rust", rs_src);
    let f_rs = find_fn(&m_rs, "iter_rs");
    let x_rs = f_rs.locals.iter().find(|l| l.name == "x").expect("x");
    let rs_binds_index_zero = f_rs.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Use(Operand::Copy(Place::Index { index, .. })),
                } if *dest == x_rs.id && matches!(index.as_ref(), Operand::ConstInt(0, _))
            )
        })
    });
    assert!(
        rs_binds_index_zero,
        "Rust for-in must bind `x` via Place::Index(_, 0); blocks={:#?}",
        f_rs.blocks
    );

    // Go `for _, v := range xs`
    let go_src = r#"
package main
func iterGo(xs []string) {
    for _, v := range xs {
        sink(v)
    }
}
"#;
    let m_go = parse_and_lower("go", go_src);
    let f_go = find_fn(&m_go, "iterGo");
    let v_go = f_go
        .locals
        .iter()
        .find(|l| l.name == "v")
        .unwrap_or_else(|| {
            panic!(
                "v not found; locals={:#?}, blocks={:#?}",
                f_go.locals, f_go.blocks
            )
        });
    let go_binds_index_zero = f_go.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Use(Operand::Copy(Place::Index { index, .. })),
                } if *dest == v_go.id && matches!(index.as_ref(), Operand::ConstInt(0, _))
            )
        })
    });
    assert!(
        go_binds_index_zero,
        "Go for-range must bind `v` via Place::Index(_, 0); blocks={:#?}",
        f_go.blocks
    );
}

#[test]
fn foreach_loop_non_place_iter_expr_spills_to_temp_local() {
    let hir = HirFile {
        language: "python",
        imports: Vec::new(),
        consts: Vec::new(),
        classes: Vec::new(),
        functions: vec![HirFn {
            name: "lit_loop".into(),
            class_name: None,
            params: Vec::new(),
            return_ty: None,
            annotations: Vec::new(),
            is_method: false,
            is_constructor: false,
            is_async: false,
            is_test: false,
            body: vec![HirStmt::Loop {
                init: None,
                cond: None,
                update: None,
                iter_var: Some(HirTarget::Ident("ch".into())),
                iter_expr: Some(HirExpr::Lit {
                    value: ironoak_hir::HirLiteral::Str("abc".into()),
                    span: Span::new(0, 5),
                }),
                body: Vec::new(),
                is_do_while: false,
                span: Span::new(0, 10),
            }],
            span: Span::new(0, 10),
        }],
        top_stmts: Vec::new(),
    };
    let m = lower_hir_to_mir(0, "t.py", &hir, "");
    verify_module_invariants(&m);
    let f = find_fn(&m, "lit_loop");
    let iter_loc = f
        .locals
        .iter()
        .find(|l| l.name.starts_with("_iter"))
        .expect("expected temp _iter local for non-place iter_expr");
    let ch_loc = f.locals.iter().find(|l| l.name == "ch").expect("ch local");
    let binds_from_iter_tmp = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Use(Operand::Copy(Place::Index { base, index })),
                } if *dest == ch_loc.id
                    && **base == Place::Local(iter_loc.id)
                    && matches!(index.as_ref(), Operand::ConstInt(0, _))
            )
        })
    });
    assert!(
        binds_from_iter_tmp,
        "expected `ch` to read Place::Index(Local(_iter), 0); blocks={:#?}",
        f.blocks
    );
}

// =============================================================================
// Upstream Lowering Shape 2: PHP / Ruby Backtick Shell-Execution Syntax
// =============================================================================

#[test]
fn php_and_ruby_backtick_raw_expr_lowers_to_shell_exec() {
    let php_hir = HirFile {
        language: "php",
        imports: Vec::new(),
        consts: Vec::new(),
        classes: Vec::new(),
        functions: vec![HirFn {
            name: "run_php".into(),
            class_name: None,
            params: vec![HirParam {
                name: "$cmd".into(),
                ty: None,
                default: None,
                annotations: Vec::new(),
                span: Span::new(0, 4),
            }],
            return_ty: None,
            annotations: Vec::new(),
            is_method: false,
            is_constructor: false,
            is_async: false,
            is_test: false,
            body: vec![
                HirStmt::Expr {
                    expr: HirExpr::Raw {
                        text: "`id`".into(),
                        span: Span::new(5, 9),
                    },
                    span: Span::new(5, 9),
                },
                HirStmt::Expr {
                    expr: HirExpr::Raw {
                        text: "`ls $cmd`".into(),
                        span: Span::new(10, 19),
                    },
                    span: Span::new(10, 19),
                },
            ],
            span: Span::new(0, 20),
        }],
        top_stmts: Vec::new(),
    };
    let m_php = lower_hir_to_mir(0, "t.php", &php_hir, "");
    verify_module_invariants(&m_php);
    let f_php = find_fn(&m_php, "run_php");

    let mut saw_lit_shell = false;
    let mut saw_interp_concat = false;
    let mut saw_interp_shell = false;
    for bb in &f_php.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign {
                    rvalue: Rvalue::StringConcat(parts),
                    ..
                } if parts.len() == 2 => {
                    saw_interp_concat = true;
                }
                MirInstKind::Call {
                    callee: Callee::Direct(name),
                    args,
                    is_new: false,
                    ..
                } if name == "shell_exec" => {
                    if matches!(args.first(), Some(Operand::ConstStr(s)) if s == "id") {
                        saw_lit_shell = true;
                    } else if matches!(args.first(), Some(Operand::Copy(Place::Local(_)))) {
                        saw_interp_shell = true;
                    }
                }
                _ => {}
            }
        }
    }
    assert!(
        saw_lit_shell,
        "expected shell_exec(\"id\") for literal backtick"
    );
    assert!(
        saw_interp_concat && saw_interp_shell,
        "expected StringConcat + shell_exec(tmp) for interpolated PHP backtick; blocks={:#?}",
        f_php.blocks
    );

    // Ruby `#{cmd}` interpolation inside backticks.
    let rb_hir = HirFile {
        language: "ruby",
        imports: Vec::new(),
        consts: Vec::new(),
        classes: Vec::new(),
        functions: vec![HirFn {
            name: "run_rb".into(),
            class_name: None,
            params: vec![HirParam {
                name: "cmd".into(),
                ty: None,
                default: None,
                annotations: Vec::new(),
                span: Span::new(0, 3),
            }],
            return_ty: None,
            annotations: Vec::new(),
            is_method: false,
            is_constructor: false,
            is_async: false,
            is_test: false,
            body: vec![HirStmt::Expr {
                expr: HirExpr::Raw {
                    text: "`cat #{cmd}`".into(),
                    span: Span::new(4, 16),
                },
                span: Span::new(4, 16),
            }],
            span: Span::new(0, 17),
        }],
        top_stmts: Vec::new(),
    };
    let m_rb = lower_hir_to_mir(0, "t.rb", &rb_hir, "");
    verify_module_invariants(&m_rb);
    let f_rb = find_fn(&m_rb, "run_rb");
    let saw_rb_shell = f_rb.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Call {
                    callee: Callee::Direct(name),
                    is_new: false,
                    ..
                } if name == "shell_exec"
            )
        })
    });
    assert!(saw_rb_shell, "expected shell_exec call for Ruby backticks");

    // End-to-end parsed PHP backtick expression.
    let php_src = r#"<?php
function run($cmd) {
    $out = `ls $cmd`;
    return $out;
}
"#;
    let m_e2e = parse_and_lower("php", php_src);
    let f_e2e = find_fn(&m_e2e, "run");
    let saw_e2e_shell = f_e2e.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Call {
                    callee: Callee::Direct(name),
                    is_new: false,
                    ..
                } if name == "shell_exec"
            )
        })
    });
    assert!(
        saw_e2e_shell,
        "expected parsed PHP backticks to lower to shell_exec; blocks={:#?}",
        f_e2e.blocks
    );
}

// =============================================================================
// Upstream Lowering Shape 3: C++ `namespace Foo` & Stack Array Macro Expansion
// =============================================================================

#[test]
fn cpp_namespace_functions_are_free_and_expand_macros_and_stack_arrays() {
    let src = r#"
#define FOPEN fopen
#define BASEPATH "/tmp/"

namespace MyService {
    void open_file(int flag) {
        char dataBuffer[FILENAME_MAX] = BASEPATH;
        char *data = dataBuffer;
        FOPEN(data, "r");
    }
}
"#;
    let m = parse_and_lower("cpp", src);
    let f = find_fn(&m, "open_file");
    assert!(
        !f.is_method,
        "C++ namespace function MUST have is_method == false; got {f:#?}"
    );
    assert!(
        !f.locals.iter().any(|l| l.name == "this"),
        "C++ namespace function MUST NOT synthesize implicit `this`; locals={:#?}",
        f.locals
    );
    assert_eq!(
        f.params.len(),
        1,
        "C++ namespace function param count must match explicit params only"
    );
    assert_eq!(f.locals[f.params[0].index()].name, "flag");

    let buf_loc = f
        .locals
        .iter()
        .find(|l| l.name == "dataBuffer")
        .expect("dataBuffer local");
    assert_eq!(buf_loc.stack_array_len, Some(4096));

    let mut saw_stack_alloc = false;
    let mut saw_basepath_init = false;
    let mut saw_fopen_call = false;
    for bb in &f.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign {
                    dest,
                    rvalue:
                        Rvalue::Alloc {
                            kind: AllocKind::Stack,
                            count: Operand::ConstInt(4096, _),
                            elem_bytes: 1,
                            class_name: None,
                        },
                } if *dest == buf_loc.id => {
                    saw_stack_alloc = true;
                }
                MirInstKind::Store {
                    place: Place::Deref(inner),
                    value: Operand::ConstStr(s),
                } if **inner == Place::Local(buf_loc.id) && s == "/tmp/" => {
                    saw_basepath_init = true;
                }
                MirInstKind::Call {
                    callee: Callee::Direct(name),
                    ..
                } if name == "fopen" => {
                    saw_fopen_call = true;
                }
                _ => {}
            }
        }
    }
    assert!(
        saw_stack_alloc,
        "expected Stack Alloc(4096, 1) for char dataBuffer[FILENAME_MAX]; blocks={:#?}",
        f.blocks
    );
    assert!(
        saw_basepath_init,
        "expected Deref(Local(dataBuffer)) = \"/tmp/\" from BASEPATH; blocks={:#?}",
        f.blocks
    );
    assert!(
        saw_fopen_call,
        "expected FOPEN -> fopen direct call expansion; blocks={:#?}",
        f.blocks
    );

    // Also verify HirClass-encoded C++ namespace directly.
    let ns_src = "namespace Alpha { void helper(int x) { } }";
    let ns_hir = HirFile {
        language: "cpp",
        imports: Vec::new(),
        consts: Vec::new(),
        classes: vec![ironoak_hir::HirClass {
            name: "Alpha".into(),
            bases: Vec::new(),
            fields: Vec::new(),
            methods: vec![HirFn {
                name: "helper".into(),
                class_name: Some("Alpha".into()),
                params: vec![HirParam {
                    name: "x".into(),
                    ty: Some("int".into()),
                    default: None,
                    annotations: Vec::new(),
                    span: Span::new(30, 35),
                }],
                return_ty: Some("void".into()),
                annotations: Vec::new(),
                is_method: true,
                is_constructor: false,
                is_async: false,
                is_test: false,
                body: Vec::new(),
                span: Span::new(18, 40),
            }],
            annotations: Vec::new(),
            span: Span::new(0, ns_src.len() as u32),
        }],
        functions: Vec::new(),
        top_stmts: Vec::new(),
    };
    let m_ns = lower_hir_to_mir(0, "ns.cpp", &ns_hir, ns_src);
    verify_module_invariants(&m_ns);
    let f_ns = find_fn(&m_ns, "Alpha::helper");
    assert!(!f_ns.is_method);
    assert!(!f_ns.locals.iter().any(|l| l.name == "this"));
    assert_eq!(f_ns.params.len(), 1);
    assert_eq!(f_ns.locals[f_ns.params[0].index()].name, "x");
}

#[test]
fn c_stack_array_with_unknown_non_numeric_identifier_size_still_emits_stack_alloc() {
    let src = r#"
#define PREFIX "/var/"
void init_buf(void) {
    char buf[EXTERNAL_MAX_LEN] = PREFIX;
    char *p = buf;
}
"#;
    let m = parse_and_lower("c", src);
    let f = find_fn(&m, "init_buf");
    let buf = f.locals.iter().find(|l| l.name == "buf").expect("buf");
    let has_alloc = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Alloc {
                        kind: AllocKind::Stack,
                        elem_bytes: 1,
                        class_name: None,
                        ..
                    },
                } if *dest == buf.id
            )
        })
    });
    let has_init = f.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Store {
                    place: Place::Deref(inner),
                    value: Operand::ConstStr(s),
                } if **inner == Place::Local(buf.id) && s == "/var/"
            )
        })
    });
    assert!(
        has_alloc,
        "expected Stack Alloc even for unknown macro size"
    );
    assert!(
        has_init,
        "expected Deref(Local(buf)) string init from PREFIX"
    );
}

// =============================================================================
// Upstream Lowering Shape 4: Pre/Post `++`/`--` Exact Integer Bit-Width Preservation
// =============================================================================

#[test]
fn inc_dec_preserves_exact_mir_type_across_java_csharp_c_js() {
    // Java `byte` (signed i8) and `short` (signed i16)
    let java_src = r#"
class Overflow {
    void check() {
        byte b = 127;
        b++;
        --b;
        short s = 32767;
        ++s;
        s--;
    }
}
"#;
    let m_java = parse_and_lower("java", java_src);
    let f_java = find_fn(&m_java, "Overflow::check");
    let b_loc = f_java.locals.iter().find(|l| l.name == "b").expect("b");
    let s_loc = f_java.locals.iter().find(|l| l.name == "s").expect("s");
    assert_eq!(
        b_loc.ty,
        MirType::Int {
            bits: 8,
            signed: true
        },
        "Java `byte` MUST be signed i8"
    );
    assert_eq!(
        s_loc.ty,
        MirType::Int {
            bits: 16,
            signed: true
        },
        "Java `short` MUST be signed i16"
    );

    let saw_java_i8_add = f_java.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::BinaryOp {
                        op: BinOp::Add,
                        ty: MirType::Int {
                            bits: 8,
                            signed: true
                        },
                        ..
                    },
                    ..
                }
            )
        })
    });
    let saw_java_i8_sub = f_java.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::BinaryOp {
                        op: BinOp::Sub,
                        ty: MirType::Int {
                            bits: 8,
                            signed: true
                        },
                        ..
                    },
                    ..
                }
            )
        })
    });
    let saw_java_i16_add = f_java.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::BinaryOp {
                        op: BinOp::Add,
                        ty: MirType::Int {
                            bits: 16,
                            signed: true
                        },
                        ..
                    },
                    ..
                }
            )
        })
    });
    assert!(
        saw_java_i8_add,
        "expected BinaryOp::Add with i8 for Java b++"
    );
    assert!(
        saw_java_i8_sub,
        "expected BinaryOp::Sub with i8 for Java --b"
    );
    assert!(
        saw_java_i16_add,
        "expected BinaryOp::Add with i16 for Java ++s"
    );

    // C# `byte` (unsigned u8) and `sbyte` (signed i8)
    let cs_src = r#"
class CsOverflow {
    void Check() {
        byte ub = 255;
        ub++;
        sbyte sb = -128;
        sb--;
    }
}
"#;
    let m_cs = parse_and_lower("csharp", cs_src);
    let f_cs = find_fn(&m_cs, "CsOverflow::Check");
    let ub_loc = f_cs.locals.iter().find(|l| l.name == "ub").expect("ub");
    let sb_loc = f_cs.locals.iter().find(|l| l.name == "sb").expect("sb");
    assert_eq!(
        ub_loc.ty,
        MirType::Int {
            bits: 8,
            signed: false
        },
        "C# `byte` MUST be unsigned u8"
    );
    assert_eq!(
        sb_loc.ty,
        MirType::Int {
            bits: 8,
            signed: true
        },
        "C# `sbyte` MUST be signed i8"
    );
    let saw_cs_u8_add = f_cs.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::BinaryOp {
                        op: BinOp::Add,
                        ty: MirType::Int {
                            bits: 8,
                            signed: false
                        },
                        ..
                    },
                    ..
                }
            )
        })
    });
    let saw_cs_i8_sub = f_cs.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::BinaryOp {
                        op: BinOp::Sub,
                        ty: MirType::Int {
                            bits: 8,
                            signed: true
                        },
                        ..
                    },
                    ..
                }
            )
        })
    });
    assert!(saw_cs_u8_add, "expected BinaryOp::Add with u8 for C# ub++");
    assert!(saw_cs_i8_sub, "expected BinaryOp::Sub with i8 for C# sb--");

    // C `short` (i16) and `unsigned char` (u8)
    let c_src = r#"
void inc_c(void) {
    short s = 32767;
    s++;
    unsigned char uc = 0;
    --uc;
}
"#;
    let m_c = parse_and_lower("c", c_src);
    let f_c = find_fn(&m_c, "inc_c");
    let saw_c_i16_add = f_c.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::BinaryOp {
                        op: BinOp::Add,
                        ty: MirType::Int {
                            bits: 16,
                            signed: true
                        },
                        ..
                    },
                    ..
                }
            )
        })
    });
    let saw_c_u8_sub = f_c.blocks.iter().any(|bb| {
        bb.insts.iter().any(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::BinaryOp {
                        op: BinOp::Sub,
                        ty: MirType::Int {
                            bits: 8,
                            signed: false
                        },
                        ..
                    },
                    ..
                }
            )
        })
    });
    assert!(saw_c_i16_add, "expected BinaryOp::Add with i16 for C s++");
    assert!(saw_c_u8_sub, "expected BinaryOp::Sub with u8 for C --uc");

    // JS `x++`, `++x`, `x--`, `--x`
    let js_src = r#"
function incJs() {
    let n = 10;
    n++;
    ++n;
    n--;
    --n;
    return n;
}
"#;
    let m_js = parse_and_lower("javascript", js_src);
    let f_js = find_fn(&m_js, "incJs");
    let js_add_count = f_js
        .blocks
        .iter()
        .flat_map(|bb| bb.insts.iter())
        .filter(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::BinaryOp { op: BinOp::Add, .. },
                    ..
                }
            )
        })
        .count();
    let js_sub_count = f_js
        .blocks
        .iter()
        .flat_map(|bb| bb.insts.iter())
        .filter(|i| {
            matches!(
                &i.kind,
                MirInstKind::Assign {
                    rvalue: Rvalue::BinaryOp { op: BinOp::Sub, .. },
                    ..
                }
            )
        })
        .count();
    assert!(js_add_count >= 2, "expected Add ops for JS n++ and ++n");
    assert!(js_sub_count >= 2, "expected Sub ops for JS n-- and --n");
}
