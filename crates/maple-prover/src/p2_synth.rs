//! Primitive 2 Synthesizer: Concrete C/C++ Typestate Lifecycle Traces -> Typestate-Machine-Oracle.
//!
//! Strictly gated by `LangSpec::has_manual_memory` (runs only on C/C++, never on
//! memory-safe managed languages like Python/JS/Java/Go/Rust).

use std::collections::{HashMap, HashSet};

use ironoak_hir::{BinOp, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, UnaryOp};
use maple_core::{LangSpec, PathStep, WitnessInput};
use maple_graph::{GraphFile, ResolvedEntry};
use maple_oracle::p2::{TypestateEvent, verify_p2_trace};

use crate::{ProveCtx, callee_leaf};

#[derive(Clone, Default)]
struct P2State {
    /// Concrete trace built along the current execution path `pi`.
    events: Vec<TypestateEvent>,
    steps: Vec<PathStep>,
    /// Variables allocated via `malloc`/`calloc`/`realloc` that have not yet been null-checked.
    unguarded_allocs: HashMap<String, (u32, String)>,
    /// Variables explicitly checked non-null along this path.
    null_guarded: HashSet<String>,
}

pub(crate) fn prove_p2_entry(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    hir_fn: &HirFn,
    spec: LangSpec,
    ctx: &mut ProveCtx,
) {
    let mut st = P2State::default();
    st.steps.push(PathStep {
        file: gf.path.clone(),
        line: resolved.entry.line,
        description: format!("Enter C boundary `{}`", resolved.entry.function),
        snippet: gf.line_text(resolved.entry.line).trim().to_string(),
    });

    walk_stmts(gf, resolved, &hir_fn.body, spec, &mut st, ctx);
}

fn walk_stmts(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    stmts: &[HirStmt],
    spec: LangSpec,
    st: &mut P2State,
    ctx: &mut ProveCtx,
) {
    for stmt in stmts {
        match stmt {
            HirStmt::VarDecl {
                target: HirTarget::Ident(var),
                ty,
                init,
                span,
                ..
            } => {
                let line = gf.line_of(span.start);
                match init {
                    Some(expr) => {
                        check_expr_reads_derefs(gf, resolved, expr, line, spec, st, ctx);
                        record_alloc_or_init(gf, var, expr, line, st);
                    }
                    None => {
                        // Uninitialized scalar declaration (skip arrays like `char buf[64]`
                        // or structs initialized via pointer/memset).
                        let line_txt = gf.line_text(line);
                        let is_array = line_txt.contains('[') && line_txt.contains(']');
                        let is_scalar = ty.as_deref().is_some_and(|t| {
                            let lo = t.to_ascii_lowercase();
                            !lo.contains("struct") && !lo.contains('[')
                        });
                        if !is_array && is_scalar {
                            st.events.push(TypestateEvent::DeclareUninit {
                                var: var.clone(),
                                line,
                            });
                            st.steps.push(PathStep {
                                file: gf.path.clone(),
                                line,
                                description: format!("Declare uninitialized `{var}`"),
                                snippet: line_txt.trim().to_string(),
                            });
                        }
                    }
                }
            }
            HirStmt::Assign {
                target,
                value,
                span,
                ..
            } => {
                let line = gf.line_of(span.start);
                check_expr_reads_derefs(gf, resolved, value, line, spec, st, ctx);
                match target {
                    HirTarget::Ident(var) => {
                        let span_text = gf
                            .source
                            .get(span.start as usize..(span.end as usize).min(gf.source.len()))
                            .unwrap_or("")
                            .trim_start();
                        if span_text.starts_with('*') {
                            // `*p = val` dereferences pointer `p` rather than rebinding `p`!
                            emit_deref_and_check(gf, resolved, var, line, spec, st, ctx);
                        } else if is_null_literal(value) {
                            // Defensive `p = NULL` after `free(p)` clears freed state
                            // (`free(NULL)` is a legal no-op in ISO C).
                            st.events.push(TypestateEvent::Init {
                                var: var.clone(),
                                line,
                            });
                            st.unguarded_allocs.remove(var);
                        } else {
                            record_alloc_or_init(gf, var, value, line, st);
                        }
                    }
                    HirTarget::Field { base, .. } | HirTarget::Index { base, .. } => {
                        if let Some(ptr) = deref_target_var(base) {
                            emit_deref_and_check(gf, resolved, &ptr, line, spec, st, ctx);
                        }
                    }
                    _ => {}
                }
            }
            HirStmt::Expr { expr, span } => {
                let line = gf.line_of(span.start);
                handle_expr_stmt(gf, resolved, expr, line, spec, st, ctx);
            }
            HirStmt::Return {
                value: Some(expr),
                span,
            } => {
                let line = gf.line_of(span.start);
                check_expr_reads_derefs(gf, resolved, expr, line, spec, st, ctx);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let null_check = extract_null_guard(cond);
                let then_exits = then_body
                    .iter()
                    .any(|s| matches!(s, HirStmt::Return { .. }));
                let else_exits = else_body
                    .iter()
                    .any(|s| matches!(s, HirStmt::Return { .. }));

                let mut then_st = st.clone();
                if let Some((ref v, true)) = null_check {
                    // `if (p != NULL) { ... }`
                    then_st.null_guarded.insert(v.clone());
                    then_st.unguarded_allocs.remove(v);
                }
                walk_stmts(gf, resolved, then_body, spec, &mut then_st, ctx);

                let mut else_st = st.clone();
                if let Some((ref v, false)) = null_check {
                    // `if (p == NULL) { ... } else { /* non-null */ }`
                    else_st.null_guarded.insert(v.clone());
                    else_st.unguarded_allocs.remove(v);
                }
                walk_stmts(gf, resolved, else_body, spec, &mut else_st, ctx);

                // Post-dominating `if (!p) return;` proves `p != NULL` for all later lines!
                if then_exits && let Some((v, false)) = null_check {
                    st.null_guarded.insert(v.clone());
                    st.unguarded_allocs.remove(&v);
                } else if else_exits && let Some((v, true)) = null_check {
                    st.null_guarded.insert(v.clone());
                    st.unguarded_allocs.remove(&v);
                }
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                let mut inner = st.clone();
                walk_stmts(gf, resolved, body, spec, &mut inner, ctx);
            }
            _ => {}
        }
    }
}

fn record_alloc_or_init(gf: &GraphFile, var: &str, expr: &HirExpr, line: u32, st: &mut P2State) {
    let snippet = gf.line_text(line).trim().to_string();
    if let Some(alloc_call) = alloc_call_name(expr) {
        st.events.push(TypestateEvent::Alloc {
            var: var.to_string(),
            line,
        });
        st.unguarded_allocs
            .insert(var.to_string(), (line, alloc_call.to_string()));
        st.null_guarded.remove(var);
        st.steps.push(PathStep {
            file: gf.path.clone(),
            line,
            description: format!("Allocate `{var}` via `{alloc_call}()`"),
            snippet,
        });
    } else {
        st.events.push(TypestateEvent::Init {
            var: var.to_string(),
            line,
        });
        st.unguarded_allocs.remove(var);
    }
}

fn handle_expr_stmt(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    expr: &HirExpr,
    line: u32,
    spec: LangSpec,
    st: &mut P2State,
    ctx: &mut ProveCtx,
) {
    // Handle `*p = val` lowered as `AssignExpr { target: ... }` or `Call { callee: free }`.
    match expr {
        HirExpr::Call { callee, args, .. } => {
            let leaf = callee_leaf(callee);
            if leaf == "free"
                && let Some(first) = args.first()
                && let HirExpr::Ident { name, .. } = &first.value
            {
                let snippet = gf.line_text(line).trim().to_string();
                st.events.push(TypestateEvent::Free {
                    var: name.clone(),
                    line,
                });
                st.steps.push(PathStep {
                    file: gf.path.clone(),
                    line,
                    description: format!("Free `{name}`"),
                    snippet: snippet.clone(),
                });
                let input = WitnessInput::ConcreteValue {
                    param: resolved.entry.source_expr.clone(),
                    value: format!("trigger free({name})"),
                };
                // Only count as a candidate if this could be a second free.
                let free_count = st
                    .events
                    .iter()
                    .filter(|e| matches!(e, TypestateEvent::Free { var, .. } if var == name))
                    .count();
                if free_count >= 2 {
                    let w = verify_p2_trace(
                        spec,
                        resolved.entry.clone(),
                        st.steps.clone(),
                        input,
                        &st.events,
                    );
                    ctx.record_result(&gf.path, line, snippet, w);
                }
                return;
            }
            if matches!(leaf, "memcpy" | "memset" | "strcpy" | "strncpy")
                && let Some(first) = args.first()
                && let HirExpr::Ident { name, .. } = &first.value
            {
                emit_deref_and_check(gf, resolved, name, line, spec, st, ctx);
            }
            for a in args {
                check_expr_reads_derefs(gf, resolved, &a.value, line, spec, st, ctx);
            }
        }
        HirExpr::AssignExpr { target, value, .. } => {
            check_expr_reads_derefs(gf, resolved, value, line, spec, st, ctx);
            match target {
                HirTarget::Field { base, .. } | HirTarget::Index { base, .. } => {
                    if let Some(ptr) = deref_target_var(base) {
                        emit_deref_and_check(gf, resolved, &ptr, line, spec, st, ctx);
                    }
                }
                _ => {}
            }
        }
        _ => check_expr_reads_derefs(gf, resolved, expr, line, spec, st, ctx),
    }
}

fn check_expr_reads_derefs(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    expr: &HirExpr,
    line: u32,
    spec: LangSpec,
    st: &mut P2State,
    ctx: &mut ProveCtx,
) {
    match expr {
        HirExpr::Deref { expr: inner, .. } => {
            if let Some(ptr) = deref_target_var(inner) {
                emit_deref_and_check(gf, resolved, &ptr, line, spec, st, ctx);
            }
        }
        HirExpr::Index { base, index, .. } => {
            if let Some(ptr) = deref_target_var(base) {
                emit_deref_and_check(gf, resolved, &ptr, line, spec, st, ctx);
            }
            check_expr_reads_derefs(gf, resolved, index, line, spec, st, ctx);
        }
        HirExpr::Field { base, .. } => {
            if let Some(ptr) = deref_target_var(base) {
                emit_deref_and_check(gf, resolved, &ptr, line, spec, st, ctx);
            }
        }
        HirExpr::Ident { name, .. } => {
            // Check concrete uninitialized read only if `name` was declared uninit.
            let is_uninit = st.events.iter().rev().find_map(|ev| match ev {
                TypestateEvent::DeclareUninit { var, .. } if var == name => Some(true),
                TypestateEvent::Init { var, .. } | TypestateEvent::Alloc { var, .. }
                    if var == name =>
                {
                    Some(false)
                }
                _ => None,
            });
            if is_uninit == Some(true) {
                let snippet = gf.line_text(line).trim().to_string();
                let mut trace = st.events.clone();
                trace.push(TypestateEvent::Read {
                    var: name.clone(),
                    line,
                });
                let mut steps = st.steps.clone();
                steps.push(PathStep {
                    file: gf.path.clone(),
                    line,
                    description: format!("Read uninitialized `{name}`"),
                    snippet: snippet.clone(),
                });
                let input = WitnessInput::ConcreteValue {
                    param: name.clone(),
                    value: "<uninitialized stack bytes>".to_string(),
                };
                let w = verify_p2_trace(spec, resolved.entry.clone(), steps, input, &trace);
                ctx.record_result(&gf.path, line, snippet, w);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            check_expr_reads_derefs(gf, resolved, left, line, spec, st, ctx);
            check_expr_reads_derefs(gf, resolved, right, line, spec, st, ctx);
        }
        HirExpr::Unary { operand, .. } => {
            check_expr_reads_derefs(gf, resolved, operand, line, spec, st, ctx);
        }
        HirExpr::Call { args, .. } => {
            for a in args {
                check_expr_reads_derefs(gf, resolved, &a.value, line, spec, st, ctx);
            }
        }
        _ => {}
    }
}

fn emit_deref_and_check(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    ptr: &str,
    line: u32,
    spec: LangSpec,
    st: &mut P2State,
    ctx: &mut ProveCtx,
) {
    let snippet = gf.line_text(line).trim().to_string();

    // Case A: Was `ptr` freed along this path? -> Check UAF in oracle!
    let is_freed = st.events.iter().rev().find_map(|ev| match ev {
        TypestateEvent::Free { var, .. } if var == ptr => Some(true),
        TypestateEvent::Alloc { var, .. } | TypestateEvent::Init { var, .. } if var == ptr => {
            Some(false)
        }
        _ => None,
    });
    if is_freed == Some(true) {
        let mut trace = st.events.clone();
        trace.push(TypestateEvent::Deref {
            var: ptr.to_string(),
            line,
        });
        let mut steps = st.steps.clone();
        steps.push(PathStep {
            file: gf.path.clone(),
            line,
            description: format!("Dereference `{ptr}` after free"),
            snippet: snippet.clone(),
        });
        let input = WitnessInput::ConcreteValue {
            param: resolved.entry.source_expr.clone(),
            value: format!("deref freed `{ptr}`"),
        };
        let w = verify_p2_trace(spec, resolved.entry.clone(), steps, input, &trace);
        ctx.record_result(&gf.path, line, snippet, w);
        return;
    }

    // Case B: Was `ptr` allocated by `malloc`/`calloc` without a dominating NULL check?
    if let Some((alloc_line, alloc_call)) = st.unguarded_allocs.get(ptr).cloned()
        && !st.null_guarded.contains(ptr)
    {
        let trace = vec![
            TypestateEvent::AllocMaybeNull {
                var: ptr.to_string(),
                line: alloc_line,
                injected_null: true,
            },
            TypestateEvent::Deref {
                var: ptr.to_string(),
                line,
            },
        ];
        let mut steps = st.steps.clone();
        steps.push(PathStep {
            file: gf.path.clone(),
            line,
            description: format!("Dereference `{ptr}` without NULL check"),
            snippet: snippet.clone(),
        });
        let input = WitnessInput::FailureInjection {
            call: format!("{alloc_call}()"),
            injected_return: "NULL".to_string(),
        };
        let w = verify_p2_trace(spec, resolved.entry.clone(), steps, input, &trace);
        ctx.record_result(&gf.path, line, snippet, w);
        // Only report the first unguarded deref per allocation.
        st.unguarded_allocs.remove(ptr);
    }
}

fn alloc_call_name(expr: &HirExpr) -> Option<&'static str> {
    match expr {
        HirExpr::Call { callee, .. } => match callee_leaf(callee) {
            "malloc" => Some("malloc"),
            "calloc" => Some("calloc"),
            "realloc" => Some("realloc"),
            "strdup" => Some("strdup"),
            _ => None,
        },
        HirExpr::Cast { expr: inner, .. } => alloc_call_name(inner),
        _ => None,
    }
}

fn deref_target_var(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Deref { expr: inner, .. } => deref_target_var(inner),
        _ => None,
    }
}

fn is_null_literal(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Null | HirLiteral::Int(0),
            ..
        } => true,
        HirExpr::Ident { name, .. } => name == "NULL" || name == "nullptr",
        _ => false,
    }
}

/// Extracts `(var, true_means_non_null)` from `if (!p)`, `if (p == NULL)`, `if (p != NULL)`, `if (p)`.
fn extract_null_guard(cond: &HirExpr) -> Option<(String, bool)> {
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            if let HirExpr::Ident { name, .. } = operand.as_ref() {
                return Some((name.clone(), false));
            }
            None
        }
        HirExpr::Ident { name, .. } => Some((name.clone(), true)),
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } => {
            if let HirExpr::Ident { name, .. } = left.as_ref()
                && is_null_literal(right)
            {
                return Some((name.clone(), false));
            }
            if let HirExpr::Ident { name, .. } = right.as_ref()
                && is_null_literal(left)
            {
                return Some((name.clone(), false));
            }
            None
        }
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => {
            if let HirExpr::Ident { name, .. } = left.as_ref()
                && is_null_literal(right)
            {
                return Some((name.clone(), true));
            }
            if let HirExpr::Ident { name, .. } = right.as_ref()
                && is_null_literal(left)
            {
                return Some((name.clone(), true));
            }
            None
        }
        _ => None,
    }
}
