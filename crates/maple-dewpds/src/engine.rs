//! Layer A + Layer B + Layer C Dual-Approximation Epistemic WPDS Engine (Zero Execution!).
//!
//! - Dual-Approximation intervals `(I_under, I_over)` + $O(1)$ ascending/descending Hoare loops
//! - Correlated Guard Disjuncts (`S_guard`, `K <= 4`) preserving sequential correlated branches
//! - Mutual-exclusivity C `#ifdef/#else` arm branching
//! - Strict Closed-Function C `uninit_read` Gate
//! - Round 7 Host Language Type Contracts: Go `(T, error)` channel & Explicit Typed Nullables
//! - Layer B Epistemic Belief Ghost Lattice (`Ax1a`–`Ax6b`)
//! - Layer C 32-bit Dual-Alphabet CSMI (`M1`/`M2a`/`M2b`/`M3`/`M4+`) & Tier-1 Wire Oracles

use std::collections::{BTreeMap, BTreeSet};

use ironoak_hir::{
    AssignOp, BinOp, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, HirTemplatePart, HirType,
    HirTypeKind, IntOverflowBehavior, SizeOfOperand, Span, UnaryOp, parse_type,
};
use maple_core::axioms::{
    is_c_alloc, is_c_free, is_c_noreturn, is_null_ident, is_receiver_ident, is_std_program_entry,
    parse_c_limit_const,
};
use maple_core::{AnalysisLayer, GraphFile, HeaderTable, ScanConfig, ViolationKind};

use crate::csmi::{
    apply_brace_template, apply_format_dict, apply_format_template, check_html_template_breakout,
    check_php_html_echo, check_shell_template_breakout, check_sql_template_breakout,
};
use crate::domain::{
    AbstractVal, AllocOrigin, CharSet, DualAlphabet, DualInterval, Env, GuardWorld, INF, Interval,
    MAX_GUARD_WORLDS, NEG_INF, Provenance, StringTemplate, Typestate, join_var_maps,
};
use crate::epistemic::{
    RawFinding, check_ax1_partial_index_guard, check_ax2_bitwise_null_guard,
    check_ax3_sibling_null_asymmetry, check_ax4_vacuous_guard, check_ax5a_mul_overflow,
    check_ax6_div_zero, expr_key, is_null_lit,
};
use crate::preproc::{MacroTable, MacroVal};
use crate::pure_lang_cwes::{
    check_fn_ptr_type_mismatch, check_unconditional_assert_zero,
    check_variadic_format_polymorphism, run_structural_layer_a_checks,
};
use crate::summary::{CondReturnKind, SummaryTable, WorkspaceSummary};
use crate::tier1_oracles::{
    check_http_header_key_value, check_http_header_template, check_jca_cipher_transform_literal,
    check_ldap_filter_breakout, check_pem_private_key_literal, check_xpath_predicate_breakout,
};

/// Pure host-language syntax/spec tokens (ISO C, Go, JLS §4.2.1/§10.7, ECMA-334 §8.3.6/§17.2).
const C_KW_VOLATILE: &[u8] = b"volatile";
const C_KW_UNION: &[u8] = b"union";
const C_KW_ASSERT: &[u8] = b"assert";
const GO_KW_PANIC: &[u8] = b"panic";
const JAVA_ARR_LEN: &[u8] = b"length";
const CS_ARR_LEN: &[u8] = b"Length";
const CS_PROP_HAS_VALUE: &[u8] = b"HasValue";
const JAVA_MAX_VAL: &[u8] = b"MAX_VALUE";
const JAVA_MIN_VAL: &[u8] = b"MIN_VALUE";
const CS_MAX_VAL: &[u8] = b"MaxValue";
const CS_MIN_VAL: &[u8] = b"MinValue";
const TY_BYTE_U: &[u8] = b"Byte";
const TY_SHORT_U: &[u8] = b"Short";
const TY_INTEGER_U: &[u8] = b"Integer";
const TY_LONG_U: &[u8] = b"Long";
const TY_SBYTE_L: &[u8] = b"sbyte";
const TY_SHORT_L: &[u8] = b"short";
const TY_INT_L: &[u8] = b"int";
const TY_LONG_L: &[u8] = b"long";
const KT_KW_RETURN: &[u8] = b"return";
const KT_KW_THROW: &[u8] = b"throw";
const KT_KW_CONTINUE: &[u8] = b"continue";
const KT_KW_BREAK: &[u8] = b"break";
const MAX_EXPR_DEPTH: usize = 128;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum FreeKind {
    CFree,
    CppDeleteScalar,
    CppDeleteArray,
    SummaryFree,
}

pub struct AnalyzeContext<'a> {
    pub language: &'static str,
    pub graph_file: &'a GraphFile,
    pub macros: &'a MacroTable,
    pub headers: &'a HeaderTable,
    pub summaries: &'a SummaryTable,
    pub findings: &'a mut Vec<RawFinding>,
    pub return_vals: Option<&'a mut Vec<AbstractVal>>,
    pub emit_findings: bool,
    pub strict_oom: bool,
    pub in_top_level: bool,
    pub in_repr_or_str: bool,
    pub fn_name: &'a str,
    pub fmt_witnesses: &'a BTreeMap<String, usize>,
    pub file_fns: &'a BTreeMap<String, &'a HirFn>,
    pub external_imports: &'a BTreeSet<String>,
    pub expr_depth: usize,
}

struct FileAnalyzeEnv<'a> {
    gf: &'a GraphFile,
    macros: &'a MacroTable,
    headers: &'a HeaderTable,
    ws: &'a WorkspaceSummary,
    cfg: &'a ScanConfig,
    file_fns: &'a BTreeMap<String, &'a HirFn>,
}

/// Analyzes one `GraphFile` inside a `CodeGraph` using the precomputed `WorkspaceSummary`.
/// Returns `(raw_findings, functions_analyzed)`.
pub fn analyze_graph_file(
    gf: &GraphFile,
    macros: &MacroTable,
    headers: &HeaderTable,
    ws: &WorkspaceSummary,
    cfg: &ScanConfig,
) -> (Vec<RawFinding>, usize) {
    let mut findings = Vec::new();
    let hir = &gf.hir;

    // 0. File-level pure structural Layer A checks (`CWE-674`, `CWE-835`, `EAP-RP` double-lock).
    run_structural_layer_a_checks(hir, &ws.lock_graph, &mut findings);

    let mut file_fns: BTreeMap<String, &HirFn> = BTreeMap::new();
    for f in &hir.functions {
        file_fns.insert(f.name.clone(), f);
    }

    let empty_ext = BTreeSet::new();
    let ext_imports = ws
        .file_external_imports
        .get(gf.file_id)
        .unwrap_or(&empty_ext);
    // 1. Initialize global environment from workspace read-only globals, file consts & top_stmts.
    let mut global_env = Env::new_reachable();
    for (k, v) in &ws.global_consts {
        global_env.vars.insert(k.clone(), v.clone());
    }
    for (k, lit) in &hir.consts {
        global_env.vars.insert(k.clone(), eval_literal(lit));
    }
    {
        let mut ctx = AnalyzeContext {
            language: gf.language,
            graph_file: gf,
            macros,
            headers,
            summaries: &ws.summaries,
            findings: &mut findings,
            return_vals: None,
            emit_findings: true,
            strict_oom: cfg.strict_oom,
            in_top_level: true,
            in_repr_or_str: false,
            fn_name: "<top>",
            fmt_witnesses: &ws.fmt_witnesses,
            file_fns: &file_fns,
            external_imports: ext_imports,
            expr_depth: 0,
        };
        exec_stmts(&hir.top_stmts, &mut global_env, &mut ctx);
    }

    // 2. Widen mutable file-scope globals while preserving `const`/never-written globals & array caps.
    let mut written_globals: BTreeSet<String> = BTreeSet::new();
    let mut const_or_static_globals: BTreeSet<String> = BTreeSet::new();
    for k in ws.global_consts.keys() {
        const_or_static_globals.insert(k.clone());
    }
    for st in &hir.top_stmts {
        if let HirStmt::VarDecl {
            target: HirTarget::Ident(n),
            is_const,
            ty,
            ..
        } = st
        {
            let is_volatile = ty
                .as_deref()
                .is_some_and(|t| t.split_whitespace().any(|w| w.as_bytes() == C_KW_VOLATILE));
            let has_const_or_static = *is_const
                || ty.as_deref().is_some_and(|t| {
                    t.split_whitespace()
                        .any(|w| matches!(w.as_bytes(), b"const" | b"static"))
                });
            if has_const_or_static && !is_volatile {
                const_or_static_globals.insert(n.clone());
            }
        }
    }
    for f in &hir.functions {
        collect_written_and_addr_vars(&f.body, &mut written_globals);
    }
    for cls in &hir.classes {
        for m in &cls.methods {
            collect_written_and_addr_vars(&m.body, &mut written_globals);
        }
    }

    let mut fn_base_env = global_env.clone();
    // Across ALL languages, module-level / file-scope globals initialized to `null`
    // (e.g. `let subscription = null;`) can be initialized by another function before
    // the current function runs — never assume `Typestate::Null` at function entry!
    for v in fn_base_env.vars.values_mut() {
        if v.typestate == Typestate::Null {
            v.typestate = Typestate::Unknown;
        }
    }
    if matches!(gf.language, "c" | "cpp") {
        for (name, v) in fn_base_env.vars.iter_mut() {
            let is_internal_or_const = const_or_static_globals.contains(name);
            let is_written = written_globals.contains(name);
            if (!is_internal_or_const || is_written)
                && !matches!(
                    v.typestate,
                    Typestate::Live {
                        cap_elems: Some(_),
                        ..
                    }
                )
            {
                v.num = DualInterval::TOP;
            }
        }
    }

    let fae = FileAnalyzeEnv {
        gf,
        macros,
        headers,
        ws,
        cfg,
        file_fns: &file_fns,
    };

    // 3. Collect in-file call-site argument intervals for internal C/C++ helpers.
    let caller_args = collect_infile_caller_args(&fae, &fn_base_env);

    let mut fn_count = 0usize;
    for f in &hir.functions {
        fn_count += 1;
        let param_overrides = caller_args.get(&f.name);
        analyze_function(&fae, f, &fn_base_env, param_overrides, &mut findings);
    }
    for cls in &hir.classes {
        let mut cls_env = fn_base_env.clone();
        for fld in &cls.fields {
            if let Some(ref init) = fld.init {
                let mut dummy = Vec::new();
                let mut ctx = AnalyzeContext {
                    language: gf.language,
                    graph_file: gf,
                    macros,
                    headers,
                    summaries: &ws.summaries,
                    findings: &mut dummy,
                    return_vals: None,
                    emit_findings: false,
                    strict_oom: false,
                    in_top_level: true,
                    in_repr_or_str: false,
                    fn_name: &cls.name,
                    fmt_witnesses: &ws.fmt_witnesses,
                    file_fns: &file_fns,
                    external_imports: ext_imports,
                    expr_depth: 0,
                };
                let mut val = eval_expr(init, &mut cls_env, &mut ctx);
                if val.typestate == Typestate::Null {
                    val.typestate = Typestate::Unknown;
                }
                cls_env.vars.insert(fld.name.clone(), val);
            }
        }
        for m in &cls.methods {
            fn_count += 1;
            analyze_function(&fae, m, &cls_env, None, &mut findings);
        }
    }

    (findings, fn_count)
}

pub(crate) fn collect_written_and_addr_vars(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Assign { target, value, .. } => {
                if let HirTarget::Ident(n) = target {
                    out.insert(n.clone());
                }
                collect_expr_writes(value, out);
            }
            HirStmt::VarDecl { init: Some(e), .. } | HirStmt::Expr { expr: e, .. } => {
                collect_expr_writes(e, out);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_expr_writes(cond, out);
                collect_written_and_addr_vars(then_body, out);
                collect_written_and_addr_vars(else_body, out);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                if let Some(i) = init {
                    collect_written_and_addr_vars(std::slice::from_ref(i.as_ref()), out);
                }
                if let Some(c) = cond {
                    collect_expr_writes(c, out);
                }
                if let Some(u) = update {
                    collect_written_and_addr_vars(std::slice::from_ref(u.as_ref()), out);
                }
                collect_written_and_addr_vars(body, out);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_expr_writes(scrutinee, out);
                for a in arms {
                    collect_written_and_addr_vars(&a.body, out);
                }
                collect_written_and_addr_vars(default, out);
            }
            HirStmt::Block { stmts: b, .. }
            | HirStmt::Defer { body: b, .. }
            | HirStmt::ScopedResource { body: b, .. } => collect_written_and_addr_vars(b, out),
            HirStmt::Label {
                stmt: Some(inner), ..
            } => {
                collect_written_and_addr_vars(std::slice::from_ref(inner.as_ref()), out);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                collect_written_and_addr_vars(body, out);
                for c in catches {
                    collect_written_and_addr_vars(&c.body, out);
                }
                collect_written_and_addr_vars(finally, out);
            }
            _ => {}
        }
    }
}

fn collect_expr_writes(expr: &HirExpr, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::AssignExpr { target, value, .. } => {
            if let HirTarget::Ident(n) = target {
                out.insert(n.clone());
            }
            collect_expr_writes(value, out);
        }
        HirExpr::AddressOf { expr: inner, .. } => {
            if let HirExpr::Ident { name, .. } = inner.as_ref() {
                out.insert(name.clone());
            }
            collect_expr_writes(inner, out);
        }
        HirExpr::Binary { left, right, .. } => {
            collect_expr_writes(left, out);
            collect_expr_writes(right, out);
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. } => collect_expr_writes(operand, out),
        HirExpr::Call { callee, args, .. } => {
            collect_expr_writes(callee, out);
            for a in args {
                collect_expr_writes(&a.value, out);
            }
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_expr_writes(cond, out);
            collect_expr_writes(then_expr, out);
            collect_expr_writes(else_expr, out);
        }
        HirExpr::Index { base, index, .. } => {
            collect_expr_writes(base, out);
            collect_expr_writes(index, out);
        }
        HirExpr::Field { base, .. } => collect_expr_writes(base, out),
        _ => {}
    }
}

fn collect_infile_caller_args(
    fae: &FileAnalyzeEnv<'_>,
    base_env: &Env,
) -> BTreeMap<String, Vec<AbstractVal>> {
    let mut out: BTreeMap<String, Vec<AbstractVal>> = BTreeMap::new();
    let hir = &fae.gf.hir;
    if !matches!(hir.language, "c" | "cpp") {
        return out;
    }
    let defined: BTreeSet<&str> = hir.functions.iter().map(|f| f.name.as_str()).collect();
    if defined.len() < 2 {
        return out;
    }
    for f in &hir.functions {
        let mut env = base_env.clone();
        env.reachable = true;
        for p in &f.params {
            env.vars.insert(
                p.name.clone(),
                AbstractVal::entry_param(p.parsed_type(hir.language)),
            );
        }
        let mut dummy = Vec::new();
        let empty_w = BTreeMap::new();
        let empty_f = BTreeMap::new();
        let empty_ext = BTreeSet::new();
        let mut ctx = AnalyzeContext {
            language: hir.language,
            graph_file: fae.gf,
            macros: fae.macros,
            headers: fae.headers,
            summaries: &fae.ws.summaries,
            findings: &mut dummy,
            return_vals: None,
            emit_findings: false,
            strict_oom: false,
            in_top_level: false,
            in_repr_or_str: false,
            fn_name: &f.name,
            fmt_witnesses: &empty_w,
            file_fns: &empty_f,
            external_imports: fae
                .ws
                .file_external_imports
                .get(fae.gf.file_id)
                .unwrap_or(&empty_ext),
            expr_depth: 0,
        };
        record_calls_in_stmts(&f.body, &mut env, &mut ctx, &defined, &mut out);
    }
    out
}

fn record_calls_in_stmts(
    stmts: &[HirStmt],
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
    defined: &BTreeSet<&str>,
    out: &mut BTreeMap<String, Vec<AbstractVal>>,
) {
    for st in stmts {
        if !env.reachable {
            break;
        }
        match st {
            HirStmt::Expr { expr, .. } => {
                record_calls_in_expr(expr, env, ctx, defined, out);
                let _ = eval_expr(expr, env, ctx);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                record_calls_in_expr(cond, env, ctx, defined, out);
                let cb = eval_cond_static(cond, env, ctx);
                match cb {
                    Some(true) => record_calls_in_stmts(then_body, env, ctx, defined, out),
                    Some(false) => record_calls_in_stmts(else_body, env, ctx, defined, out),
                    None => {
                        let mut te = env.clone();
                        let mut ee = env.clone();
                        refine_env_by_cond(cond, true, &mut te, ctx);
                        refine_env_by_cond(cond, false, &mut ee, ctx);
                        record_calls_in_stmts(then_body, &mut te, ctx, defined, out);
                        record_calls_in_stmts(else_body, &mut ee, ctx, defined, out);
                        *env = te.join(&ee);
                    }
                }
            }
            HirStmt::Block { stmts: b, .. } => record_calls_in_stmts(b, env, ctx, defined, out),
            _ => exec_stmt(st, env, ctx),
        }
    }
}

fn record_calls_in_expr(
    expr: &HirExpr,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
    defined: &BTreeSet<&str>,
    out: &mut BTreeMap<String, Vec<AbstractVal>>,
) {
    if let HirExpr::Call { callee, args, .. } = expr {
        let target_fn: Option<String> = match callee.as_ref() {
            HirExpr::Ident { name, .. } => {
                if defined.contains(name.as_str()) {
                    Some(name.clone())
                } else {
                    env.vars
                        .get(name)
                        .and_then(|v| v.class_name.as_deref())
                        .filter(|cn| defined.contains(*cn))
                        .map(str::to_string)
                }
            }
            _ => None,
        };
        if let Some(fn_n) = target_fn {
            let vals: Vec<AbstractVal> =
                args.iter().map(|a| eval_expr(&a.value, env, ctx)).collect();
            let entry = out.entry(fn_n).or_default();
            if entry.is_empty() {
                *entry = vals;
            } else {
                for (dst, src) in entry.iter_mut().zip(vals.iter()) {
                    *dst = dst.join(src);
                }
            }
        }
    }
}

fn analyze_function(
    fae: &FileAnalyzeEnv<'_>,
    f: &HirFn,
    base_env: &Env,
    caller_params: Option<&Vec<AbstractVal>>,
    findings: &mut Vec<RawFinding>,
) {
    let language = fae.gf.language;
    let source = fae.gf.source.as_str();
    let mut env = base_env.clone();
    env.reachable = true;
    env.derefed_before_null_check.clear();
    env.mul_overflow_guarded.clear();
    env.has_sibling_neg_check = stmts_have_neg_check(&f.body);
    env.in_conditional_branch = false;
    env.addr_or_cond_assigned.clear();
    env.written_in_any_branch.clear();
    env.guard_worlds.clear();
    env.go_err_pairs.clear();
    env.go_err_active_nonnull.clear();
    env.local_vars.clear();
    env.ref_params.clear();
    env.local_nullable_vars.clear();

    // Strict Closed-Function C `uninit_read` Gate!
    if matches!(language, "c" | "cpp") {
        let fn_src = source
            .get(f.span.start as usize..f.span.end as usize)
            .unwrap_or("");
        let has_pp = fn_src.contains("#if") || fn_src.contains("#else") || fn_src.contains("#elif");
        env.suppress_uninit = has_pp || stmts_have_allcaps_macro(&f.body, &fae.ws.summaries);
        collect_addr_cond_and_for_assigned(&f.body, &mut env.addr_or_cond_assigned);
        collect_branch_written_vars(&f.body, false, &mut env.written_in_any_branch);
        collect_unresolved_call_arg_vars(
            &f.body,
            &fae.ws.summaries,
            &mut env.addr_or_cond_assigned,
        );
    }

    for (idx, p) in f.params.iter().enumerate() {
        let ty = p.parsed_type(language);
        let is_ref_p = ty.as_ref().is_some_and(|t| t.is_reference)
            || p.ty.as_deref().is_some_and(|s| s.contains('&'));
        if is_ref_p {
            env.ref_params.insert(p.name.clone());
        }
        if !is_receiver_ident(&p.name) && ty.as_ref().is_some_and(|t| t.is_nullable) {
            env.local_nullable_vars.insert(p.name.clone());
        }
        let mut av = if is_receiver_ident(&p.name) {
            let mut r = AbstractVal::unknown();
            r.hir_type = ty;
            r.str_val = StringTemplate::Unknown {
                alphabet: DualAlphabet::TOP,
                provenance: Provenance::LocalDerived,
                excluded: BTreeSet::new(),
                passed_opaque_call: false,
                param_idx: None,
            };
            r
        } else {
            AbstractVal::entry_param(ty)
        };
        if let Some(cp) = caller_params.and_then(|v| v.get(idx)) {
            if cp.num.may.hi < INF && cp.num.may.lo > NEG_INF {
                av.num.may = cp.num.may;
            }
            if !matches!(cp.typestate, Typestate::Unknown | Typestate::Uninit) {
                av.typestate = cp.typestate.clone();
            }
        }
        env.vars.insert(p.name.clone(), av);
    }

    let in_repr = matches!(f.name.as_bytes(), b"__repr__" | b"__str__");
    let empty_ext = BTreeSet::new();
    let mut ctx = AnalyzeContext {
        language,
        graph_file: fae.gf,
        macros: fae.macros,
        headers: fae.headers,
        summaries: &fae.ws.summaries,
        findings,
        return_vals: None,
        emit_findings: true,
        strict_oom: fae.cfg.strict_oom,
        in_top_level: false,
        in_repr_or_str: in_repr,
        fn_name: &f.name,
        fmt_witnesses: &fae.ws.fmt_witnesses,
        file_fns: fae.file_fns,
        external_imports: fae
            .ws
            .file_external_imports
            .get(fae.gf.file_id)
            .unwrap_or(&empty_ext),
        expr_depth: 0,
    };
    exec_stmts(&f.body, &mut env, &mut ctx);

    // CWE-401 (EAP-RP Asymmetric-Exit Axiom): Only emit `mem_leak_exit` when `f` calls
    // `free`/`delete` on at least one OTHER path of `f` (proving `f` owns and cleans up
    // allocations on normal exits, yet leaks on an early-return/error path — zero FP on
    // test fixtures & init helpers!).
    if matches!(language, "c" | "cpp")
        && env.reachable
        && !env.suppress_uninit
        && !is_std_program_entry(&f.name)
        && stmts_have_any_dealloc(&f.body)
    {
        check_local_heap_leaks_on_exit(&env, f.span, ctx.findings);
    }
}

fn stmts_have_any_dealloc(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::Expr { expr, .. }
            | HirStmt::Assign { value: expr, .. }
            | HirStmt::VarDecl {
                init: Some(expr), ..
            }
            | HirStmt::Return {
                value: Some(expr), ..
            } => {
                if expr_has_any_dealloc(expr) {
                    return true;
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_has_any_dealloc(cond)
                    || stmts_have_any_dealloc(then_body)
                    || stmts_have_any_dealloc(else_body)
                {
                    return true;
                }
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                if init
                    .as_deref()
                    .is_some_and(|s| stmts_have_any_dealloc(std::slice::from_ref(s)))
                    || cond.as_ref().is_some_and(expr_has_any_dealloc)
                    || update
                        .as_deref()
                        .is_some_and(|s| stmts_have_any_dealloc(std::slice::from_ref(s)))
                    || stmts_have_any_dealloc(body)
                {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. }
                if arms.iter().any(|a| stmts_have_any_dealloc(&a.body))
                    || stmts_have_any_dealloc(default) =>
            {
                return true;
            }
            HirStmt::Block { stmts: b, .. }
            | HirStmt::ScopedResource { body: b, .. }
            | HirStmt::Defer { body: b, .. } => {
                if stmts_have_any_dealloc(b) {
                    return true;
                }
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } if stmts_have_any_dealloc(body)
                || catches.iter().any(|c| stmts_have_any_dealloc(&c.body))
                || stmts_have_any_dealloc(finally) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_has_any_dealloc(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Delete { .. } => true,
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref()
                && is_c_free(name)
            {
                return true;
            }
            expr_has_any_dealloc(callee) || args.iter().any(|a| expr_has_any_dealloc(&a.value))
        }
        HirExpr::Binary { left, right, .. } => {
            expr_has_any_dealloc(left) || expr_has_any_dealloc(right)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. } => expr_has_any_dealloc(operand),
        HirExpr::AssignExpr { value, .. } => expr_has_any_dealloc(value),
        HirExpr::Comma { exprs, .. } => exprs.iter().any(expr_has_any_dealloc),
        _ => false,
    }
}

fn check_local_heap_leaks_on_exit(env: &Env, fn_span: Span, out: &mut Vec<RawFinding>) {
    let mut reported_allocs: BTreeSet<u32> = BTreeSet::new();
    for (name, v) in &env.vars {
        if !env.local_vars.contains(name) || env.ref_params.contains(name) {
            continue;
        }
        if v.is_heap_alloc
            && !v.heap_escaped
            && matches!(
                v.typestate,
                Typestate::Live { .. }
                    | Typestate::MaybeNull {
                        from_malloc: true,
                        ..
                    }
            )
            && let Some(aid) = v.alloc_id
            && reported_allocs.insert(aid)
        {
            let any_escaped_alias = env
                .vars
                .values()
                .any(|other| other.alloc_id == Some(aid) && other.heap_escaped)
                || env.guard_worlds.iter().any(|w| {
                    w.vars
                        .values()
                        .any(|other| other.alloc_id == Some(aid) && other.heap_escaped)
                });
            if !any_escaped_alias {
                out.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::MemoryLeak,
                    rule_tag: "mem_leak_exit".to_string(),
                    span: fn_span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-401: local heap allocation `{name}` never freed and never escapes function"
                    ),
                });
            }
        }
    }
}

fn collect_addr_cond_and_for_assigned(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_expr_addr_or_assign(cond, true, out);
                collect_addr_cond_and_for_assigned(then_body, out);
                collect_addr_cond_and_for_assigned(else_body, out);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                if let Some(i) = init {
                    // Any variable assigned in a `for`-header init is treated as initialized.
                    if let HirStmt::Assign {
                        target: HirTarget::Ident(n),
                        ..
                    } = i.as_ref()
                    {
                        out.insert(n.clone());
                    }
                    collect_addr_cond_and_for_assigned(std::slice::from_ref(i.as_ref()), out);
                }
                if let Some(c) = cond {
                    collect_expr_addr_or_assign(c, true, out);
                }
                if let Some(u) = update {
                    collect_addr_cond_and_for_assigned(std::slice::from_ref(u.as_ref()), out);
                }
                collect_addr_cond_and_for_assigned(body, out);
            }
            HirStmt::Expr { expr, .. }
            | HirStmt::Assign { value: expr, .. }
            | HirStmt::VarDecl {
                init: Some(expr), ..
            } => {
                collect_expr_addr_or_assign(expr, false, out);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_expr_addr_or_assign(scrutinee, true, out);
                for a in arms {
                    collect_addr_cond_and_for_assigned(&a.body, out);
                }
                collect_addr_cond_and_for_assigned(default, out);
            }
            HirStmt::Block { stmts: b, .. } => collect_addr_cond_and_for_assigned(b, out),
            _ => {}
        }
    }
}

fn collect_expr_addr_or_assign(expr: &HirExpr, in_cond: bool, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::AddressOf { expr: inner, .. } => {
            if let HirExpr::Ident { name, .. } = inner.as_ref() {
                out.insert(name.clone());
            }
            collect_expr_addr_or_assign(inner, in_cond, out);
        }
        HirExpr::AssignExpr { target, value, .. } => {
            if in_cond && let HirTarget::Ident(n) = target {
                out.insert(n.clone());
            }
            collect_expr_addr_or_assign(value, in_cond, out);
        }
        HirExpr::Binary { left, right, .. } => {
            collect_expr_addr_or_assign(left, in_cond, out);
            collect_expr_addr_or_assign(right, in_cond, out);
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. } => {
            collect_expr_addr_or_assign(operand, in_cond, out)
        }
        HirExpr::Call { callee, args, .. } => {
            collect_expr_addr_or_assign(callee, in_cond, out);
            for a in args {
                collect_expr_addr_or_assign(&a.value, in_cond, out);
            }
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_expr_addr_or_assign(cond, true, out);
            collect_expr_addr_or_assign(then_expr, in_cond, out);
            collect_expr_addr_or_assign(else_expr, in_cond, out);
        }
        _ => {}
    }
}

/// Collects variables written inside any `if` / `switch` / `for` / `while` branch (strict closed-function `uninit_read` gate).
fn collect_branch_written_vars(stmts: &[HirStmt], in_branch: bool, out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Ident(n),
                ..
            } if in_branch => {
                out.insert(n.clone());
            }
            HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target: HirTarget::Ident(n),
                        ..
                    },
                ..
            } if in_branch => {
                out.insert(n.clone());
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_branch_written_vars(then_body, true, out);
                collect_branch_written_vars(else_body, true, out);
            }
            HirStmt::Switch { arms, default, .. } => {
                for a in arms {
                    collect_branch_written_vars(&a.body, true, out);
                }
                collect_branch_written_vars(default, true, out);
            }
            HirStmt::Loop {
                init, update, body, ..
            } => {
                if let Some(i) = init {
                    collect_branch_written_vars(std::slice::from_ref(i.as_ref()), true, out);
                }
                if let Some(u) = update {
                    collect_branch_written_vars(std::slice::from_ref(u.as_ref()), true, out);
                }
                collect_branch_written_vars(body, true, out);
            }
            HirStmt::Block { stmts: body, .. } => {
                collect_branch_written_vars(body, in_branch, out);
            }
            _ => {}
        }
    }
}

/// Collects variables passed as arguments to non-local C macros (unresolved calls whose name
/// is all-caps or macro-like) so unexpanded C out-param macros never trigger `uninit_read`.
fn collect_unresolved_call_arg_vars(
    stmts: &[HirStmt],
    summaries: &SummaryTable,
    out: &mut BTreeSet<String>,
) {
    for st in stmts {
        match st {
            HirStmt::Expr { expr, .. }
            | HirStmt::Assign { value: expr, .. }
            | HirStmt::VarDecl {
                init: Some(expr), ..
            }
            | HirStmt::Return {
                value: Some(expr), ..
            } => collect_unresolved_call_arg_expr(expr, summaries, out),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_unresolved_call_arg_expr(cond, summaries, out);
                collect_unresolved_call_arg_vars(then_body, summaries, out);
                collect_unresolved_call_arg_vars(else_body, summaries, out);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                if let Some(i) = init {
                    collect_unresolved_call_arg_vars(
                        std::slice::from_ref(i.as_ref()),
                        summaries,
                        out,
                    );
                }
                if let Some(c) = cond {
                    collect_unresolved_call_arg_expr(c, summaries, out);
                }
                if let Some(u) = update {
                    collect_unresolved_call_arg_vars(
                        std::slice::from_ref(u.as_ref()),
                        summaries,
                        out,
                    );
                }
                collect_unresolved_call_arg_vars(body, summaries, out);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_unresolved_call_arg_expr(scrutinee, summaries, out);
                for a in arms {
                    collect_unresolved_call_arg_vars(&a.body, summaries, out);
                }
                collect_unresolved_call_arg_vars(default, summaries, out);
            }
            HirStmt::Block { stmts: b, .. } => collect_unresolved_call_arg_vars(b, summaries, out),
            _ => {}
        }
    }
}

fn collect_unresolved_call_arg_expr(
    expr: &HirExpr,
    summaries: &SummaryTable,
    out: &mut BTreeSet<String>,
) {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref()
                && !is_c_alloc(name)
                && !is_c_free(name)
                && !is_c_noreturn(name)
                && summaries.lookup(None, name).is_none()
            {
                let first_is_fmt_lit = args.first().is_some_and(|a| {
                    matches!(
                        &a.value,
                        HirExpr::Lit { value: HirLiteral::Str(s), .. } if s.contains('%')
                    )
                });
                if !first_is_fmt_lit {
                    for a in args {
                        if let HirExpr::Ident { name: arg_n, .. } = &a.value {
                            out.insert(arg_n.clone());
                        }
                    }
                }
            }
            collect_unresolved_call_arg_expr(callee, summaries, out);
            for a in args {
                collect_unresolved_call_arg_expr(&a.value, summaries, out);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_unresolved_call_arg_expr(left, summaries, out);
            collect_unresolved_call_arg_expr(right, summaries, out);
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. } => {
            collect_unresolved_call_arg_expr(operand, summaries, out);
        }
        HirExpr::AssignExpr { value, .. } => {
            collect_unresolved_call_arg_expr(value, summaries, out);
        }
        _ => {}
    }
}

fn stmts_have_allcaps_macro(stmts: &[HirStmt], summaries: &SummaryTable) -> bool {
    for st in stmts {
        match st {
            HirStmt::Expr { expr, .. }
            | HirStmt::Assign { value: expr, .. }
            | HirStmt::VarDecl {
                init: Some(expr), ..
            } => {
                if expr_has_allcaps_macro(expr, summaries) {
                    return true;
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_has_allcaps_macro(cond, summaries)
                    || stmts_have_allcaps_macro(then_body, summaries)
                    || stmts_have_allcaps_macro(else_body, summaries)
                {
                    return true;
                }
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                if stmts_have_allcaps_macro(body, summaries) {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. }
                if arms
                    .iter()
                    .any(|a| stmts_have_allcaps_macro(&a.body, summaries))
                    || stmts_have_allcaps_macro(default, summaries) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_has_allcaps_macro(expr: &HirExpr, summaries: &SummaryTable) -> bool {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref()
                && is_all_caps_c_macro(name)
                && summaries.lookup(None, name).is_none()
            {
                return true;
            }
            args.iter()
                .any(|a| expr_has_allcaps_macro(&a.value, summaries))
        }
        HirExpr::Binary { left, right, .. } => {
            expr_has_allcaps_macro(left, summaries) || expr_has_allcaps_macro(right, summaries)
        }
        HirExpr::Unary { operand, .. } => expr_has_allcaps_macro(operand, summaries),
        _ => false,
    }
}

fn stmts_have_neg_check(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_has_neg_check(cond)
                    || stmts_have_neg_check(then_body)
                    || stmts_have_neg_check(else_body)
                {
                    return true;
                }
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. }
                if stmts_have_neg_check(body) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_has_neg_check(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Binary {
            op: BinOp::Lt | BinOp::Ge,
            right,
            ..
        } if matches!(
            right.as_ref(),
            HirExpr::Lit {
                value: HirLiteral::Int(0),
                ..
            }
        ) =>
        {
            true
        }
        HirExpr::Binary { left, right, .. } => {
            expr_has_neg_check(left) || expr_has_neg_check(right)
        }
        HirExpr::Unary { operand, .. } => expr_has_neg_check(operand),
        _ => false,
    }
}

pub fn exec_stmts(stmts: &[HirStmt], env: &mut Env, ctx: &mut AnalyzeContext<'_>) {
    let mut idx = 0usize;
    while idx < stmts.len() {
        let st = &stmts[idx];
        if matches!(st, HirStmt::Label { .. }) {
            env.reachable = true;
            for v in env.vars.values_mut() {
                if matches!(
                    v.typestate,
                    Typestate::Null | Typestate::Uninit | Typestate::Freed
                ) {
                    v.typestate = Typestate::Unknown;
                }
            }
            env.derefed_before_null_check.clear();
            env.guard_worlds.clear();
        }
        if !env.reachable {
            break;
        }

        // Enforce C/C++ `#ifdef/#else/#elif` mutual exclusivity across sibling statements!
        if matches!(ctx.language, "c" | "cpp")
            && let Some(pp_end) = try_exec_ifdef_group(stmts, idx, env, ctx)
        {
            idx = pp_end;
            continue;
        }

        // Pure syntactic C macro-header loop detection.
        if matches!(ctx.language, "c" | "cpp") {
            if let HirStmt::Expr {
                expr: HirExpr::Call { args, .. },
                ..
            } = st
                && matches!(stmts.get(idx + 1), Some(HirStmt::Block { .. }))
            {
                for a in args {
                    if let HirExpr::Ident { name, .. } = &a.value
                        && let Some(v) = env.vars.get_mut(name)
                    {
                        if matches!(v.typestate, Typestate::Null | Typestate::Uninit) {
                            v.typestate = Typestate::Unknown;
                        }
                        v.num = DualInterval::TOP;
                    }
                }
                idx += 1;
                continue;
            }
            if let HirStmt::Expr {
                expr: HirExpr::Ident { name, .. },
                ..
            } = st
                && name.contains(',')
            {
                for part in name.split(',') {
                    let tok = part.trim();
                    if let Some(v) = env.vars.get_mut(tok) {
                        if matches!(v.typestate, Typestate::Null | Typestate::Uninit) {
                            v.typestate = Typestate::Unknown;
                        }
                        v.num = DualInterval::TOP;
                    }
                }
                idx += 1;
                continue;
            }
        }
        exec_stmt(st, env, ctx);
        idx += 1;
    }
}

/// Detects a contiguous group of statements inside mutually exclusive `#ifdef`/`#else`/`#elif`
/// arms of the same preprocessor block `bid`, executes each arm on its own cloned `Env`, and joins!
fn try_exec_ifdef_group(
    stmts: &[HirStmt],
    start: usize,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> Option<usize> {
    let line0 = ctx.graph_file.line_of(stmts[start].span().start);
    let pp0 = ctx.graph_file.pp_constraints(line0);
    let &(bid, arm0) = pp0.last()?;
    if env.pp_committed.contains_key(&bid) {
        return None;
    }
    let mut end = start + 1;
    let mut saw_other_arm = false;
    while end < stmts.len() {
        let ln = ctx.graph_file.line_of(stmts[end].span().start);
        let pp = ctx.graph_file.pp_constraints(ln);
        if let Some(&(_, arm_i)) = pp.iter().find(|&&(b, _)| b == bid) {
            if arm_i != arm0 {
                saw_other_arm = true;
            }
            end += 1;
        } else {
            break;
        }
    }
    if !saw_other_arm {
        return None;
    }

    // Group statements by `arm_id` and execute each arm independently from `pre_env`.
    let mut by_arm: BTreeMap<u32, Vec<&HirStmt>> = BTreeMap::new();
    for st in &stmts[start..end] {
        let ln = ctx.graph_file.line_of(st.span().start);
        let pp = ctx.graph_file.pp_constraints(ln);
        if let Some(&(_, arm_i)) = pp.iter().find(|&&(b, _)| b == bid) {
            by_arm.entry(arm_i).or_default().push(st);
        }
    }
    let pre_env = env.clone();
    let mut joined: Option<Env> = None;
    for (arm_i, arm_stmts) in by_arm {
        let mut arm_env = pre_env.clone();
        arm_env.pp_committed.insert(bid, arm_i);
        for st in arm_stmts {
            if !arm_env.reachable {
                break;
            }
            exec_stmt(st, &mut arm_env, ctx);
        }
        arm_env.pp_committed.remove(&bid);
        joined = Some(match joined {
            Some(prev) => prev.join(&arm_env),
            None => arm_env,
        });
    }
    if let Some(j) = joined {
        *env = j;
    }
    Some(end)
}

fn exec_stmt(stmt: &HirStmt, env: &mut Env, ctx: &mut AnalyzeContext<'_>) {
    match stmt {
        HirStmt::VarDecl {
            target,
            ty,
            init,
            span,
            ..
        } => {
            // Handle C/C++ call-vs-declaration typedef ambiguity: `fn(*var);`.
            if matches!(ctx.language, "c" | "cpp")
                && init.is_none()
                && let HirTarget::Ident(var_name) = target
                && let Some(existing) = env.vars.get(var_name).cloned()
            {
                let raw = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                    .unwrap_or("");
                if raw.contains('(') && raw.contains(')') {
                    let parsed_ty = ty.as_deref().map(|t| parse_type(ctx.language, t));
                    let is_unknown_named = parsed_ty.as_ref().is_some_and(|t| {
                        t.kind == HirTypeKind::Named
                            && !ctx
                                .summaries
                                .structs
                                .fields
                                .contains_key(&clean_type_name(&t.raw))
                    });
                    if is_unknown_named && ctx.emit_findings {
                        let synth = HirExpr::Ident {
                            name: var_name.clone(),
                            span: *span,
                        };
                        if raw.contains('*') || raw.contains('[') {
                            check_pointer_deref(&existing, &synth, *span, env, ctx);
                        }
                        return;
                    }
                }
            }
            // Go `(T, error)` multi-value declaration: `v, err := f(...)` or `v, _ := f(...)`.
            if ctx.language == "go"
                && let HirTarget::Destructure(items) = target
                && items.len() == 2
                && let Some(init_expr) = init
            {
                exec_go_tuple_bind(items, init_expr, *span, env, ctx);
                return;
            }
            let parsed_ty = ty.as_deref().map(|t| parse_type(ctx.language, t));
            if parsed_ty.as_ref().is_some_and(|t| t.is_reference)
                && let Some(HirExpr::Ident { name: src_name, .. }) = init
                && let Some(sv) = env.vars.get_mut(src_name)
                && sv.typestate == Typestate::Uninit
            {
                sv.typestate = Typestate::Unknown;
            }
            let val = if let Some(init_expr) = init {
                let mut v = eval_expr_with_type_hint(init_expr, parsed_ty.as_ref(), env, ctx);
                let init_is_nonnull = v.typestate != Typestate::Null
                    && !v.hir_type.as_ref().is_some_and(|t| t.is_nullable);
                apply_decl_type(
                    ctx,
                    parsed_ty.as_ref(),
                    ty.as_deref(),
                    Some(init_expr),
                    &mut v,
                );
                if init_is_nonnull && parsed_ty.as_ref().is_some_and(|t| t.is_nullable) {
                    v.checked_nonnull = true;
                }
                v
            } else {
                make_uninit_decl_val(ctx, parsed_ty.as_ref(), ty.as_deref())
            };
            if !ctx.in_top_level
                && let HirTarget::Ident(vname) = target
            {
                let is_static_or_extern = ty.as_deref().is_some_and(|rt| {
                    rt.split_whitespace()
                        .any(|w| matches!(w.as_bytes(), b"static" | b"extern"))
                });
                if !is_static_or_extern {
                    env.local_vars.insert(vname.clone());
                }
                if !is_receiver_ident(vname) && parsed_ty.as_ref().is_some_and(|t| t.is_nullable) {
                    env.local_nullable_vars.insert(vname.clone());
                }
            }
            bind_target(target, val, *span, env, ctx);
        }
        HirStmt::Assign {
            target,
            op,
            value,
            span,
        } => {
            if ctx.language == "go"
                && matches!(op, AssignOp::Assign)
                && let HirTarget::Destructure(items) = target
                && items.len() == 2
            {
                exec_go_tuple_bind(items, value, *span, env, ctx);
                return;
            }
            exec_assign(target, *op, value, *span, env, ctx);
        }
        HirStmt::Expr { expr, .. } => {
            let _ = eval_expr(expr, env, ctx);
        }
        HirStmt::If {
            cond,
            then_body,
            else_body,
            span,
        } => {
            exec_if(cond, then_body, else_body, *span, env, ctx);
        }
        HirStmt::Switch {
            scrutinee,
            arms,
            default,
            ..
        } => {
            exec_switch(scrutinee, arms, default, env, ctx);
        }
        HirStmt::Loop {
            init,
            cond,
            update,
            iter_var,
            iter_expr,
            body,
            ..
        } => {
            exec_loop(
                LoopParts {
                    init: init.as_deref(),
                    cond: cond.as_ref(),
                    update: update.as_deref(),
                    iter_var: iter_var.as_ref(),
                    iter_expr: iter_expr.as_ref(),
                    body,
                },
                env,
                ctx,
            );
        }
        HirStmt::Try {
            resources,
            body,
            catches,
            finally,
            ..
        } => {
            exec_stmts(resources, env, ctx);
            let pre_body = env.clone();
            exec_stmts(body, env, ctx);
            for c in catches {
                let mut c_env = pre_body.clone();
                if let Some(ref vname) = c.var_name {
                    c_env.vars.insert(vname.clone(), AbstractVal::unknown());
                }
                exec_stmts(&c.body, &mut c_env, ctx);
                *env = env.join(&c_env);
            }
            if !finally.is_empty() {
                exec_stmts(finally, env, ctx);
            }
        }
        HirStmt::ScopedResource {
            resources, body, ..
        } => {
            exec_stmts(resources, env, ctx);
            exec_stmts(body, env, ctx);
        }
        HirStmt::Defer { body, .. } | HirStmt::Block { stmts: body, .. } => {
            exec_stmts(body, env, ctx);
        }
        HirStmt::Spawn { expr, .. } => {
            let _ = eval_expr(expr, env, ctx);
        }
        HirStmt::Label { stmt: inner, .. } => {
            if let Some(s) = inner {
                exec_stmt(s, env, ctx);
            }
        }
        HirStmt::Goto { .. } | HirStmt::Break { .. } | HirStmt::Continue { .. } => {
            env.reachable = false;
        }
        HirStmt::Return { value, span } => {
            if let Some(expr) = value {
                if let HirExpr::Ident { name, .. } = expr
                    && let Some(v) = env.vars.get_mut(name)
                {
                    v.heap_escaped = true;
                }
                let v = eval_expr(expr, env, ctx);
                if ctx.emit_findings {
                    check_http_header_template(&v.str_val, *span, ctx.findings);
                }
                if let Some(rvs) = ctx.return_vals.as_deref_mut() {
                    rvs.push(v);
                }
            }
            env.reachable = false;
        }
        HirStmt::Throw { value, .. } => {
            if let Some(expr) = value {
                let _ = eval_expr(expr, env, ctx);
            }
            env.reachable = false;
        }
        HirStmt::LocalFn(local_fn) => {
            if ctx.emit_findings {
                let mut inner_env = env.clone();
                // Captured outer variables initialized to `null` (e.g. `let sub = null; onEvent(() => sub.retry)`)
                // may be assigned before the callback executes asynchronously.
                for v in inner_env.vars.values_mut() {
                    if v.typestate == Typestate::Null {
                        v.typestate = Typestate::Unknown;
                    }
                }
                inner_env.reachable = true;
                inner_env.guard_worlds.clear();
                inner_env.local_vars.clear();
                inner_env.ref_params.clear();
                inner_env.local_nullable_vars.clear();
                inner_env.derefed_before_null_check.clear();
                inner_env.go_err_pairs.clear();
                inner_env.go_err_active_nonnull.clear();
                for p in &local_fn.params {
                    let ty = p.parsed_type(ctx.language);
                    if !is_receiver_ident(&p.name) && ty.as_ref().is_some_and(|t| t.is_nullable) {
                        inner_env.local_nullable_vars.insert(p.name.clone());
                    }
                    inner_env
                        .vars
                        .insert(p.name.clone(), AbstractVal::entry_param(ty));
                }
                let mut sub_ctx = AnalyzeContext {
                    language: ctx.language,
                    graph_file: ctx.graph_file,
                    macros: ctx.macros,
                    headers: ctx.headers,
                    summaries: ctx.summaries,
                    findings: ctx.findings,
                    return_vals: None,
                    emit_findings: true,
                    strict_oom: ctx.strict_oom,
                    in_top_level: false,
                    in_repr_or_str: matches!(local_fn.name.as_bytes(), b"__repr__" | b"__str__"),
                    fn_name: &local_fn.name,
                    fmt_witnesses: ctx.fmt_witnesses,
                    file_fns: ctx.file_fns,
                    external_imports: ctx.external_imports,
                    expr_depth: 0,
                };
                exec_stmts(&local_fn.body, &mut inner_env, &mut sub_ctx);
            }
        }
    }
}

/// Round 7 Go `(T, error)` multi-value bind (`v, err := f()` / `v, _ := f()`).
fn exec_go_tuple_bind(
    items: &[HirTarget],
    rhs: &HirExpr,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let _ = eval_expr(rhs, env, ctx);
    let HirExpr::Call { callee, .. } = rhs else {
        // Comma-ok map/type assertion (`v, ok := m[k]`) — NEVER treat as `(T, error)`!
        for item in items {
            bind_target(item, AbstractVal::unknown(), span, env, ctx);
        }
        return;
    };
    let callee_name = match callee.as_ref() {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Field { field, .. } => Some(field.as_str()),
        _ => None,
    };
    let val_var = match &items[0] {
        HirTarget::Ident(n) if n != "_" => Some(n.clone()),
        _ => None,
    };
    let err_is_blank = matches!(&items[1], HirTarget::Wildcard)
        || matches!(&items[1], HirTarget::Ident(n) if n == "_");
    let err_var = match &items[1] {
        HirTarget::Ident(n) if n != "_" => Some(n.clone()),
        _ => None,
    };

    // Go multi-value calls lower `return a, err` as a Comma whose last value is `err` (often `nil`).
    // Never seed the 1st return slot `v0` from the `err` slot's `Typestate::Null`!
    let mut v0 = AbstractVal::unknown();
    let sum_opt = callee_name.and_then(|cname| ctx.summaries.lookup(None, cname));
    let is_non_error_tuple = sum_opt.is_some_and(|s| s.go_second_return_is_error == Some(false));
    let is_non_ptr_first = sum_opt.is_some_and(|s| s.go_first_return_is_ptr == Some(false));

    if err_is_blank
        && !is_non_error_tuple
        && !is_non_ptr_first
        && sum_opt.is_some_and(|s| s.go_can_return_nil_with_err)
    {
        v0.go_err_maybe_nil_ptr = true;
    }

    bind_target(&items[0], v0, span, env, ctx);
    bind_target(&items[1], AbstractVal::unknown(), span, env, ctx);

    if !is_non_error_tuple
        && !is_non_ptr_first
        && let (Some(vv), Some(ev)) = (val_var, err_var)
    {
        env.go_err_pairs.insert(ev, vv);
    }
}

fn raw_ty_is_unsigned(raw_ty: &str) -> bool {
    raw_ty
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|tok| {
            matches!(
                tok.as_bytes(),
                b"unsigned"
                    | b"size_t"
                    | b"uintptr_t"
                    | b"uint8_t"
                    | b"uint16_t"
                    | b"uint32_t"
                    | b"uint64_t"
                    | b"u_int"
                    | b"u_int8_t"
                    | b"u_int16_t"
                    | b"u_int32_t"
                    | b"u_int64_t"
                    | b"uint"
                    | b"ulong"
                    | b"ushort"
                    | b"uchar"
                    | b"u8"
                    | b"u16"
                    | b"u32"
                    | b"u64"
                    | b"usize"
            )
        })
}

fn raw_ty_is_64bit(raw_ty: &str) -> bool {
    raw_ty
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|tok| {
            matches!(
                tok.as_bytes(),
                b"long"
                    | b"size_t"
                    | b"ssize_t"
                    | b"int64_t"
                    | b"uint64_t"
                    | b"uintptr_t"
                    | b"intptr_t"
            )
        })
}

fn make_uninit_decl_val(
    ctx: &AnalyzeContext<'_>,
    parsed_ty: Option<&HirType>,
    raw_ty: Option<&str>,
) -> AbstractVal {
    let mut v = AbstractVal::unknown();
    if let Some(ty) = parsed_ty {
        v.hir_type = Some(ty.clone());
        v.is_unsigned = ty.is_signed_int() == Some(false) || raw_ty.is_some_and(raw_ty_is_unsigned);
        v.is_64bit = ty.bit_width().is_some_and(|w| w >= 64) || raw_ty.is_some_and(raw_ty_is_64bit);
        v.is_pointer = ty.is_pointer();
        if v.is_unsigned {
            v.num = DualInterval::may_only(0, INF);
        }
        let is_static_or_extern = raw_ty.is_some_and(|rt| {
            rt.split_whitespace()
                .any(|w| matches!(w.as_bytes(), b"static" | b"extern"))
        });
        if let Some(len) = resolve_array_len(ty, raw_ty, ctx.macros) {
            let es = ty.element_byte_size().unwrap_or(1);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.typestate = Typestate::Live {
                cap_bytes: Some(DualInterval::exact((len * es) as i128)),
                cap_elems: Some(DualInterval::exact(len as i128)),
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            return v;
        }
        let raw_clean = clean_type_name(raw_ty.unwrap_or(""));
        if ctx.summaries.structs.fields.contains_key(&raw_clean) {
            v.class_name = Some(raw_clean);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.typestate = Typestate::Live {
                cap_bytes: None,
                cap_elems: None,
                elem_size: None,
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            return v;
        }
        if matches!(ctx.language, "c" | "cpp")
            && !ctx.in_top_level
            && !is_static_or_extern
            && (ty.is_primitive_scalar() || ty.is_pointer())
        {
            v.typestate = Typestate::Uninit;
        }
    }
    v
}

fn apply_decl_type(
    ctx: &AnalyzeContext<'_>,
    parsed_ty: Option<&HirType>,
    raw_ty: Option<&str>,
    init_expr: Option<&HirExpr>,
    v: &mut AbstractVal,
) {
    if let Some(ty) = parsed_ty {
        v.hir_type = Some(ty.clone());
        v.is_unsigned = ty.is_signed_int() == Some(false) || raw_ty.is_some_and(raw_ty_is_unsigned);
        v.is_64bit = ty.bit_width().is_some_and(|w| w >= 64) || raw_ty.is_some_and(raw_ty_is_64bit);
        if !v.is_unsigned && !ty.is_pointer() && !ty.is_array() {
            v.signed_bits = ty.bit_width().or_else(|| {
                if ty.kind == HirTypeKind::Char {
                    Some(8)
                } else {
                    None
                }
            });
        }
        if ty.is_pointer() {
            v.is_pointer = true;
            let elem_sz = pointee_byte_size(ctx, ty, raw_ty);
            match &mut v.typestate {
                Typestate::MaybeNull {
                    cap_bytes: Some(cb),
                    cap_elems,
                    elem_size,
                    ..
                }
                | Typestate::Live {
                    cap_bytes: Some(cb),
                    cap_elems,
                    elem_size,
                    ..
                } => {
                    if elem_size.is_none()
                        && let Some(es) = elem_sz
                        && es > 0
                    {
                        *elem_size = Some(es);
                        *cap_elems = Some(DualInterval {
                            must: cb
                                .must
                                .map(|m| Interval::range(m.lo / es as i128, m.hi / es as i128)),
                            may: Interval::range(cb.may.lo / es as i128, cb.may.hi / es as i128),
                        });
                    }
                }
                _ => {}
            }
        }
        let is_static_or_extern = raw_ty.is_some_and(|rt| {
            rt.split_whitespace()
                .any(|w| matches!(w.as_bytes(), b"static" | b"extern"))
        });
        if let Some(len) = resolve_array_len(ty, raw_ty, ctx.macros) {
            let es = ty.element_byte_size().unwrap_or(1);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.typestate = Typestate::Live {
                cap_bytes: Some(DualInterval::exact((len * es) as i128)),
                cap_elems: Some(DualInterval::exact(len as i128)),
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
        } else if ty.is_array()
            && let Some(HirExpr::List { elements, .. }) = init_expr
        {
            let len = elements.len();
            let es = ty.element_byte_size().unwrap_or(4);
            v.alloc_origin = if ctx.in_top_level || is_static_or_extern {
                AllocOrigin::GlobalOrLit
            } else {
                AllocOrigin::Stack
            };
            v.typestate = Typestate::Live {
                cap_bytes: Some(DualInterval::exact((len * es) as i128)),
                cap_elems: Some(DualInterval::exact(len as i128)),
                elem_size: Some(es),
                is_stack: !ctx.in_top_level && !is_static_or_extern,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
        }
        if v.class_name.is_none()
            && let Some(rt) = raw_ty
        {
            let clean = clean_type_name(rt);
            if !clean.is_empty()
                && clean
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            {
                v.class_name = Some(clean);
            }
        }
    }
}

fn resolve_array_len(ty: &HirType, raw_ty: Option<&str>, macros: &MacroTable) -> Option<usize> {
    if let Some(len) = ty.fixed_array_len() {
        return Some(len);
    }
    if let Some(raw) = raw_ty
        && let Some(lb) = raw.find('[')
        && let Some(rb) = raw[lb + 1..].find(']')
    {
        let dim = raw[lb + 1..lb + 1 + rb].trim();
        if let Ok(n) = dim.parse::<usize>() {
            return Some(n);
        }
        if let Some(MacroVal::Int { val: n, .. }) = macros.lookup(dim)
            && n >= 0
        {
            return Some(n as usize);
        }
    }
    None
}

fn pointee_byte_size(
    ctx: &AnalyzeContext<'_>,
    ty: &HirType,
    raw_ty: Option<&str>,
) -> Option<usize> {
    if ty.pointer_depth > 1 {
        return Some(8);
    }
    match ty.kind {
        HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) | HirTypeKind::Float(b)
            if b > 0 =>
        {
            Some((b / 8) as usize)
        }
        HirTypeKind::Bool | HirTypeKind::Char => Some(1),
        HirTypeKind::Named => {
            let clean = clean_type_name(raw_ty.unwrap_or(&ty.raw));
            ctx.summaries.structs.struct_sizes.get(&clean).copied()
        }
        _ => None,
    }
}

fn clean_type_name(raw: &str) -> String {
    let mut s = raw.trim();
    loop {
        let mut stripped = false;
        for kw in [
            b"const ".as_slice(),
            b"struct ",
            b"volatile ",
            b"static ",
            b"extern ",
            b"unsigned ",
            b"signed ",
        ] {
            if s.as_bytes().starts_with(kw) {
                s = s[kw.len()..].trim();
                stripped = true;
            }
        }
        if !stripped {
            break;
        }
    }
    let s = s.trim_end_matches(['*', '&', ' ', '\t']);
    let s = s.split('<').next().unwrap_or(s).trim();
    let s = s.split('[').next().unwrap_or(s).trim();
    s.rsplit('.').next().unwrap_or(s).to_string()
}

fn bind_target(
    target: &HirTarget,
    val: AbstractVal,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    match target {
        HirTarget::Ident(name) => {
            env.clear_derefs_for(name);
            let mut val = val;
            if val.num.may.lo >= 0 {
                val.neg_witness = false;
            }
            if val.alloc_id.is_none()
                && matches!(
                    val.typestate,
                    Typestate::Live {
                        cap_elems: Some(_),
                        ..
                    }
                )
            {
                val.alloc_id = Some(env.fresh_alloc_id());
            }
            // Assigning a heap allocation to a C++ reference parameter (`int * &data`)
            // or a non-local/file-scope global variable escapes ownership from the function!
            if matches!(ctx.language, "c" | "cpp")
                && !ctx.in_top_level
                && (env.ref_params.contains(name) || !env.local_vars.contains(name))
            {
                if let Some(aid) = val.alloc_id {
                    mark_alloc_escaped(aid, env);
                }
                val.heap_escaped = true;
            }
            if ctx.emit_findings
                && matches!(ctx.language, "c" | "cpp")
                && !env.in_conditional_branch
                && env.local_vars.contains(name)
                && !env.ref_params.contains(name)
                && let Some(prev) = env.vars.get(name)
                && prev.is_heap_alloc
                && !prev.heap_escaped
                && matches!(
                    prev.typestate,
                    Typestate::Live { .. }
                        | Typestate::MaybeNull {
                            from_malloc: true,
                            ..
                        }
                )
                && prev.alloc_id != val.alloc_id
            {
                let aliased = prev.alloc_id.is_some_and(|aid| {
                    env.vars
                        .iter()
                        .any(|(k, v)| k != name && v.alloc_id == Some(aid))
                });
                if !aliased {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::MemoryLeak,
                        rule_tag: "mem_leak_overwrite".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A CWE-401: overwriting unfreed local heap allocation `{name}` leaks memory"
                        ),
                    });
                }
            }
            env.set_var_with_worlds(name.clone(), val);
        }
        HirTarget::Field { base, field } => {
            let base_val = eval_expr(base, env, ctx);
            if ctx.emit_findings {
                check_pointer_deref(&base_val, base, span, env, ctx);
            }
            if let Some(aid) = val.alloc_id {
                mark_alloc_escaped(aid, env);
            }
            if let Some(k) = expr_key(base) {
                let fk = format!("{k}.{field}");
                env.clear_derefs_for(&fk);
                env.set_var_with_worlds(fk, val.clone());
                if matches!(ctx.language, "c" | "cpp")
                    && let Some(bv) = env.vars.get_mut(&k)
                {
                    let is_union = bv.hir_type.as_ref().is_some_and(|t| has_union_word(&t.raw))
                        || bv.class_name.as_deref().is_some_and(has_union_word);
                    if is_union {
                        bv.union_last = Some(Box::new(val));
                    }
                }
            }
        }
        HirTarget::Index { base, index } => {
            let idx_val = eval_expr(index, env, ctx);
            if !matches!(ctx.language, "c" | "cpp")
                && let Some(key_str) = idx_val.str_val.as_const()
            {
                if ctx.emit_findings {
                    check_http_header_key_value(key_str, &val, span, ctx.findings);
                }
                if let HirExpr::Ident { name, .. } = base.as_ref() {
                    let entry = env.vars.entry(name.clone()).or_default();
                    entry.map_entries.insert(key_str.to_string(), Box::new(val));
                    return;
                }
            }
            let base_val = eval_expr(base, env, ctx);
            if let Some(aid) = val.alloc_id {
                mark_alloc_escaped(aid, env);
            }
            if ctx.emit_findings {
                check_index_access(&base_val, base, index, &idx_val, span, env, ctx);
            }
        }
        HirTarget::Destructure(items) => {
            for item in items {
                bind_target(item, AbstractVal::unknown(), span, env, ctx);
            }
        }
        HirTarget::Wildcard => {}
    }
}

fn has_union_word(raw: &str) -> bool {
    let lower = raw.to_ascii_lowercase();
    lower
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|tok| tok.as_bytes() == C_KW_UNION)
        || lower.as_bytes().windows(5).any(|w| w == C_KW_UNION)
}

fn exec_assign(
    target: &HirTarget,
    op: AssignOp,
    value: &HirExpr,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if matches!(target, HirTarget::Wildcard) && matches!(ctx.language, "c" | "cpp") {
        let rhs = eval_expr(value, env, ctx);
        if let Some(aid) = rhs.alloc_id {
            mark_alloc_escaped(aid, env);
        }
        if let Some(raw) = ctx
            .graph_file
            .source
            .get(span.start as usize..span.end as usize)
            && let Some(eq_pos) = raw.find('=')
        {
            let lhs = raw[..eq_pos].trim();
            if let Some(inner_deref) = lhs.strip_prefix('*') {
                let inner_deref = inner_deref.trim();
                let inner_clean = inner_deref
                    .strip_prefix('(')
                    .and_then(|s| s.strip_suffix(')'))
                    .unwrap_or(inner_deref)
                    .trim();
                if let Some((ptr_name, off_iv)) =
                    parse_simple_ptr_arith(inner_clean, env, ctx.macros)
                    && let Some(mut pv) = env.vars.get(&ptr_name).cloned()
                {
                    if let Typestate::Live {
                        cap_bytes,
                        cap_elems,
                        elem_size,
                        is_stack,
                        pointee_var,
                        offset_elems,
                    } = pv.typestate
                    {
                        pv.typestate = Typestate::Live {
                            cap_bytes,
                            cap_elems,
                            elem_size,
                            is_stack,
                            pointee_var: pointee_var.clone(),
                            offset_elems: offset_elems.add_iv(off_iv),
                        };
                        if off_iv.as_exact() == Some(0)
                            && let Some(ref tv) = pointee_var
                        {
                            env.set_var_with_worlds(tv.clone(), rhs);
                        }
                    }
                    let synth = HirExpr::Ident {
                        name: ptr_name,
                        span,
                    };
                    if ctx.emit_findings {
                        check_pointer_deref(&pv, &synth, span, env, ctx);
                    }
                }
            }
        }
        return;
    }
    if let HirTarget::Ident(raw_name) = target {
        let deref_inner = raw_name.strip_prefix('*').map(str::trim).or_else(|| {
            if matches!(ctx.language, "c" | "cpp")
                && ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                    .is_some_and(|s| s.trim_start().starts_with('*'))
            {
                Some(raw_name.as_str())
            } else {
                None
            }
        });
        if let Some(inner) = deref_inner {
            let rhs = eval_expr(value, env, ctx);
            if let Some(aid) = rhs.alloc_id {
                mark_alloc_escaped(aid, env);
            }
            if let Some(pv) = env.vars.get(inner).cloned() {
                let synthetic = HirExpr::Ident {
                    name: inner.to_string(),
                    span,
                };
                if ctx.emit_findings {
                    check_pointer_deref(&pv, &synthetic, span, env, ctx);
                }
                if let Typestate::Live {
                    pointee_var: Some(ref target_var),
                    ..
                } = pv.typestate
                {
                    env.set_var_with_worlds(target_var.clone(), rhs);
                }
            }
            return;
        }
    }

    let existing_ty = match target {
        HirTarget::Ident(name) => env.vars.get(name).and_then(|v| v.hir_type.clone()),
        HirTarget::Field { base, field } => expr_key(base).and_then(|k| {
            env.vars
                .get(&format!("{k}.{field}"))
                .and_then(|v| v.hir_type.clone())
        }),
        _ => None,
    };

    let mut rhs = eval_expr_with_type_hint(value, existing_ty.as_ref(), env, ctx);

    if matches!(op, AssignOp::Assign)
        && let HirExpr::Binary {
            op: BinOp::Mul,
            left,
            right,
            ..
        } = value
        && let (Some(a), Some(b)) = (expr_key(left), expr_key(right))
    {
        rhs.from_mul_pair = Some((a, b));
    }

    let rhs_is_nonnull_assign =
        rhs.typestate != Typestate::Null && !rhs.hir_type.as_ref().is_some_and(|t| t.is_nullable);
    if let Some(ref ty) = existing_ty {
        apply_decl_type(ctx, Some(ty), Some(&ty.raw), Some(value), &mut rhs);
        if rhs_is_nonnull_assign && ty.is_nullable {
            rhs.checked_nonnull = true;
        }
    }

    let final_val = if matches!(op, AssignOp::Assign) {
        rhs
    } else {
        let cur = match target {
            HirTarget::Ident(name) => env.vars.get(name).cloned().unwrap_or_default(),
            HirTarget::Field { base, field } => expr_key(base)
                .and_then(|k| env.vars.get(&format!("{k}.{field}")).cloned())
                .unwrap_or_default(),
            _ => AbstractVal::unknown(),
        };
        apply_compound_op(op, &cur, &rhs, span, env, ctx)
    };

    bind_target(target, final_val, span, env, ctx);
}

fn apply_compound_op(
    op: AssignOp,
    lhs: &AbstractVal,
    rhs: &AbstractVal,
    span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    let mut out = lhs.clone();
    match op {
        AssignOp::AddAssign => {
            out.num = lhs.num.add_iv(rhs.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            } else if !matches!(ctx.language, "c" | "cpp") {
                out.str_val = lhs.str_val.concat(&rhs.str_val);
            }
            if ctx.emit_findings {
                check_signed_overflow(ctx, lhs, rhs, out.num, lhs.signed_bits, span);
            }
        }
        AssignOp::ConcatAssign => {
            out.str_val = lhs.str_val.concat(&rhs.str_val);
        }
        AssignOp::SubAssign => {
            out.num = lhs.num.sub_iv(rhs.num);
            out.neg_witness = true;
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if ctx.emit_findings {
                check_signed_overflow(ctx, lhs, rhs, out.num, lhs.signed_bits, span);
            }
        }
        AssignOp::MulAssign => {
            out.num = lhs.num.mul_iv(rhs.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if ctx.emit_findings {
                check_signed_overflow(ctx, lhs, rhs, out.num, lhs.signed_bits, span);
            }
        }
        AssignOp::DivAssign => {
            if ctx.emit_findings {
                check_div_zero(ctx, rhs, env, span);
            }
            out.num = lhs.num.div_iv(rhs.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
        }
        AssignOp::ModAssign => {
            if ctx.emit_findings {
                check_div_zero(ctx, rhs, env, span);
            }
            out.num = lhs.num.rem_iv(rhs.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
        }
        _ => {
            out.num = DualInterval::TOP;
        }
    }
    out
}

/// Extracts a canonical `(predicate_key, polarity)` for pure side-effect-free guards
/// used by `S_guard` Correlated Guard Disjuncts (`K <= 4`).
fn extract_guard_predicate(cond: &HirExpr) -> Option<(String, bool)> {
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => extract_guard_predicate(operand).map(|(k, p)| (k, !p)),
        HirExpr::Ident { name, .. } => Some((name.clone(), true)),
        HirExpr::Call { callee, args, .. } if args.is_empty() => {
            let fn_k = expr_key(callee)?;
            Some((format!("{fn_k}()"), true))
        }
        HirExpr::Binary {
            op: op @ (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
            left,
            right,
            ..
        } => {
            let lk = guard_atom_key(left)?;
            let rk = guard_atom_key(right)?;
            let (norm_op, pol) = match op {
                BinOp::Ne => ("==", false),
                BinOp::Eq => ("==", true),
                BinOp::Lt => ("<", true),
                BinOp::Ge => ("<", false),
                BinOp::Le => ("<=", true),
                BinOp::Gt => ("<=", false),
                _ => return None,
            };
            Some((format!("{lk}{norm_op}{rk}"), pol))
        }
        _ => None,
    }
}

fn guard_atom_key(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => Some(n.to_string()),
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(if *b { "1" } else { "0" }.to_string()),
        HirExpr::Lit {
            value: HirLiteral::Null,
            ..
        } => Some("0".to_string()),
        HirExpr::Call { callee, args, .. } if args.is_empty() => {
            Some(format!("{}()", expr_key(callee)?))
        }
        _ => expr_key(expr),
    }
}

fn apply_kotlin_braceless_early_exit_guards(
    stmt_span: Span,
    cond: &HirExpr,
    env: &mut Env,
    ctx: &AnalyzeContext<'_>,
) {
    let start = stmt_span.start.min(cond.span().start) as usize;
    let end = stmt_span.end.max(cond.span().end) as usize;
    let Some(raw) = ctx.graph_file.source.get(start..end) else {
        return;
    };
    let bytes = raw.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'(' {
            let mut depth = 1usize;
            let mut j = i + 1;
            while j < bytes.len() && depth > 0 {
                match bytes[j] {
                    b'(' => depth += 1,
                    b')' => depth -= 1,
                    _ => {}
                }
                j += 1;
            }
            if depth == 0 {
                let guard = raw[i + 1..j - 1].trim();
                let after = raw[j..].trim_start();
                let first_tok = after
                    .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .next()
                    .unwrap_or("")
                    .as_bytes();
                let is_early_exit = first_tok == KT_KW_RETURN
                    || first_tok == KT_KW_THROW
                    || first_tok == KT_KW_CONTINUE
                    || first_tok == KT_KW_BREAK;
                if is_early_exit {
                    for part in guard.split("||") {
                        let p = part.trim();
                        if let Some((lhs_s, rhs_s)) = p.split_once("!is")
                            && rhs_s.starts_with(char::is_whitespace)
                        {
                            let var = lhs_s.trim();
                            let rhs = rhs_s.trim();
                            if !rhs.ends_with('?') && !var.is_empty() {
                                refine_null_var(var, false, env);
                            }
                        } else if let Some((lhs_s, rhs_s)) = p.split_once("==") {
                            let l = lhs_s.trim();
                            let r = rhs_s.trim();
                            if is_null_ident(r) && !l.is_empty() {
                                refine_null_var(l, false, env);
                            } else if is_null_ident(l) && !r.is_empty() {
                                refine_null_var(r, false, env);
                            }
                        }
                    }
                }
                i = j;
                continue;
            }
        }
        i += 1;
    }
}

fn exec_if(
    cond: &HirExpr,
    then_body: &[HirStmt],
    else_body: &[HirStmt],
    stmt_span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    // Kotlin braceless early-exit guards (`if (other !is T) return false` / `if (x == null) return`)
    // lower with empty `then_body` in `flat.rs` and absorb subsequent statements into `cond`.
    if ctx.language == "kotlin" && then_body.is_empty() && else_body.is_empty() {
        apply_kotlin_braceless_early_exit_guards(stmt_span, cond, env, ctx);
    }

    // 1. Layer B Epistemic checks BEFORE narrowing.
    if ctx.emit_findings {
        check_ax2_bitwise_null_guard(cond, ctx.findings);
        check_ax3_sibling_null_asymmetry(cond, ctx.findings);
        check_ax2_deref_before_null(cond, env, ctx);
        let eval_const_num = |e: &HirExpr, env_ref: &Env| -> Option<i128> {
            eval_pure_const_num(e, env_ref, ctx.macros, ctx.language)
        };
        check_ax4_vacuous_guard(cond, env, &eval_const_num, ctx.language, ctx.findings);
    }

    // 2. Check correlated guard worlds (`S_guard`, `K <= 4`) when `cond` matches an already-tracked predicate!
    let guard_pred = if !expr_has_assign(cond) {
        extract_guard_predicate(cond)
    } else {
        None
    };
    if let Some((ref pred_k, pol)) = guard_pred
        && !env.guard_worlds.is_empty()
        && env
            .guard_worlds
            .iter()
            .any(|w| w.assumptions.contains_key(pred_k))
    {
        let prev_cond_flag = env.in_conditional_branch;
        let worlds = std::mem::take(&mut env.guard_worlds);
        let mut next_worlds: Vec<GuardWorld> = Vec::new();
        let mut joined_env: Option<Env> = None;

        for w in worlds {
            if !w.reachable {
                continue;
            }
            let mut w_env = env.clone();
            w_env.vars = w.vars.clone();
            w_env.guard_worlds.clear();
            w_env.in_conditional_branch = true;

            match w.assumptions.get(pred_k).copied() {
                Some(assumed) if assumed == pol => {
                    refine_env_by_cond(cond, true, &mut w_env, ctx);
                    exec_stmts(then_body, &mut w_env, ctx);
                    if w_env.reachable {
                        next_worlds.push(GuardWorld {
                            assumptions: w.assumptions.clone(),
                            vars: w_env.vars.clone(),
                            reachable: true,
                        });
                        joined_env = Some(match joined_env {
                            Some(prev) => prev.join(&w_env),
                            None => w_env,
                        });
                    }
                }
                Some(_) => {
                    refine_env_by_cond(cond, false, &mut w_env, ctx);
                    exec_stmts(else_body, &mut w_env, ctx);
                    if w_env.reachable {
                        next_worlds.push(GuardWorld {
                            assumptions: w.assumptions.clone(),
                            vars: w_env.vars.clone(),
                            reachable: true,
                        });
                        joined_env = Some(match joined_env {
                            Some(prev) => prev.join(&w_env),
                            None => w_env,
                        });
                    }
                }
                None => {
                    let mut te = w_env.clone();
                    let mut ee = w_env;
                    refine_env_by_cond(cond, true, &mut te, ctx);
                    refine_env_by_cond(cond, false, &mut ee, ctx);
                    exec_stmts(then_body, &mut te, ctx);
                    exec_stmts(else_body, &mut ee, ctx);
                    if te.reachable && next_worlds.len() < MAX_GUARD_WORLDS {
                        let mut a = w.assumptions.clone();
                        a.insert(pred_k.clone(), pol);
                        next_worlds.push(GuardWorld {
                            assumptions: a,
                            vars: te.vars.clone(),
                            reachable: true,
                        });
                    }
                    if ee.reachable && next_worlds.len() < MAX_GUARD_WORLDS {
                        let mut a = w.assumptions.clone();
                        a.insert(pred_k.clone(), !pol);
                        next_worlds.push(GuardWorld {
                            assumptions: a,
                            vars: ee.vars.clone(),
                            reachable: true,
                        });
                    }
                    let sub_j = te.join(&ee);
                    if sub_j.reachable {
                        joined_env = Some(match joined_env {
                            Some(prev) => prev.join(&sub_j),
                            None => sub_j,
                        });
                    }
                }
            }
        }

        if let Some(mut j) = joined_env {
            j.in_conditional_branch = prev_cond_flag;
            if next_worlds.len() <= MAX_GUARD_WORLDS {
                j.guard_worlds = next_worlds;
            }
            *env = j;
        } else {
            env.reachable = false;
        }
        return;
    }

    // 3. Static condition folding (when no embedded assignment).
    let cond_bool = if expr_has_assign(cond) {
        None
    } else {
        eval_cond_static(cond, env, ctx)
    };

    match cond_bool {
        Some(true) => {
            refine_env_by_cond(cond, true, env, ctx);
            exec_stmts(then_body, env, ctx);
        }
        Some(false) => {
            refine_env_by_cond(cond, false, env, ctx);
            exec_stmts(else_body, env, ctx);
        }
        None => {
            let (mut then_env, mut else_env) = eval_cond_branch_envs(cond, env, ctx);
            refine_env_by_cond(cond, true, &mut then_env, ctx);
            refine_env_by_cond(cond, false, &mut else_env, ctx);
            let prev_cond_flag = env.in_conditional_branch;
            then_env.in_conditional_branch = true;
            else_env.in_conditional_branch = true;

            // Round 7 Go `(T, error)` error-channel branch polarity & fallthrough tracking.
            let go_err_check = if ctx.language == "go" {
                detect_go_err_nil_check(cond, env)
            } else {
                None
            };
            if let Some((ref err_var, ref val_var, is_ne_nil)) = go_err_check {
                if is_ne_nil {
                    then_env.go_err_active_nonnull.insert(err_var.clone());
                    if let Some(vv) = then_env.vars.get_mut(val_var) {
                        vv.go_err_maybe_nil_ptr = true;
                    }
                    if let Some(vv) = else_env.vars.get_mut(val_var) {
                        vv.go_err_maybe_nil_ptr = false;
                    }
                } else {
                    else_env.go_err_active_nonnull.insert(err_var.clone());
                    if let Some(vv) = else_env.vars.get_mut(val_var) {
                        vv.go_err_maybe_nil_ptr = true;
                    }
                    if let Some(vv) = then_env.vars.get_mut(val_var) {
                        vv.go_err_maybe_nil_ptr = false;
                    }
                }
            }

            exec_stmts(then_body, &mut then_env, ctx);
            exec_stmts(else_body, &mut else_env, ctx);

            let mut joined = then_env.join(&else_env);
            joined.in_conditional_branch = prev_cond_flag;

            // Populate `S_guard` correlated worlds (`K <= 4`) when both branches survive!
            if let Some((pred_k, pol)) = guard_pred
                && then_env.reachable
                && else_env.reachable
            {
                let mut worlds = Vec::with_capacity(2);
                let mut a_then = BTreeMap::new();
                a_then.insert(pred_k.clone(), pol);
                worlds.push(GuardWorld {
                    assumptions: a_then,
                    vars: then_env.vars.clone(),
                    reachable: true,
                });
                let mut a_else = BTreeMap::new();
                a_else.insert(pred_k, !pol);
                worlds.push(GuardWorld {
                    assumptions: a_else,
                    vars: else_env.vars.clone(),
                    reachable: true,
                });
                joined.guard_worlds = worlds;
                // Recompute joined vars cleanly from worlds
                joined.vars = join_var_maps(&then_env.vars, &else_env.vars);
            }

            *env = joined;
        }
    }
}

/// Detects `err != nil` (returns `(err_var, val_var, true)`) or `err == nil` (`false`) for Go.
fn detect_go_err_nil_check(cond: &HirExpr, env: &Env) -> Option<(String, String, bool)> {
    let HirExpr::Binary {
        op: op @ (BinOp::Ne | BinOp::Eq),
        left,
        right,
        ..
    } = cond
    else {
        return None;
    };
    let err_name = if is_null_lit(right) {
        expr_key(left)?
    } else if is_null_lit(left) {
        expr_key(right)?
    } else {
        return None;
    };
    let val_var = env.go_err_pairs.get(&err_name)?.clone();
    Some((err_name, val_var, matches!(op, BinOp::Ne)))
}

fn check_ax2_deref_before_null(cond: &HirExpr, env: &Env, ctx: &mut AnalyzeContext<'_>) {
    if !matches!(ctx.language, "c" | "cpp") {
        return;
    }
    let mut null_checked = Vec::new();
    collect_null_checked_vars(cond, &mut null_checked);
    for var in null_checked {
        if let Some(deref_span) = env.derefed_before_null_check.get(&var) {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::Epistemic,
                violation: ViolationKind::NullDeref,
                rule_tag: "ax2_deref_before_null_check".to_string(),
                span: *deref_span,
                line_override: None,
                message: format!(
                    "Ax2 epistemic contradiction: `{var}` was dereferenced before being checked for NULL"
                ),
            });
        }
    }
}

fn collect_null_checked_vars(expr: &HirExpr, out: &mut Vec<String>) {
    match expr {
        HirExpr::Binary {
            op: BinOp::Eq | BinOp::Ne,
            left,
            right,
            ..
        } => {
            if is_null_lit(right)
                && let Some(k) = expr_key(left)
            {
                out.push(k);
            } else if is_null_lit(left)
                && let Some(k) = expr_key(right)
            {
                out.push(k);
            }
        }
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            if let Some(k) = expr_key(operand) {
                out.push(k);
            }
        }
        HirExpr::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            right,
            ..
        } => {
            collect_null_checked_vars(left, out);
            collect_null_checked_vars(right, out);
        }
        _ => {}
    }
}

fn expr_has_assign(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::AssignExpr { .. } => true,
        HirExpr::Binary { left, right, .. } => expr_has_assign(left) || expr_has_assign(right),
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. } => expr_has_assign(operand),
        HirExpr::Call { callee, args, .. } => {
            expr_has_assign(callee) || args.iter().any(|a| expr_has_assign(&a.value))
        }
        _ => false,
    }
}

fn eval_cond_branch_envs(cond: &HirExpr, env: &Env, ctx: &mut AnalyzeContext<'_>) -> (Env, Env) {
    match cond {
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            let (mut lt, le) = eval_cond_branch_envs(left, env, ctx);
            refine_env_by_cond(left, true, &mut lt, ctx);
            if !lt.reachable {
                return (lt, le);
            }
            let (rt, re) = eval_cond_branch_envs(right, &lt, ctx);
            (rt, le.join(&re))
        }
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            let (lt, mut le) = eval_cond_branch_envs(left, env, ctx);
            refine_env_by_cond(left, false, &mut le, ctx);
            if !le.reachable {
                return (lt, le);
            }
            let (rt, re) = eval_cond_branch_envs(right, &le, ctx);
            (lt.join(&rt), re)
        }
        _ => {
            let mut after = env.clone();
            let _ = eval_expr(cond, &mut after, ctx);
            (after.clone(), after)
        }
    }
}

fn eval_cond_static(cond: &HirExpr, env: &Env, ctx: &mut AnalyzeContext<'_>) -> Option<bool> {
    match cond {
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => {
            if matches!(ctx.language, "c" | "cpp") {
                let mname = if *b {
                    std::str::from_utf8(b"true").unwrap_or("")
                } else {
                    std::str::from_utf8(b"false").unwrap_or("")
                };
                if let Some(MacroVal::Int { val, .. }) = ctx.macros.lookup(mname) {
                    return Some(val != 0);
                }
            }
            Some(*b)
        }
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => Some(*n != 0),
        HirExpr::Ident { name, .. } => {
            if let Some(v) = env.vars.get(name) {
                if let Some(n) = v.num.as_exact() {
                    return Some(n != 0);
                }
                if v.typestate == Typestate::Null {
                    return Some(false);
                }
            }
            if let Some(MacroVal::Int { val: n, .. }) = ctx.macros.lookup(name) {
                return Some(n != 0);
            }
            None
        }
        HirExpr::Call { callee, args, .. } if args.is_empty() => {
            let fn_name = match callee.as_ref() {
                HirExpr::Ident { name, .. } => name.as_str(),
                HirExpr::Field { field, .. } => field.as_str(),
                _ => return None,
            };
            if let Some(sum) = ctx.summaries.lookup(None, fn_name)
                && let Some(ref rv) = sum.return_val
                && let Some(n) = rv.num.as_exact()
            {
                return Some(n != 0);
            }
            None
        }
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => eval_cond_static(operand, env, ctx).map(|b| !b),
        HirExpr::Binary {
            op, left, right, ..
        } => {
            if matches!(op, BinOp::And) {
                let l = eval_cond_static(left, env, ctx);
                if l == Some(false) {
                    return Some(false);
                }
                let r = eval_cond_static(right, env, ctx);
                return match (l, r) {
                    (Some(true), Some(b)) => Some(b),
                    (_, Some(false)) => Some(false),
                    _ => None,
                };
            }
            if matches!(op, BinOp::Or) {
                let l = eval_cond_static(left, env, ctx);
                if l == Some(true) {
                    return Some(true);
                }
                let r = eval_cond_static(right, env, ctx);
                return match (l, r) {
                    (Some(false), Some(b)) => Some(b),
                    (_, Some(true)) => Some(true),
                    _ => None,
                };
            }
            let l_num = eval_pure_const_num(left, env, ctx.macros, ctx.language);
            let r_num = eval_pure_const_num(right, env, ctx.macros, ctx.language);
            if let (Some(a), Some(b)) = (l_num, r_num) {
                return match op {
                    BinOp::Eq => Some(a == b),
                    BinOp::Ne => Some(a != b),
                    BinOp::Lt => Some(a < b),
                    BinOp::Le => Some(a <= b),
                    BinOp::Gt => Some(a > b),
                    BinOp::Ge => Some(a >= b),
                    _ => None,
                };
            }
            if matches!(op, BinOp::Eq | BinOp::Ne) {
                let is_eq = matches!(op, BinOp::Eq);
                if is_null_lit(right)
                    && let Some(k) = expr_key(left)
                    && let Some(v) = env.vars.get(&k)
                {
                    return match v.typestate {
                        Typestate::Null => Some(is_eq),
                        Typestate::Live { .. } => Some(!is_eq),
                        _ => None,
                    };
                }
                if is_null_lit(left)
                    && let Some(k) = expr_key(right)
                    && let Some(v) = env.vars.get(&k)
                {
                    return match v.typestate {
                        Typestate::Null => Some(is_eq),
                        Typestate::Live { .. } => Some(!is_eq),
                        _ => None,
                    };
                }
            }
            if matches!(op, BinOp::In | BinOp::NotIn) {
                let mut e2 = env.clone();
                let mut dummy = Vec::new();
                let mut sub_ctx = AnalyzeContext {
                    language: ctx.language,
                    graph_file: ctx.graph_file,
                    macros: ctx.macros,
                    headers: ctx.headers,
                    summaries: ctx.summaries,
                    findings: &mut dummy,
                    return_vals: None,
                    emit_findings: false,
                    strict_oom: false,
                    in_top_level: ctx.in_top_level,
                    in_repr_or_str: ctx.in_repr_or_str,
                    fn_name: ctx.fn_name,
                    fmt_witnesses: ctx.fmt_witnesses,
                    file_fns: ctx.file_fns,
                    external_imports: ctx.external_imports,
                    expr_depth: ctx.expr_depth,
                };
                let lv = eval_expr(left, &mut e2, &mut sub_ctx);
                let rv = eval_expr(right, &mut e2, &mut sub_ctx);
                if let (Some(sub), Some(hay)) = (lv.str_val.as_const(), rv.str_val.as_const()) {
                    let has = hay.contains(sub);
                    return Some(if matches!(op, BinOp::In) { has } else { !has });
                }
            }
            None
        }
        _ => None,
    }
}

fn refine_env_by_cond(cond: &HirExpr, truth: bool, env: &mut Env, ctx: &AnalyzeContext<'_>) {
    // Kotlin `x !is T` and `x is T` type-test smart-casts (Kotlin Language Spec §Type checks and casts).
    if ctx.language == "kotlin"
        && !matches!(
            cond,
            HirExpr::Binary {
                op: BinOp::And | BinOp::Or,
                ..
            } | HirExpr::Unary {
                op: UnaryOp::Not,
                ..
            }
        )
        && let Some(raw) = ctx
            .graph_file
            .source
            .get(cond.span().start as usize..cond.span().end as usize)
    {
        if let Some((lhs_s, rhs_s)) = raw.split_once("!is")
            && rhs_s.starts_with(char::is_whitespace)
        {
            let var = lhs_s.trim().trim_start_matches('(').trim();
            let rhs = rhs_s.trim().trim_end_matches(')').trim();
            if !truth && !rhs.ends_with('?') && !var.is_empty() {
                refine_null_var(var, false, env);
                return;
            }
        } else if let Some((lhs_s, rhs_s)) = raw.split_once(" is ") {
            let var = lhs_s.trim().trim_start_matches('(').trim();
            let rhs = rhs_s.trim().trim_end_matches(')').trim();
            if truth && !rhs.ends_with('?') && !var.is_empty() {
                refine_null_var(var, false, env);
                return;
            }
        }
    }
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            refine_env_by_cond(operand, !truth, env, ctx);
        }
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            if truth {
                refine_env_by_cond(left, true, env, ctx);
                refine_env_by_cond(right, true, env, ctx);
            }
        }
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            if !truth {
                refine_env_by_cond(left, false, env, ctx);
                refine_env_by_cond(right, false, env, ctx);
            }
        }
        HirExpr::Call { callee, args, .. } => {
            if truth && !apply_m1_regex_guard(args, env) {
                mark_opaque_predicate_args(callee, args, env, ctx);
            }
        }
        HirExpr::Binary {
            op: op @ (BinOp::Eq | BinOp::Ne | BinOp::Is | BinOp::IsNot),
            left,
            right,
            ..
        } => {
            let is_eq = matches!(op, BinOp::Eq | BinOp::Is);
            let effective_true = match (
                op,
                eval_pure_const_num(right, env, ctx.macros, ctx.language),
            ) {
                (BinOp::Eq, Some(1)) | (BinOp::Ne, Some(0)) => truth,
                (BinOp::Eq, Some(0)) => !truth,
                _ => false,
            };
            if effective_true
                && let HirExpr::Call { callee, args, .. } = left.as_ref()
                && !apply_m1_regex_guard(args, env)
            {
                mark_opaque_predicate_args(callee, args, env, ctx);
            }

            let is_null_branch = if is_eq { truth } else { !truth };
            // C# `x is not null` lowered as `BinOp::Is(x, Unary(Not, null))` or `BinOp::IsNot(x, null)`.
            let right_is_not_null_pat = matches!(op, BinOp::Is)
                && matches!(
                    right.as_ref(),
                    HirExpr::Unary {
                        op: UnaryOp::Not,
                        operand,
                        ..
                    } if is_null_lit(operand)
                );
            if right_is_not_null_pat && let Some(k) = expr_key(left) {
                refine_null_var(&k, !truth, env);
            } else if is_null_lit(right)
                && let Some(k) = expr_key(left)
            {
                refine_null_var(&k, is_null_branch, env);
                if ctx.language == "go"
                    && let Some(val_var) = env.go_err_pairs.get(&k).cloned()
                    && let Some(vv) = env.vars.get_mut(&val_var)
                {
                    if is_null_branch {
                        vv.go_err_maybe_nil_ptr = false;
                        vv.checked_nonnull = true;
                    } else {
                        vv.go_err_maybe_nil_ptr = true;
                    }
                }
            } else if is_null_lit(left)
                && let Some(k) = expr_key(right)
            {
                refine_null_var(&k, is_null_branch, env);
                if ctx.language == "go"
                    && let Some(val_var) = env.go_err_pairs.get(&k).cloned()
                    && let Some(vv) = env.vars.get_mut(&val_var)
                {
                    if is_null_branch {
                        vv.go_err_maybe_nil_ptr = false;
                        vv.checked_nonnull = true;
                    } else {
                        vv.go_err_maybe_nil_ptr = true;
                    }
                }
            } else if matches!(op, BinOp::Is | BinOp::IsNot)
                && matches!(ctx.language, "kotlin" | "csharp" | "swift" | "python")
                && let Some(k) = expr_key(left)
            {
                // Kotlin `other !is Alias<*>` / `value is String`, C# `x is Foo` / `x is not Foo`:
                // matching a non-nullable type smart-casts `left` to non-null!
                let rhs_src = ctx
                    .graph_file
                    .source
                    .get(right.span().start as usize..right.span().end as usize)
                    .unwrap_or("")
                    .trim();
                let rhs_nullable = rhs_src.ends_with('?');
                let proves_nonnull =
                    matches!((op, truth), (BinOp::Is, true) | (BinOp::IsNot, false));
                if !rhs_nullable && proves_nonnull {
                    refine_null_var(&k, false, env);
                }
            }

            if let (Some(k), Some(c)) = (
                expr_key(left),
                eval_pure_const_num(right, env, ctx.macros, ctx.language),
            ) {
                if (is_eq && truth) || (!is_eq && !truth) {
                    if let Some(v) = env.vars.get_mut(&k) {
                        v.num = DualInterval::exact(c);
                        if c != 0 {
                            v.checked_nonzero = true;
                        }
                    }
                } else if let Some(v) = env.vars.get_mut(&k) {
                    if c == 0 {
                        v.checked_nonzero = true;
                        v.maybe_zero_fallthrough = false;
                    }
                    v.num = v.num.refine_ne(c);
                    if v.num.may.is_empty() {
                        env.reachable = false;
                    }
                }
            } else if let (Some(k), Some(c)) = (
                expr_key(right),
                eval_pure_const_num(left, env, ctx.macros, ctx.language),
            ) {
                if (is_eq && truth) || (!is_eq && !truth) {
                    if let Some(v) = env.vars.get_mut(&k) {
                        v.num = DualInterval::exact(c);
                        if c != 0 {
                            v.checked_nonzero = true;
                        }
                    }
                } else if let Some(v) = env.vars.get_mut(&k) {
                    if c == 0 {
                        v.checked_nonzero = true;
                        v.maybe_zero_fallthrough = false;
                    }
                    v.num = v.num.refine_ne(c);
                    if v.num.may.is_empty() {
                        env.reachable = false;
                    }
                }
            }

            if let HirExpr::Call { callee, args, .. } = left.as_ref()
                && !has_anchored_regex_arg(args, env)
            {
                mark_opaque_predicate_args(callee, args, env, ctx);
            }
            if let HirExpr::Call { callee, args, .. } = right.as_ref()
                && !has_anchored_regex_arg(args, env)
            {
                mark_opaque_predicate_args(callee, args, env, ctx);
            }
        }
        HirExpr::Binary {
            op: op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
            left,
            right,
            ..
        } => {
            if !truth {
                record_mul_overflow_guard(left, right, *op, env);
            }

            let eff_op = if truth { *op } else { invert_cmp(*op) };
            if let Some(k) = expr_key(left) {
                if let Some(c) = eval_pure_const_num(right, env, ctx.macros, ctx.language) {
                    apply_numeric_refinement(&k, eff_op, c, env);
                } else {
                    let v = env.vars.entry(k).or_default();
                    match eff_op {
                        BinOp::Lt | BinOp::Le => v.checked_upper = true,
                        BinOp::Gt | BinOp::Ge => v.checked_lower_nonneg = true,
                        _ => {}
                    }
                }
            } else if let Some(k) = expr_key(right) {
                if let Some(c) = eval_pure_const_num(left, env, ctx.macros, ctx.language) {
                    apply_numeric_refinement(&k, flip_cmp(eff_op), c, env);
                } else {
                    let v = env.vars.entry(k).or_default();
                    match flip_cmp(eff_op) {
                        BinOp::Lt | BinOp::Le => v.checked_upper = true,
                        BinOp::Gt | BinOp::Ge => v.checked_lower_nonneg = true,
                        _ => {}
                    }
                }
            } else if let (
                HirExpr::Binary {
                    op: BinOp::Sub,
                    left: sub_l,
                    right: sub_r,
                    ..
                },
                Some(c),
            ) = (
                left.as_ref(),
                eval_pure_const_num(right, env, ctx.macros, ctx.language),
            ) && let Some(k) = expr_key(sub_l)
                && let Some(shift) = eval_pure_const_num(sub_r, env, ctx.macros, ctx.language)
            {
                apply_numeric_refinement(&k, eff_op, c.saturating_add(shift), env);
                if let Some(v) = env.vars.get_mut(&k) {
                    v.neg_witness = true;
                }
            }
            if let HirExpr::Call { callee, args, .. } = left.as_ref() {
                mark_opaque_predicate_args(callee, args, env, ctx);
                if matches!(eff_op, BinOp::Gt | BinOp::Ge | BinOp::Ne) {
                    mark_args_checked_nonzero(args, env);
                }
            }
            if let HirExpr::Call { callee, args, .. } = right.as_ref() {
                mark_opaque_predicate_args(callee, args, env, ctx);
                if matches!(flip_cmp(eff_op), BinOp::Gt | BinOp::Ge | BinOp::Ne) {
                    mark_args_checked_nonzero(args, env);
                }
            }
        }
        HirExpr::AssignExpr {
            target: HirTarget::Ident(name),
            ..
        } => {
            refine_null_var(name, !truth, env);
        }
        HirExpr::Binary {
            op: op @ (BinOp::In | BinOp::NotIn),
            left,
            right,
            ..
        } => {
            let excludes = matches!((op, truth), (BinOp::In, false) | (BinOp::NotIn, true));
            if excludes
                && let HirExpr::Lit {
                    value: HirLiteral::Str(sub),
                    ..
                } = left.as_ref()
                && let Some(k) = expr_key(right)
                && let Some(v) = env.vars.get_mut(&k)
            {
                v.str_val = v.str_val.exclude_substring(sub);
            }
        }
        HirExpr::Field { base, field, .. } => {
            if ctx.language == "csharp" && field.as_bytes() == CS_PROP_HAS_VALUE {
                if let Some(k) = expr_key(base) {
                    refine_null_var(&k, !truth, env);
                }
            } else if truth && let Some(k) = expr_key(base) {
                // Truthy field/optional-chain condition (`if (obj?.prop)` / `obj.prop ? ... : ...`)
                // proves `obj` is non-null on the true branch!
                refine_null_var(&k, false, env);
            }
        }
        HirExpr::Ident { name, .. } => {
            refine_null_var(name, !truth, env);
        }
        _ => {}
    }
}

fn mark_args_checked_nonzero(args: &[ironoak_hir::HirArg], env: &mut Env) {
    for a in args {
        if let Some(k) = expr_key(&a.value)
            && let Some(v) = env.vars.get_mut(&k)
        {
            v.checked_nonzero = true;
            v.is_exact_zero_float = false;
            v.maybe_zero_fallthrough = false;
            if v.num.must.is_some_and(|m| m.as_exact() == Some(0)) {
                v.num.must = None;
            }
        }
    }
}

fn record_mul_overflow_guard(left: &HirExpr, right: &HirExpr, op: BinOp, env: &mut Env) {
    let pair = match (op, left, right) {
        (
            BinOp::Lt | BinOp::Le,
            HirExpr::Binary {
                op: BinOp::Div,
                right: denom,
                ..
            },
            other,
        )
        | (
            BinOp::Gt | BinOp::Ge,
            other,
            HirExpr::Binary {
                op: BinOp::Div,
                right: denom,
                ..
            },
        ) => {
            if let (Some(a), Some(b)) = (expr_key(denom), expr_key(other)) {
                Some((a, b))
            } else {
                None
            }
        }
        _ => None,
    };
    if let Some((a, b)) = pair {
        env.mul_overflow_guarded.insert((a, b));
    }
}

fn refine_null_var(k: &str, is_null: bool, env: &mut Env) {
    if let Some(v) = env.vars.get_mut(k) {
        if is_null {
            if matches!(v.typestate, Typestate::Live { .. }) {
                env.reachable = false;
            } else {
                v.typestate = Typestate::Null;
            }
        } else if v.typestate == Typestate::Null {
            env.reachable = false;
        } else {
            v.typestate = v.typestate.promote_non_null();
            v.checked_nonnull = true;
            v.go_err_maybe_nil_ptr = false;
        }
    }
}

fn apply_numeric_refinement(k: &str, op: BinOp, c: i128, env: &mut Env) {
    let v = env.vars.entry(k.to_string()).or_default();
    let bound = match op {
        BinOp::Ge => {
            if c >= 0 {
                v.checked_lower_nonneg = true;
            }
            if c == 0 {
                v.checked_zero_inclusive_half_guard = true;
            }
            if c > 0 {
                v.checked_lower_gt_zero = true;
                v.checked_nonzero = true;
            }
            Interval::range(c, INF)
        }
        BinOp::Gt => {
            if c >= -1 {
                v.checked_lower_nonneg = true;
            }
            if c >= 0 {
                v.checked_lower_gt_zero = true;
                v.checked_nonzero = true;
            }
            Interval::range(c.saturating_add(1), INF)
        }
        BinOp::Lt => {
            v.checked_upper = true;
            if c <= 0 {
                v.checked_upper_lt_zero = true;
                v.checked_nonzero = true;
            }
            Interval::range(NEG_INF, c.saturating_sub(1))
        }
        BinOp::Le => {
            v.checked_upper = true;
            if c == 0 {
                v.checked_zero_inclusive_half_guard = true;
            }
            if c < 0 {
                v.checked_upper_lt_zero = true;
                v.checked_nonzero = true;
            }
            Interval::range(NEG_INF, c)
        }
        _ => return,
    };
    v.num = v.num.refine(bound);
    if v.num.may.is_empty() {
        env.reachable = false;
    }
}

fn has_anchored_regex_arg(args: &[ironoak_hir::HirArg], env: &Env) -> bool {
    args.iter().any(|a| {
        let lit_str = match &a.value {
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => Some(s.clone()),
            HirExpr::Lit {
                value: HirLiteral::Regex { pattern, .. },
                ..
            } => Some(pattern.clone()),
            HirExpr::Ident { name, .. } => env
                .vars
                .get(name)
                .and_then(|v| v.str_val.as_const().map(str::to_string)),
            _ => None,
        };
        lit_str
            .as_deref()
            .and_then(CharSet::from_anchored_regex_literal)
            .is_some()
    })
}

fn apply_m1_regex_guard(args: &[ironoak_hir::HirArg], env: &mut Env) -> bool {
    if args.len() < 2 {
        return false;
    }
    let mut regex_cs: Option<(usize, CharSet)> = None;
    for (idx, a) in args.iter().enumerate() {
        let lit_str = match &a.value {
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => Some(s.clone()),
            HirExpr::Lit {
                value: HirLiteral::Regex { pattern, .. },
                ..
            } => Some(pattern.clone()),
            HirExpr::Ident { name, .. } => env
                .vars
                .get(name)
                .and_then(|v| v.str_val.as_const().map(str::to_string)),
            _ => None,
        };
        if let Some(s) = lit_str
            && let Some(cs) = CharSet::from_anchored_regex_literal(&s)
        {
            regex_cs = Some((idx, cs));
            break;
        }
    }
    if let Some((re_idx, cs)) = regex_cs {
        for (idx, a) in args.iter().enumerate() {
            if idx == re_idx {
                continue;
            }
            if let Some(k) = expr_key(&a.value)
                && let Some(v) = env.vars.get_mut(&k)
            {
                v.str_val = v.str_val.narrow_charset(cs);
            }
        }
        return true;
    }
    false
}

fn mark_opaque_predicate_args(
    callee: &HirExpr,
    args: &[ironoak_hir::HirArg],
    env: &mut Env,
    ctx: &AnalyzeContext<'_>,
) {
    let fn_name = match callee {
        HirExpr::Ident { name, .. } => name.as_str(),
        HirExpr::Field { field, .. } => field.as_str(),
        _ => "",
    };
    if ctx.summaries.lookup(None, fn_name).is_some() {
        return;
    }
    for a in args {
        if let Some(k) = expr_key(&a.value)
            && let Some(v) = env.vars.get_mut(&k)
        {
            v.str_val = v.str_val.mark_passed_opaque_call();
            v.opaque_guarded = true;
        }
    }
}

fn invert_cmp(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Ge,
        BinOp::Le => BinOp::Gt,
        BinOp::Gt => BinOp::Le,
        BinOp::Ge => BinOp::Lt,
        BinOp::Eq => BinOp::Ne,
        BinOp::Ne => BinOp::Eq,
        other => other,
    }
}

fn flip_cmp(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        other => other,
    }
}

fn exec_switch(
    scrutinee: &HirExpr,
    arms: &[ironoak_hir::HirSwitchArm],
    default: &[HirStmt],
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let sv = eval_expr(scrutinee, env, ctx);
    let exact_int = sv.num.as_exact();
    let exact_str = sv.str_val.as_const().map(str::to_string);

    if exact_int.is_some() || exact_str.is_some() {
        let mut matched_idx: Option<usize> = None;
        for (idx, arm) in arms.iter().enumerate() {
            for pat in &arm.patterns {
                let pv = eval_expr(pat, env, ctx);
                let hit_int = exact_int.is_some() && pv.num.as_exact() == exact_int;
                let hit_str =
                    exact_str.is_some() && pv.str_val.as_const().map(str::to_string) == exact_str;
                if hit_int || hit_str {
                    matched_idx = Some(idx);
                    break;
                }
            }
            if matched_idx.is_some() {
                break;
            }
        }
        if let Some(start_idx) = matched_idx {
            let mut cur_env = env.clone();
            for arm in &arms[start_idx..] {
                exec_stmts(&arm.body, &mut cur_env, ctx);
                if !arm.falls_through || !cur_env.reachable {
                    break;
                }
            }
            if !stmts_end_with_return(&arms[start_idx].body) {
                cur_env.reachable = true;
            }
            *env = cur_env;
            return;
        } else if !default.is_empty() {
            let mut cur_env = env.clone();
            exec_stmts(default, &mut cur_env, ctx);
            if !stmts_end_with_return(default) {
                cur_env.reachable = true;
            }
            *env = cur_env;
            return;
        }
    }

    let mut joined: Option<Env> = None;
    for arm in arms {
        let mut a_env = env.clone();
        exec_stmts(&arm.body, &mut a_env, ctx);
        if !stmts_end_with_return(&arm.body) {
            a_env.reachable = true;
        }
        joined = Some(match joined {
            Some(prev) => prev.join(&a_env),
            None => a_env,
        });
    }
    if !default.is_empty() {
        let mut d_env = env.clone();
        exec_stmts(default, &mut d_env, ctx);
        if !stmts_end_with_return(default) {
            d_env.reachable = true;
        }
        joined = Some(match joined {
            Some(prev) => prev.join(&d_env),
            None => d_env,
        });
    }
    if let Some(j) = joined {
        *env = j;
    }
}

fn stmts_end_with_return(stmts: &[HirStmt]) -> bool {
    matches!(
        stmts.last(),
        Some(HirStmt::Return { .. } | HirStmt::Throw { .. })
    )
}

struct LoopParts<'a> {
    init: Option<&'a HirStmt>,
    cond: Option<&'a HirExpr>,
    update: Option<&'a HirStmt>,
    iter_var: Option<&'a HirTarget>,
    iter_expr: Option<&'a HirExpr>,
    body: &'a [HirStmt],
}

/// Returns `true` iff `body` is a single-shot loop (`while (1) { ...; break; }`) that
/// ends with a top-level `break` and contains no `continue` jumping back to the header.
fn is_single_shot_loop_body(body: &[HirStmt]) -> bool {
    matches!(body.last(), Some(HirStmt::Break { .. })) && !stmts_have_continue(body)
}

fn stmts_have_continue(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::Continue { .. } => return true,
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_have_continue(then_body) || stmts_have_continue(else_body) {
                    return true;
                }
            }
            HirStmt::Block { stmts: b, .. } => {
                if stmts_have_continue(b) {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. }
                if arms.iter().any(|a| stmts_have_continue(&a.body))
                    || stmts_have_continue(default) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// O(1) Ascending & Descending Hoare Inductive Loop Summaries (ZERO loop execution!).
fn exec_loop(parts: LoopParts<'_>, env: &mut Env, ctx: &mut AnalyzeContext<'_>) {
    if let Some(init_st) = parts.init {
        exec_stmt(init_st, env, ctx);
    }

    // Single-shot `while (1) { ...; break; }` / `for (;;) { ...; break; }` executes EXACTLY ONCE!
    // Preserves exact values, `neg_witness` clearing, and correlated `guard_worlds` without widening!
    let cond_always_true = match parts.cond {
        None if parts.iter_var.is_none() => true,
        Some(c) if !expr_has_assign(c) => eval_cond_static(c, env, ctx) == Some(true),
        _ => false,
    };
    if cond_always_true && is_single_shot_loop_body(parts.body) {
        exec_stmts(&parts.body[..parts.body.len() - 1], env, ctx);
        return;
    }

    env.derefed_before_null_check.clear();
    env.guard_worlds.clear();

    // Python `for i in range(...)`: exact O(1) inductive summary.
    if let (Some(HirTarget::Ident(iv)), Some(HirExpr::Call { callee, args, .. })) =
        (parts.iter_var, parts.iter_expr)
        && let HirExpr::Ident { name, .. } = callee.as_ref()
        && name.as_bytes() == b"range"
    {
        let range_iv = match args.len() {
            1 => eval_pure_const_num(&args[0].value, env, ctx.macros, ctx.language)
                .map(|n| DualInterval::inductive_range(0, n - 1)),
            2 => match (
                eval_pure_const_num(&args[0].value, env, ctx.macros, ctx.language),
                eval_pure_const_num(&args[1].value, env, ctx.macros, ctx.language),
            ) {
                (Some(a), Some(b)) if a < b => Some(DualInterval::inductive_range(a, b - 1)),
                _ => None,
            },
            _ => None,
        };
        if let Some(ind_iv) = range_iv {
            let mut body_env = env.clone();
            let mut av = AbstractVal::unknown();
            av.num = ind_iv;
            body_env.vars.insert(iv.clone(), av);
            exec_stmts(parts.body, &mut body_env, ctx);
            *env = env.join(&body_env);
            return;
        }
    }

    // Counted ascending or descending `for`/`while` loop: O(1) Hoare summary.
    let step_opt = parts
        .update
        .and_then(extract_induction_step)
        .or_else(|| extract_body_induction_step(parts.body));
    if let (Some(c), Some((ivar, step))) = (parts.cond, step_opt)
        && let Some((bound_op, bound_val)) =
            extract_induction_bound(c, &ivar, env, ctx.macros, ctx.language)
        && let Some(init_val) = env.vars.get(&ivar).and_then(|v| v.num.as_exact())
        && let Some((body_iv, exit_val)) =
            compute_hoare_loop_interval(init_val, step, bound_op, bound_val)
    {
        let mut body_env = env.clone();
        if let Some(v) = body_env.vars.get_mut(&ivar) {
            v.num = body_iv;
            v.str_val = StringTemplate::default();
            v.checked_lower_nonneg = body_iv.may.lo >= 0;
            v.checked_upper = body_iv.may.hi < INF;
        }
        exec_stmts(parts.body, &mut body_env, ctx);
        let mut post_env = body_env;
        post_env.reachable = true;
        if let Some(v) = post_env.vars.get_mut(&ivar) {
            v.num = DualInterval::exact(exit_val);
        }
        *env = post_env;
        return;
    }

    // General loop: 1 widened abstract pass.
    let pre = env.clone();
    let mut body_env = env.clone();
    if let Some(c) = parts.cond {
        if expr_has_assign(c) {
            let (bt, _) = eval_cond_branch_envs(c, &body_env, ctx);
            body_env = bt;
        } else if let Some(false) = eval_cond_static(c, env, ctx) {
            return;
        }
        refine_env_by_cond(c, true, &mut body_env, ctx);
    }
    if let Some(HirTarget::Ident(iv)) = parts.iter_var {
        body_env.vars.insert(iv.clone(), AbstractVal::unknown());
    }
    let mut written = BTreeSet::new();
    collect_written_vars(parts.body, &mut written);
    for w in &written {
        if let Some(v) = body_env.vars.get_mut(w) {
            if matches!(v.typestate, Typestate::Null | Typestate::Uninit) {
                v.typestate = Typestate::Unknown;
            }
            if !v.is_pointer
                && !matches!(
                    v.typestate,
                    Typestate::Live {
                        cap_elems: Some(_),
                        ..
                    }
                )
            {
                v.num = DualInterval::TOP;
            }
        }
    }
    exec_stmts(parts.body, &mut body_env, ctx);
    if let Some(u) = parts.update {
        exec_stmt(u, &mut body_env, ctx);
    }
    body_env.reachable = true;
    *env = pre.join(&body_env);
    if let Some(c) = parts.cond {
        refine_env_by_cond(c, false, env, ctx);
    }
}

fn extract_body_induction_step(body: &[HirStmt]) -> Option<(String, i128)> {
    let mut found: Option<(String, i128)> = None;
    for st in body {
        if let Some(step) = extract_induction_step(st) {
            if found.is_some() {
                return None;
            }
            found = Some(step);
        }
    }
    found
}

fn extract_induction_step(update: &HirStmt) -> Option<(String, i128)> {
    match update {
        HirStmt::Assign {
            target: HirTarget::Ident(name),
            op: AssignOp::AddAssign,
            value:
                HirExpr::Lit {
                    value: HirLiteral::Int(k),
                    ..
                },
            ..
        } => Some((name.clone(), *k as i128)),
        HirStmt::Assign {
            target: HirTarget::Ident(name),
            op: AssignOp::SubAssign,
            value:
                HirExpr::Lit {
                    value: HirLiteral::Int(k),
                    ..
                },
            ..
        } => Some((name.clone(), -(*k as i128))),
        HirStmt::Expr {
            expr:
                HirExpr::AssignExpr {
                    target: HirTarget::Ident(name),
                    op: AssignOp::AddAssign,
                    value,
                    ..
                },
            ..
        } => {
            if let HirExpr::Lit {
                value: HirLiteral::Int(k),
                ..
            } = value.as_ref()
            {
                Some((name.clone(), *k as i128))
            } else {
                None
            }
        }
        HirStmt::Expr {
            expr:
                HirExpr::AssignExpr {
                    target: HirTarget::Ident(name),
                    op: AssignOp::SubAssign,
                    value,
                    ..
                },
            ..
        } => {
            if let HirExpr::Lit {
                value: HirLiteral::Int(k),
                ..
            } = value.as_ref()
            {
                Some((name.clone(), -(*k as i128)))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_induction_bound(
    cond: &HirExpr,
    ivar: &str,
    env: &Env,
    macros: &MacroTable,
    language: &str,
) -> Option<(BinOp, i128)> {
    if let HirExpr::Binary {
        op: op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Ne),
        left,
        right,
        ..
    } = cond
    {
        if matches!(left.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
            && let Some(b) = eval_pure_const_num(right, env, macros, language)
        {
            return Some((*op, b));
        }
        if matches!(right.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
            && let Some(b) = eval_pure_const_num(left, env, macros, language)
        {
            return Some((flip_cmp(*op), b));
        }
    }
    None
}

fn compute_hoare_loop_interval(
    init: i128,
    step: i128,
    op: BinOp,
    bound: i128,
) -> Option<(DualInterval, i128)> {
    if step > 0 {
        let hi = match op {
            BinOp::Lt | BinOp::Ne => {
                if init >= bound {
                    return None;
                }
                let steps = (bound - 1 - init) / step;
                init + steps * step
            }
            BinOp::Le => {
                if init > bound {
                    return None;
                }
                let steps = (bound - init) / step;
                init + steps * step
            }
            _ => return None,
        };
        let exit = hi + step;
        Some((DualInterval::inductive_range(init, hi), exit))
    } else if step < 0 {
        let abs_s = -step;
        let lo = match op {
            BinOp::Gt | BinOp::Ne => {
                if init <= bound {
                    return None;
                }
                let steps = (init - bound - 1) / abs_s;
                init - steps * abs_s
            }
            BinOp::Ge => {
                if init < bound {
                    return None;
                }
                let steps = (init - bound) / abs_s;
                init - steps * abs_s
            }
            _ => return None,
        };
        let exit = lo + step;
        Some((DualInterval::inductive_range(lo, init), exit))
    } else {
        None
    }
}

fn collect_written_vars(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Ident(n),
                ..
            } => {
                out.insert(n.clone());
            }
            HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target: HirTarget::Ident(n),
                        ..
                    },
                ..
            } => {
                out.insert(n.clone());
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_written_vars(then_body, out);
                collect_written_vars(else_body, out);
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                collect_written_vars(body, out);
            }
            _ => {}
        }
    }
}

pub fn eval_expr(expr: &HirExpr, env: &mut Env, ctx: &mut AnalyzeContext<'_>) -> AbstractVal {
    eval_expr_with_type_hint(expr, None, env, ctx)
}

fn eval_expr_with_type_hint(
    expr: &HirExpr,
    type_hint: Option<&HirType>,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    if ctx.expr_depth >= MAX_EXPR_DEPTH {
        return AbstractVal::unknown();
    }
    ctx.expr_depth += 1;
    let res = eval_expr_inner(expr, type_hint, env, ctx);
    ctx.expr_depth -= 1;
    res
}

fn eval_expr_inner(
    expr: &HirExpr,
    type_hint: Option<&HirType>,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    match expr {
        HirExpr::Lit { value, span } => eval_literal_with_span(
            value,
            *span,
            &ctx.graph_file.source,
            ctx.emit_findings,
            ctx.findings,
        ),
        HirExpr::Ident { name, span } => eval_ident(name, *span, env, ctx),
        HirExpr::Field {
            base,
            field,
            optional,
            span,
        } => {
            // JLS §4.2.1 & ECMA-334 §8.3.6 fixed-width signed integer type limit constants.
            if let HirExpr::Ident { name: base_n, .. } = base.as_ref()
                && let Some((lim_val, bits)) = parse_polyglot_int_limit(ctx.language, base_n, field)
            {
                let mut av = AbstractVal::exact_int(lim_val);
                av.signed_bits = Some(bits);
                av.is_64bit = bits >= 64;
                return av;
            }
            let bv = eval_expr(base, env, ctx);
            if ctx.emit_findings {
                check_pointer_deref(&bv, base, *span, env, ctx);
                check_guaranteed_null_deref(
                    &bv,
                    base.span(),
                    *span,
                    Some(field.as_str()),
                    *optional,
                    ctx,
                );
                if !optional {
                    check_explicit_nullable_deref(base, &bv, Some(field.as_str()), *span, env, ctx);
                    check_go_err_deref(&bv, *span, ctx);
                }
            }
            // Java `arr.length` (JLS §10.7) & C# `arr.Length` (ECMA-334 §17.2) on fixed-length arrays.
            if ((ctx.language == "java" && field.as_bytes() == JAVA_ARR_LEN)
                || (ctx.language == "csharp" && field.as_bytes() == CS_ARR_LEN))
                && let Some(cap) = bv.typestate.cap_elems_upper()
            {
                return AbstractVal::exact_int(cap);
            }
            if let Some(k) = expr_key(base) {
                let fk = format!("{k}.{field}");
                if let Some(fv) = env.vars.get(&fk) {
                    return fv.clone();
                }
                if matches!(ctx.language, "c" | "cpp")
                    && let Some(ref last_u) = bv.union_last
                {
                    return (**last_u).clone();
                }
            }
            let schema_ty = bv
                .class_name
                .as_deref()
                .and_then(|cn| ctx.summaries.structs.field_type(cn, field))
                .or_else(|| {
                    if matches!(ctx.language, "c" | "cpp") {
                        ctx.summaries.structs.unique_field_type(field)
                    } else {
                        None
                    }
                });
            if let Some(fty) = schema_ty {
                let mut fv = AbstractVal::unknown();
                fv.hir_type = Some(fty.clone());
                fv.is_pointer = fty.is_pointer();
                fv.is_unsigned = fty.is_signed_int() == Some(false);
                if let Some(len) = fty.fixed_array_len()
                    && len > 1
                {
                    let es = fty.element_byte_size().unwrap_or(4);
                    fv.typestate = Typestate::Live {
                        cap_bytes: Some(DualInterval::exact((len * es) as i128)),
                        cap_elems: Some(DualInterval::exact(len as i128)),
                        elem_size: Some(es),
                        is_stack: true,
                        pointee_var: None,
                        offset_elems: DualInterval::exact(0),
                    };
                }
                return fv;
            }
            // Fallback to `HeaderTable` (`Gamma_H`) non-FAM fixed struct field capacities.
            if matches!(ctx.language, "c" | "cpp")
                && let Some(cap) = ctx.headers.field_capacity(field)
                && cap > 1
            {
                let mut fv = AbstractVal::unknown();
                fv.typestate = Typestate::Live {
                    cap_bytes: None,
                    cap_elems: Some(DualInterval::exact(cap as i128)),
                    elem_size: None,
                    is_stack: true,
                    pointee_var: None,
                    offset_elems: DualInterval::exact(0),
                };
                return fv;
            }
            let mut out = AbstractVal::unknown();
            if bv.str_val.provenance().is_external() {
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: bv.str_val.provenance(),
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
            }
            out
        }
        HirExpr::Index {
            base,
            index,
            optional,
            span,
        } => {
            let bv = eval_expr(base, env, ctx);
            let iv = eval_expr(index, env, ctx);
            if ctx.emit_findings {
                check_guaranteed_null_deref(&bv, base.span(), *span, None, *optional, ctx);
                if !optional {
                    check_explicit_nullable_deref(base, &bv, None, *span, env, ctx);
                }
            }
            if let (Some(s), Some(i)) = (bv.str_val.as_const(), iv.num.as_exact())
                && i >= 0
                && let Some(ch) = s.chars().nth(i as usize)
            {
                let mut av = AbstractVal::const_str(ch.to_string());
                av.num = DualInterval::exact(ch as i128);
                return av;
            }
            if !matches!(ctx.language, "c" | "cpp") {
                if let Some(key_s) = iv.str_val.as_const()
                    && let Some(stored) = bv.map_entries.get(key_s)
                {
                    return (**stored).clone();
                }
                if let Some(i) = iv.num.as_exact()
                    && !bv.list_elems.is_empty()
                {
                    let resolved_idx = if i < 0 {
                        (bv.list_elems.len() as i128 + i) as usize
                    } else {
                        i as usize
                    };
                    if let Some(el) = bv.list_elems.get(resolved_idx) {
                        return el.clone();
                    }
                }
            }
            if ctx.emit_findings {
                check_index_access(&bv, base, index, &iv, *span, env, ctx);
            }
            let mut out = AbstractVal::unknown();
            if bv.str_val.provenance().is_external() {
                out.str_val = StringTemplate::Unknown {
                    alphabet: bv.str_val.alphabet(),
                    provenance: bv.str_val.provenance(),
                    excluded: BTreeSet::new(),
                    passed_opaque_call: bv.str_val.passed_opaque_call(),
                    param_idx: None,
                };
            }
            out
        }
        HirExpr::Deref { expr: inner, span } => {
            let pv = eval_expr(inner, env, ctx);
            if ctx.emit_findings {
                check_pointer_deref(&pv, inner, *span, env, ctx);
                check_go_err_deref(&pv, *span, ctx);
            }
            if let Typestate::Live {
                pointee_var: Some(ref target_var),
                ..
            } = pv.typestate
                && let Some(val) = env.vars.get(target_var)
            {
                return val.clone();
            }
            AbstractVal::unknown()
        }
        HirExpr::AddressOf { expr: inner, .. } => {
            if let HirExpr::Index { base, index, .. } = inner.as_ref() {
                let bv = eval_expr(base, env, ctx);
                let iv = eval_expr(index, env, ctx);
                let mut av = bv.clone();
                av.is_pointer = true;
                if let Typestate::Live {
                    cap_bytes,
                    cap_elems,
                    elem_size,
                    is_stack,
                    pointee_var,
                    offset_elems,
                } = bv.typestate
                {
                    av.typestate = Typestate::Live {
                        cap_bytes,
                        cap_elems,
                        elem_size,
                        is_stack,
                        pointee_var,
                        offset_elems: offset_elems.add_iv(iv.num),
                    };
                }
                return av;
            }
            let mut av = AbstractVal::unknown();
            av.is_pointer = true;
            let pv = match inner.as_ref() {
                HirExpr::Ident { name, .. } => {
                    env.invalidate_guard_var(name);
                    if let Some(target_v) = env.vars.get_mut(name) {
                        if matches!(target_v.typestate, Typestate::Uninit | Typestate::Null) {
                            target_v.typestate = Typestate::Unknown;
                        }
                        if !target_v.is_pointer
                            && !matches!(
                                target_v.typestate,
                                Typestate::Live {
                                    cap_elems: Some(_),
                                    ..
                                }
                            )
                        {
                            target_v.num = DualInterval::TOP;
                        }
                    }
                    Some(name.clone())
                }
                _ => None,
            };
            av.alloc_origin = AllocOrigin::Stack;
            av.typestate = Typestate::Live {
                cap_bytes: None,
                cap_elems: Some(DualInterval::exact(1)),
                elem_size: None,
                is_stack: true,
                pointee_var: pv,
                offset_elems: DualInterval::exact(0),
            };
            av
        }
        HirExpr::SizeOf { operand, .. } => {
            let sz = eval_sizeof(operand, env, ctx);
            let mut av = match sz {
                Some(n) => AbstractVal::exact_int(n as i128),
                None => AbstractVal::unknown(),
            };
            av.is_unsigned = true;
            av.is_64bit = true;
            av
        }
        HirExpr::Delete {
            expr: inner,
            is_array,
            span,
        } => {
            let _ = eval_expr(inner, env, ctx);
            if matches!(ctx.language, "c" | "cpp") {
                let fkind = if *is_array {
                    FreeKind::CppDeleteArray
                } else {
                    FreeKind::CppDeleteScalar
                };
                handle_free_var(inner, fkind, *span, env, ctx);
            }
            AbstractVal::unknown()
        }
        HirExpr::Cast {
            expr: inner, ty, ..
        } => {
            let parsed = parse_type(ctx.language, ty);
            let mut v = eval_expr_with_type_hint(inner, Some(&parsed), env, ctx);
            apply_decl_type(ctx, Some(&parsed), Some(ty), Some(inner), &mut v);
            if matches!(
                parsed.kind,
                HirTypeKind::SignedInt(_) | HirTypeKind::UnsignedInt(_) | HirTypeKind::Float(_)
            ) && !parsed.is_pointer()
                && !parsed.is_array()
            {
                v.str_val = v.str_val.narrow_charset(CharSet::NUMERIC);
            }
            v
        }
        HirExpr::Unary { op, operand, .. } => {
            let v = eval_expr(operand, env, ctx);
            let mut out = AbstractVal::unknown();
            match op {
                UnaryOp::Neg => {
                    out.num = v.num.neg_iv();
                    out.neg_witness = true;
                }
                UnaryOp::Plus => out.num = v.num,
                UnaryOp::Not => {
                    if let Some(n) = v.num.as_exact() {
                        out.num = DualInterval::exact(if n == 0 { 1 } else { 0 });
                    }
                }
                UnaryOp::BitNot => {
                    if let Some(n) = v.num.as_exact() {
                        out.num = DualInterval::exact(!n);
                    }
                }
            }
            out
        }
        HirExpr::Binary {
            op,
            left,
            right,
            span,
        } => eval_binary(*op, left, right, *span, type_hint, env, ctx),
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => match eval_cond_static(cond, env, ctx) {
            Some(true) => eval_expr(then_expr, env, ctx),
            Some(false) => eval_expr(else_expr, env, ctx),
            None => {
                let mut te = env.clone();
                let mut ee = env.clone();
                refine_env_by_cond(cond, true, &mut te, ctx);
                refine_env_by_cond(cond, false, &mut ee, ctx);
                let tv = eval_expr(then_expr, &mut te, ctx);
                let ev = eval_expr(else_expr, &mut ee, ctx);
                tv.join(&ev)
            }
        },
        HirExpr::Template { parts, .. } => {
            let mut acc = StringTemplate::Const(String::new());
            for part in parts {
                match part {
                    HirTemplatePart::Literal(s) => {
                        acc = acc.concat(&StringTemplate::Const(s.clone()));
                    }
                    HirTemplatePart::Expr(e) => {
                        let ev = eval_expr(e, env, ctx);
                        acc = acc.concat(&ev.str_val);
                    }
                }
            }
            let mut out = AbstractVal::unknown();
            out.str_val = acc;
            out
        }
        HirExpr::List { elements, .. } => {
            let mut elems_vals = Vec::with_capacity(elements.len());
            for el in elements {
                elems_vals.push(eval_expr(el, env, ctx));
            }
            if ctx.emit_findings && elems_vals.len() >= 3 {
                let is_sh = elems_vals[0].str_val.any_const_matches(|a0| {
                    let lo = a0.to_ascii_lowercase();
                    matches!(
                        lo.as_bytes(),
                        b"sh" | b"/bin/sh" | b"bash" | b"/bin/bash" | b"cmd.exe"
                    )
                }) && elems_vals[1].str_val.any_const_matches(|a1| {
                    let lo = a1.to_ascii_lowercase();
                    matches!(lo.as_bytes(), b"-c" | b"/c")
                });
                if is_sh {
                    check_shell_template_breakout(
                        ctx.language,
                        &elems_vals[2].str_val,
                        true,
                        expr.span(),
                        ctx.findings,
                    );
                }
            }
            let mut out = AbstractVal::unknown();
            out.typestate = Typestate::Live {
                cap_bytes: None,
                cap_elems: Some(DualInterval::exact(elements.len() as i128)),
                elem_size: None,
                is_stack: true,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            out.list_elems = elems_vals.clone();
            for (i, ev) in elems_vals.into_iter().enumerate() {
                out.map_entries.insert(i.to_string(), Box::new(ev));
            }
            out
        }
        HirExpr::Map { entries, .. } => {
            let mut out = AbstractVal::unknown();
            for (k_opt, v_expr) in entries {
                let vv = eval_expr(v_expr, env, ctx);
                if let Some(ke) = k_opt {
                    let kv = eval_expr(ke, env, ctx);
                    if let Some(ks) = kv.str_val.as_const() {
                        if ctx.emit_findings {
                            check_http_header_key_value(ks, &vv, ke.span(), ctx.findings);
                        }
                        out.map_entries.insert(ks.to_string(), Box::new(vv));
                    }
                }
            }
            out
        }
        HirExpr::Call {
            callee,
            args,
            is_new,
            optional,
            span,
        } => eval_call(
            CallParts {
                callee,
                args,
                is_new: *is_new,
                optional: *optional,
                span: *span,
            },
            type_hint,
            env,
            ctx,
        ),
        HirExpr::AssignExpr {
            target,
            op,
            value,
            span,
        } => {
            let raw = ctx
                .graph_file
                .source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("")
                .trim();
            let is_postfix = raw.ends_with("++") || raw.ends_with("--");
            let old_val = if is_postfix && let HirTarget::Ident(n) = target {
                env.vars.get(n).cloned()
            } else {
                None
            };
            exec_assign(target, *op, value, *span, env, ctx);
            if let Some(ov) = old_val {
                return ov;
            }
            match target {
                HirTarget::Ident(n) => env.vars.get(n).cloned().unwrap_or_default(),
                _ => AbstractVal::unknown(),
            }
        }
        HirExpr::Comma { exprs, .. } => {
            let mut last = AbstractVal::unknown();
            for e in exprs {
                last = eval_expr(e, env, ctx);
            }
            last
        }
        HirExpr::Await { expr: inner, .. } => eval_expr(inner, env, ctx),
        HirExpr::Slice {
            base, start, end, ..
        } => {
            let bv = eval_expr(base, env, ctx);
            let s_idx = start
                .as_deref()
                .and_then(|e| eval_pure_const_num(e, env, ctx.macros, ctx.language));
            let e_idx = end
                .as_deref()
                .and_then(|e| eval_pure_const_num(e, env, ctx.macros, ctx.language));
            if let Some(s) = bv.str_val.as_const() {
                let chars: Vec<char> = s.chars().collect();
                let len = chars.len() as i128;
                let lo = match s_idx {
                    Some(v) if v < 0 => (len + v).clamp(0, len) as usize,
                    Some(v) => v.clamp(0, len) as usize,
                    None => 0,
                };
                let hi = match e_idx {
                    Some(v) if v < 0 => (len + v).clamp(0, len) as usize,
                    Some(v) => v.clamp(0, len) as usize,
                    None => chars.len(),
                };
                if lo <= hi {
                    return AbstractVal::const_str(chars[lo..hi].iter().collect());
                }
                return AbstractVal::const_str(String::new());
            }
            if let StringTemplate::Template(ref segs) = bv.str_val
                && let Some(crate::domain::TemplateSeg::Lit(first_lit)) = segs.first()
                && s_idx.unwrap_or(0) >= 0
                && let Some(hi) = e_idx
                && hi >= 0
                && (hi as usize) <= first_lit.chars().count()
            {
                let lo = s_idx.unwrap_or(0) as usize;
                let chars: Vec<char> = first_lit.chars().collect();
                if lo <= hi as usize {
                    return AbstractVal::const_str(chars[lo..hi as usize].iter().collect());
                }
            }
            bv
        }
        HirExpr::Closure { params, body, .. } => {
            if ctx.emit_findings && !body.is_empty() && ctx.expr_depth < MAX_EXPR_DEPTH / 2 {
                let mut inner_env = env.clone();
                // Captured outer variables initialized to `null` (e.g. `let sub = null; onEvent(() => sub.retry)`)
                // may be assigned before the callback executes asynchronously.
                for v in inner_env.vars.values_mut() {
                    if v.typestate == Typestate::Null {
                        v.typestate = Typestate::Unknown;
                    }
                }
                inner_env.reachable = true;
                inner_env.guard_worlds.clear();
                inner_env.local_vars.clear();
                inner_env.ref_params.clear();
                inner_env.local_nullable_vars.clear();
                inner_env.derefed_before_null_check.clear();
                inner_env.go_err_pairs.clear();
                inner_env.go_err_active_nonnull.clear();
                for p in params {
                    let ty = p.parsed_type(ctx.language);
                    if !is_receiver_ident(&p.name) && ty.as_ref().is_some_and(|t| t.is_nullable) {
                        inner_env.local_nullable_vars.insert(p.name.clone());
                    }
                    inner_env
                        .vars
                        .insert(p.name.clone(), AbstractVal::entry_param(ty));
                }
                let mut sub_ctx = AnalyzeContext {
                    language: ctx.language,
                    graph_file: ctx.graph_file,
                    macros: ctx.macros,
                    headers: ctx.headers,
                    summaries: ctx.summaries,
                    findings: ctx.findings,
                    return_vals: None,
                    emit_findings: true,
                    strict_oom: ctx.strict_oom,
                    in_top_level: false,
                    in_repr_or_str: false,
                    fn_name: ctx.fn_name,
                    fmt_witnesses: ctx.fmt_witnesses,
                    file_fns: ctx.file_fns,
                    external_imports: ctx.external_imports,
                    expr_depth: ctx.expr_depth + 1,
                };
                exec_stmts(body, &mut inner_env, &mut sub_ctx);
            }
            AbstractVal::unknown()
        }
        HirExpr::Range { .. } | HirExpr::Raw { .. } => AbstractVal::unknown(),
    }
}

/// Polyglot JLS §4.2.1 & ECMA-334 §8.3.6 fixed-width signed integer type extreme constants.
fn parse_polyglot_int_limit(language: &str, base: &str, field: &str) -> Option<(i128, u8)> {
    match language {
        "java" => {
            let is_max = field.as_bytes() == JAVA_MAX_VAL;
            let is_min = field.as_bytes() == JAVA_MIN_VAL;
            if !is_max && !is_min {
                return None;
            }
            match base.as_bytes() {
                b if b == TY_BYTE_U => Some((if is_max { i8::MAX } else { i8::MIN } as i128, 8)),
                b if b == TY_SHORT_U => {
                    Some((if is_max { i16::MAX } else { i16::MIN } as i128, 16))
                }
                b if b == TY_INTEGER_U => {
                    Some((if is_max { i32::MAX } else { i32::MIN } as i128, 32))
                }
                b if b == TY_LONG_U => Some((if is_max { i64::MAX } else { i64::MIN } as i128, 64)),
                _ => None,
            }
        }
        "csharp" => {
            let is_max = field.as_bytes() == CS_MAX_VAL;
            let is_min = field.as_bytes() == CS_MIN_VAL;
            if !is_max && !is_min {
                return None;
            }
            match base.as_bytes() {
                b if b == TY_SBYTE_L => Some((if is_max { i8::MAX } else { i8::MIN } as i128, 8)),
                b if b == TY_SHORT_L => {
                    Some((if is_max { i16::MAX } else { i16::MIN } as i128, 16))
                }
                b if b == TY_INT_L => Some((if is_max { i32::MAX } else { i32::MIN } as i128, 32)),
                b if b == TY_LONG_L => Some((if is_max { i64::MAX } else { i64::MIN } as i128, 64)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Polyglot Layer A CWE-476: guaranteed `Typestate::Null` dereference across ALL languages
/// (skips C/C++ already reported by `check_pointer_deref`, optional chaining `?.`, and C# `.HasValue`).
fn check_guaranteed_null_deref(
    bv: &AbstractVal,
    base_span: Span,
    access_span: Span,
    field_opt: Option<&str>,
    optional: bool,
    ctx: &mut AnalyzeContext<'_>,
) {
    // Rust `Option::None` is a value enum (methods like `.is_none()`, `.unwrap_or()` are safe),
    // never a null pointer dereference.
    if matches!(ctx.language, "c" | "cpp" | "rust")
        || ctx.in_top_level
        || optional
        || bv.typestate != Typestate::Null
    {
        return;
    }
    // C# `Nullable<T>.HasValue` is a null check, NEVER a null dereference!
    if ctx.language == "csharp" && field_opt.is_some_and(|f| f.as_bytes() == CS_PROP_HAS_VALUE) {
        return;
    }
    // Optional chaining `?.` or `?[`: safe by language specification!
    if let Some(between) = ctx
        .graph_file
        .source
        .get(base_span.end as usize..access_span.end as usize)
        && (between.trim_start().starts_with("?.") || between.trim_start().starts_with("?["))
    {
        return;
    }
    ctx.findings.push(RawFinding {
        layer: AnalysisLayer::CoreDualWpds,
        violation: ViolationKind::NullDeref,
        rule_tag: "null_deref".to_string(),
        span: access_span,
        line_override: None,
        message: "Layer A must-bug: dereference or method call on guaranteed null value"
            .to_string(),
    });
}

/// Round 7 Host Language Type Contract: Explicit Language-Typed Nullables (`T | null`, `T?`, `Optional[T]`).
/// Strictly restricted to local/parameter variables whose OWN declaration in the current function
/// is explicitly nullable (`env.local_nullable_vars`), never `this`/`self`, globals, or field chains.
fn check_explicit_nullable_deref(
    base_expr: &HirExpr,
    bv: &AbstractVal,
    field_opt: Option<&str>,
    access_span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !matches!(
        ctx.language,
        "typescript" | "kotlin" | "swift" | "csharp" | "python"
    ) {
        return;
    }
    if ctx.in_top_level {
        return;
    }
    let HirExpr::Ident {
        name,
        span: base_span,
    } = base_expr
    else {
        return;
    };
    if is_receiver_ident(name) || !env.local_nullable_vars.contains(name) {
        return;
    }
    if ctx.language == "csharp" && field_opt.is_some_and(|f| f.as_bytes() == CS_PROP_HAS_VALUE) {
        return;
    }
    // Guaranteed-null is already reported by `check_guaranteed_null_deref`.
    if bv.typestate == Typestate::Null {
        return;
    }
    let Some(ref ty) = bv.hir_type else {
        return;
    };
    if !ty.is_nullable
        || bv.checked_nonnull
        || bv.opaque_guarded
        || matches!(bv.typestate, Typestate::Live { .. })
    {
        return;
    }
    if let Some(between) = ctx
        .graph_file
        .source
        .get(base_span.end as usize..access_span.end as usize)
    {
        let trimmed = between.trim_start();
        // Optional chaining `?.` / `?[` or non-null assertions `!.` / `!!`.
        if trimmed.starts_with("?.") || trimmed.starts_with("?[") || trimmed.starts_with('!') {
            return;
        }
    }
    ctx.findings.push(RawFinding {
        layer: AnalysisLayer::CoreDualWpds,
        violation: ViolationKind::NullDeref,
        rule_tag: "explicit_nullable_deref".to_string(),
        span: access_span,
        line_override: None,
        message: format!(
            "Layer A Host Type Contract: explicitly nullable `{}` dereferenced without dominating null guard",
            ty.raw
        ),
    });
}

/// Round 7 Go `(T, error)` channel dereference check.
fn check_go_err_deref(bv: &AbstractVal, span: Span, ctx: &mut AnalyzeContext<'_>) {
    if ctx.language == "go" && bv.go_err_maybe_nil_ptr && !bv.checked_nonnull {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::NullDeref,
            rule_tag: "go_err_channel_nil_deref".to_string(),
            span,
            line_override: None,
            message: "Layer A Go `(T, error)` contract: pointer dereferenced while error channel may be non-nil".to_string(),
        });
    }
}

fn eval_literal_with_span(
    lit: &HirLiteral,
    span: Span,
    source: &str,
    ctx_emit: bool,
    findings: &mut Vec<RawFinding>,
) -> AbstractVal {
    let mut a = eval_literal(lit);
    match lit {
        HirLiteral::Int(n) => {
            let raw = source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("");
            if raw.bytes().any(|b| matches!(b, b'u' | b'U')) {
                a.is_unsigned = true;
            }
            if raw.bytes().any(|b| matches!(b, b'l' | b'L'))
                || *n > i32::MAX as i64
                || *n < i32::MIN as i64
            {
                a.is_64bit = true;
            }
        }
        HirLiteral::Float(f) => {
            if *f == 0.0 {
                a.is_exact_zero_float = true;
                a.num = DualInterval::exact(0);
            }
        }
        HirLiteral::Str(s) if ctx_emit => {
            check_pem_private_key_literal(s, span, findings);
        }
        _ => {}
    }
    a
}

pub(crate) fn eval_literal(lit: &HirLiteral) -> AbstractVal {
    match lit {
        HirLiteral::Int(n) => AbstractVal::exact_int(*n as i128),
        HirLiteral::Float(f) => {
            let mut a = AbstractVal::unknown();
            if *f == 0.0 {
                a.is_exact_zero_float = true;
                a.num = DualInterval::exact(0);
            }
            a.str_val = StringTemplate::Const(f.to_string());
            a
        }
        HirLiteral::Bool(b) => AbstractVal::exact_int(if *b { 1 } else { 0 }),
        HirLiteral::Null => AbstractVal::null_ptr(),
        HirLiteral::Str(s) => AbstractVal::const_str(s.clone()),
        HirLiteral::Regex { pattern, .. } => AbstractVal::const_str(pattern.clone()),
    }
}

fn eval_ident(name: &str, span: Span, env: &mut Env, ctx: &mut AnalyzeContext<'_>) -> AbstractVal {
    if let Some(v) = env.vars.get(name).cloned() {
        // Strict Closed-Function C `uninit_read` Gate!
        if ctx.emit_findings
            && !env.suppress_uninit
            && !env.addr_or_cond_assigned.contains(name)
            && !env.written_in_any_branch.contains(name)
            && matches!(ctx.language, "c" | "cpp")
            && v.typestate == Typestate::Uninit
            && !v.hir_type.as_ref().is_some_and(|t| t.is_array())
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::UninitRead,
                rule_tag: "uninit_read".to_string(),
                span,
                line_override: None,
                message: format!("Layer A must-bug: reading uninitialized variable `{name}`"),
            });
        }
        return v;
    }
    if let Some(mv) = ctx.macros.lookup(name) {
        return match mv {
            MacroVal::Int {
                val,
                is_unsigned,
                is_64bit,
            } => {
                let mut a = AbstractVal::exact_int(val);
                a.is_unsigned = is_unsigned;
                a.is_64bit = is_64bit;
                a
            }
            MacroVal::Str(s) => AbstractVal::const_str(s),
            MacroVal::Ident(target) => {
                if let Some(v) = env.vars.get(&target) {
                    v.clone()
                } else if is_null_ident(&target) {
                    AbstractVal::null_ptr()
                } else {
                    AbstractVal::unknown()
                }
            }
        };
    }
    if ctx.summaries.lookup(None, name).is_some() {
        let mut a = AbstractVal::unknown();
        a.class_name = Some(name.to_string());
        return a;
    }
    if is_null_ident(name) {
        return AbstractVal::null_ptr();
    }
    // PHP language-specification superglobals (`$_GET`, `$_POST`, `$_REQUEST`, `$_COOKIE`, `$_SERVER`, `$_FILES`).
    if matches!(ctx.language, "php" | "php_only")
        && matches!(
            name.as_bytes(),
            b"$_GET" | b"$_POST" | b"$_REQUEST" | b"$_COOKIE" | b"$_SERVER" | b"$_FILES"
        )
    {
        let mut a = AbstractVal::unknown();
        a.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::NativeExternal,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        return a;
    }
    // ALL_CAPS module constants are never DirectRaw external inputs.
    AbstractVal::unknown()
}

fn eval_binary(
    op: BinOp,
    left: &HirExpr,
    right: &HirExpr,
    span: Span,
    type_hint: Option<&HirType>,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    if matches!(op, BinOp::And) {
        let lv = eval_expr(left, env, ctx);
        let mut rhs_env = env.clone();
        refine_env_by_cond(left, true, &mut rhs_env, ctx);
        let rv = if rhs_env.reachable {
            eval_expr(right, &mut rhs_env, ctx)
        } else {
            AbstractVal::exact_int(0)
        };
        let mut out = AbstractVal::unknown();
        if let (Some(a), Some(b)) = (lv.num.as_exact(), rv.num.as_exact()) {
            out.num = DualInterval::exact(if a != 0 && b != 0 { 1 } else { 0 });
        }
        return out;
    }
    if matches!(op, BinOp::Or) {
        let lv = eval_expr(left, env, ctx);
        let mut rhs_env = env.clone();
        refine_env_by_cond(left, false, &mut rhs_env, ctx);
        let rv = if rhs_env.reachable {
            eval_expr(right, &mut rhs_env, ctx)
        } else {
            AbstractVal::exact_int(1)
        };
        let mut out = AbstractVal::unknown();
        if let (Some(a), Some(b)) = (lv.num.as_exact(), rv.num.as_exact()) {
            out.num = DualInterval::exact(if a != 0 || b != 0 { 1 } else { 0 });
        }
        return out;
    }

    let lv = eval_expr(left, env, ctx);
    let rv = eval_expr(right, env, ctx);

    // Distinct-base pointer subtraction UB (`buf2 - buf1` in C/C++).
    if matches!(op, BinOp::Sub)
        && matches!(ctx.language, "c" | "cpp")
        && let (Some(id1), Some(id2)) = (lv.alloc_id, rv.alloc_id)
        && id1 != id2
        && (lv.is_pointer
            || matches!(
                lv.typestate,
                Typestate::Live {
                    cap_elems: Some(_),
                    ..
                }
            ))
        && (rv.is_pointer
            || matches!(
                rv.typestate,
                Typestate::Live {
                    cap_elems: Some(_),
                    ..
                }
            ))
    {
        if ctx.emit_findings {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::PointerSubtractionUb,
                rule_tag: "distinct_base_ptr_sub".to_string(),
                span,
                line_override: None,
                message: "Layer A: subtraction of pointers into distinct allocations is undefined behavior".to_string(),
            });
        }
        return AbstractVal::unknown();
    }

    if matches!(op, BinOp::Add | BinOp::Sub)
        && let Typestate::Live {
            cap_bytes,
            cap_elems,
            elem_size,
            is_stack,
            pointee_var,
            offset_elems,
        } = &lv.typestate
        && (lv.is_pointer || cap_elems.is_some())
        && matches!(ctx.language, "c" | "cpp")
    {
        let new_off = if matches!(op, BinOp::Add) {
            offset_elems.add_iv(rv.num)
        } else {
            offset_elems.sub_iv(rv.num)
        };
        let mut out = lv.clone();
        out.is_pointer = true;
        out.typestate = Typestate::Live {
            cap_bytes: *cap_bytes,
            cap_elems: *cap_elems,
            elem_size: *elem_size,
            is_stack: *is_stack,
            pointee_var: pointee_var.clone(),
            offset_elems: new_off,
        };
        return out;
    }

    // Python `%` string formatting with scalar, tuple `(a, b)`, OR dict `{'k': v}`.
    if matches!(op, BinOp::Mod)
        && ctx.language == "python"
        && let Some(fmt) = lv.str_val.as_const()
    {
        let tpl_opt = if !rv.map_entries.is_empty() && fmt.contains("%(") {
            apply_format_dict(fmt, &rv.map_entries)
        } else if !rv.list_elems.is_empty() {
            apply_format_template(fmt, &rv.list_elems)
        } else {
            apply_format_template(fmt, std::slice::from_ref(&rv))
        };
        if let Some(tpl) = tpl_opt {
            let mut out = AbstractVal::unknown();
            out.str_val = tpl;
            return out;
        }
    }

    let mut out = AbstractVal::unknown();
    out.is_unsigned = lv.is_unsigned || rv.is_unsigned;
    out.is_64bit = lv.is_64bit || rv.is_64bit;
    out.signed_bits = match (lv.signed_bits, rv.signed_bits) {
        (Some(a), Some(b)) => Some(a.max(b)),
        (Some(a), None) | (None, Some(a)) => Some(a),
        (None, None) => None,
    };
    let hint_suppresses_i32 =
        type_hint.is_some_and(|t| t.is_signed_int() == Some(false) || raw_ty_is_unsigned(&t.raw));
    let target_signed_bits = type_hint.and_then(|t| {
        if t.is_signed_int() == Some(true) {
            t.bit_width()
        } else if t.kind == HirTypeKind::Char && !t.is_pointer() && !t.is_array() {
            Some(8)
        } else {
            None
        }
    });
    match op {
        BinOp::Add => {
            out.num = lv.num.add_iv(rv.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            } else if !matches!(ctx.language, "c" | "cpp") {
                out.str_val = lv.str_val.concat(&rv.str_val);
            }
            if ctx.emit_findings && !hint_suppresses_i32 {
                check_signed_overflow(ctx, &lv, &rv, out.num, target_signed_bits, span);
            }
        }
        BinOp::Concat => {
            out.str_val = lv.str_val.concat(&rv.str_val);
        }
        BinOp::Sub => {
            out.num = lv.num.sub_iv(rv.num);
            out.neg_witness = true;
            if lv.checked_upper && rv.num.may.lo >= 0 {
                out.checked_upper = true;
            }
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if ctx.emit_findings && !hint_suppresses_i32 {
                check_signed_overflow(ctx, &lv, &rv, out.num, target_signed_bits, span);
            }
        }
        BinOp::Mul => {
            out.num = lv.num.mul_iv(rv.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if let (Some(a), Some(b)) = (expr_key(left), expr_key(right)) {
                out.from_mul_pair = Some((a, b));
            }
            if ctx.emit_findings && !hint_suppresses_i32 {
                check_signed_overflow(ctx, &lv, &rv, out.num, target_signed_bits, span);
                check_ax5a_mul_overflow(left, right, &lv, &rv, ctx.language, span, ctx.findings);
            }
        }
        BinOp::Div => {
            let both_float_lit = matches!(
                (left, right),
                (
                    HirExpr::Lit {
                        value: HirLiteral::Float(_),
                        ..
                    },
                    HirExpr::Lit {
                        value: HirLiteral::Float(_),
                        ..
                    }
                )
            );
            if ctx.emit_findings && !both_float_lit {
                check_div_zero(ctx, &rv, env, span);
            }
            out.num = lv.num.div_iv(rv.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
        }
        BinOp::Mod => {
            if ctx.emit_findings {
                check_div_zero(ctx, &rv, env, span);
            }
            out.num = lv.num.rem_iv(rv.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
        }
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            if let (Some(a), Some(b)) = (lv.num.as_exact(), rv.num.as_exact()) {
                let res = match op {
                    BinOp::Eq => a == b,
                    BinOp::Ne => a != b,
                    BinOp::Lt => a < b,
                    BinOp::Le => a <= b,
                    BinOp::Gt => a > b,
                    BinOp::Ge => a >= b,
                    _ => false,
                };
                out.num = DualInterval::exact(if res { 1 } else { 0 });
            }
        }
        _ => {}
    }
    out
}

fn root_ident_of_expr(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Field { base, .. } | HirExpr::Index { base, .. } => root_ident_of_expr(base),
        _ => None,
    }
}

struct CallParts<'a> {
    callee: &'a HirExpr,
    args: &'a [ironoak_hir::HirArg],
    is_new: bool,
    optional: bool,
    span: Span,
}

fn eval_call(
    call: CallParts<'_>,
    type_hint: Option<&HirType>,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    let CallParts {
        callee,
        args,
        is_new,
        optional,
        span,
    } = call;
    let raw_src = ctx
        .graph_file
        .source
        .get(span.start as usize..span.end as usize)
        .unwrap_or("");
    if matches!(ctx.language, "php" | "php_only") && raw_src.starts_with('`') {
        let mut a = AbstractVal::unknown();
        a.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::NativeExternal,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        return a;
    }

    let (recv_expr, fn_name) = match callee {
        HirExpr::Ident { name, .. } => (None, name.as_str()),
        HirExpr::Field { base, field, .. } => (Some(base.as_ref()), field.as_str()),
        _ => (None, ""),
    };

    // Unexpanded C/C++ header-macro & out-parameter array soundness.
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && !is_c_alloc(fn_name)
        && !is_c_free(fn_name)
        && !is_c_noreturn(fn_name)
        && ctx.summaries.lookup(None, fn_name).is_none()
    {
        let first_is_fmt_lit = args.first().is_some_and(|a| {
            matches!(&a.value, HirExpr::Lit { value: HirLiteral::Str(s), .. } if s.contains('%'))
        });
        if !first_is_fmt_lit || is_all_caps_c_macro(fn_name) {
            for a in args {
                if let HirExpr::Ident { name, .. } = &a.value
                    && let Some(v) = env.vars.get_mut(name)
                    && matches!(v.typestate, Typestate::Uninit | Typestate::Null)
                {
                    v.typestate = Typestate::Unknown;
                }
            }
        }
    }

    // Evaluate receiver ONCE (prevents 3^N exponential blowup on fluent method chains!)
    // and evaluate all argument expressions once.
    let recv_val: Option<AbstractVal> = recv_expr.map(|r| eval_expr(r, env, ctx));
    let arg_vals: Vec<AbstractVal> = args.iter().map(|a| eval_expr(&a.value, env, ctx)).collect();

    // Polyglot Layer A CWE-476: guaranteed-null method receiver (`data.toString()`, `data.ToString()`).
    // In Kotlin, extension functions on nullable receivers (`T?.orEmpty()`, `T?.toString()`, `T?.also {}`)
    // are legal on `null` — only property/index access checks guaranteed-null in Kotlin!
    if ctx.emit_findings
        && let (Some(re), Some(rv)) = (recv_expr, recv_val.as_ref())
    {
        let callee_opt = optional || matches!(callee, HirExpr::Field { optional: true, .. });
        if ctx.language != "kotlin" {
            check_guaranteed_null_deref(rv, re.span(), span, Some(fn_name), callee_opt, ctx);
        }
        if !callee_opt {
            check_explicit_nullable_deref(re, rv, Some(fn_name), span, env, ctx);
        }
    }

    // 0c. Go built-in `panic(...)` terminates the current path (Go Language Spec §Handling panics).
    if ctx.language == "go" && recv_expr.is_none() && fn_name.as_bytes() == GO_KW_PANIC {
        env.reachable = false;
        return AbstractVal::unknown();
    }

    // 0d. Python/JS/Java `assert cond` refines `env` assuming `cond` holds.
    if !matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && fn_name.as_bytes() == C_KW_ASSERT
        && let Some(a0) = args.first()
    {
        refine_env_by_cond(&a0.value, true, env, ctx);
        return AbstractVal::unknown();
    }

    // 1. PHP language-spec keywords `echo`/`print`/`include`/`require`/`eval`.
    if matches!(ctx.language, "php" | "php_only") && ctx.emit_findings {
        if matches!(fn_name.as_bytes(), b"echo" | b"print") {
            for av in &arg_vals {
                check_php_html_echo(av, span, &ctx.graph_file.source, ctx.findings);
            }
            return AbstractVal::unknown();
        }
        if matches!(
            fn_name.as_bytes(),
            b"include" | b"include_once" | b"require" | b"require_once" | b"eval"
        ) {
            for av in &arg_vals {
                if av.str_val.is_direct_raw()
                    && av.str_val.provenance() == Provenance::NativeExternal
                    && av
                        .str_val
                        .charset()
                        .intersects(CharSet::ALPHA.union(CharSet::SLASH).union(CharSet::SEMI))
                {
                    let is_eval = fn_name.as_bytes().first() == Some(&b'e');
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: if is_eval {
                            ViolationKind::CodeInjection
                        } else {
                            ViolationKind::PathInclusion
                        },
                        rule_tag: format!("csmi_php_native_{fn_name}"),
                        span,
                        line_override: None,
                        message: format!(
                            "CSMI M4+: PHP native `{fn_name}` invoked on unguarded superglobal/backtick input"
                        ),
                    });
                }
            }
            return AbstractVal::unknown();
        }
    }

    // 1b. CWE-617: Unconditionally reachable `assert(0)` / `assert(false)`.
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && fn_name.as_bytes() == C_KW_ASSERT
        && ctx.emit_findings
    {
        let cond_b = args
            .first()
            .and_then(|a| eval_cond_static(&a.value, env, ctx));
        check_unconditional_assert_zero(
            fn_name,
            args,
            cond_b,
            env.in_conditional_branch,
            span,
            ctx.findings,
        );
    }

    // 1c. CWE-416: Guaranteed-`Freed` pointer passed directly as argument to any non-`free`/`realloc` call.
    if matches!(ctx.language, "c" | "cpp")
        && !is_c_free(fn_name)
        && !is_c_alloc(fn_name)
        && ctx.emit_findings
    {
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if matches!(a.value, HirExpr::Ident { .. }) && av.typestate == Typestate::Freed {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::UseAfterFree,
                    rule_tag: "use_after_free_arg".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A CWE-416: guaranteed-freed pointer passed as call argument"
                        .to_string(),
                });
                break;
            }
        }
    }

    // 1d. CWE-401: Passing tracked heap allocation pointer to any non-`free` call marks it escaped.
    if matches!(ctx.language, "c" | "cpp") && !is_c_free(fn_name) {
        for av in &arg_vals {
            if let Some(aid) = av.alloc_id {
                mark_alloc_escaped(aid, env);
            }
        }
    }

    // 1e. CWE-843a: In-repo function-pointer indirect call ABI/arity mismatch.
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && ctx.emit_findings
        && let Some(fp_var) = env.vars.get(fn_name)
        && let Some(ref target_name) = fp_var.class_name
        && let Some(target_fn) = ctx.file_fns.get(target_name)
    {
        check_fn_ptr_type_mismatch(target_fn, &arg_vals, ctx.language, span, ctx.findings);
    }

    // 1f. CWE-134: Whole-workspace self-witnessed variadic format polymorphism.
    if matches!(ctx.language, "c" | "cpp") && recv_expr.is_none() && ctx.emit_findings {
        check_variadic_format_polymorphism(
            fn_name,
            args,
            &arg_vals,
            ctx.fmt_witnesses,
            span,
            ctx.findings,
        );
    }

    // 1g. Tier-1 NIST/JCA 3-tuple weak cipher transform literal at call site.
    if ctx.emit_findings {
        for a in args {
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                span: lsp,
            } = &a.value
            {
                check_jca_cipher_transform_literal(s, *lsp, ctx.findings);
            }
        }
    }

    // 2. Irreducible ISO C memory & termination primitives (via `maple_core::axioms`).
    if recv_expr.is_none() && matches!(ctx.language, "c" | "cpp") {
        if is_c_alloc(fn_name) {
            return eval_c_alloc_call(fn_name, &arg_vals, type_hint, env, ctx);
        }
        if is_c_free(fn_name) {
            if let Some(a0) = args.first() {
                handle_free_var(&a0.value, FreeKind::CFree, span, env, ctx);
            }
            return AbstractVal::unknown();
        }
        if is_c_noreturn(fn_name) {
            env.reachable = false;
            return AbstractVal::unknown();
        }
    }

    // 3. Pure Python built-in numeric conversion `int(x)` / `float(x)`.
    if ctx.language == "python"
        && recv_expr.is_none()
        && matches!(fn_name.as_bytes(), b"int" | b"float")
        && let Some(a0) = arg_vals.first()
    {
        let mut out = a0.clone();
        out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
        return out;
    }

    // 4. Constructor (`new Foo(...)` / `new T[N]`).
    if is_new {
        let mut out = AbstractVal::unknown();
        out.class_name = Some(clean_type_name(fn_name));
        out.checked_nonnull = true;
        let is_arr_new = raw_src.contains('[')
            || matches!(callee, HirExpr::Index { .. })
            || type_hint.is_some_and(|t| t.is_array());
        let arr_len_opt: Option<i128> = if is_arr_new {
            if let HirExpr::Index { index, .. } = callee {
                eval_pure_const_num(index, env, ctx.macros, ctx.language)
            } else if arg_vals.len() == 1 && arg_vals[0].num.as_exact().is_some() {
                arg_vals[0].num.as_exact()
            } else {
                parse_bracket_len_from_src(raw_src, env, ctx.macros)
            }
            .filter(|&n| n >= 0)
        } else {
            None
        };
        if matches!(ctx.language, "c" | "cpp") {
            out.is_pointer = true;
            out.is_heap_alloc = true;
            out.alloc_id = Some(env.fresh_alloc_id());
            out.alloc_origin = if is_arr_new {
                AllocOrigin::HeapNewArray
            } else {
                AllocOrigin::HeapNewScalar
            };
        }
        out.typestate = Typestate::Live {
            cap_bytes: None,
            cap_elems: arr_len_opt.map(DualInterval::exact),
            elem_size: None,
            is_stack: false,
            pointee_var: None,
            offset_elems: DualInterval::exact(0),
        };
        if ctx.emit_findings {
            for av in &arg_vals {
                check_call_arg_templates(av, span, ctx);
            }
        }
        return out;
    }

    // 4b. M2b Structural Brace-Template Morphism (`const_str.m(args...)` — ZERO `"format"` name!).
    if let Some(rv) = recv_val.as_ref()
        && let Some(tpl_str) = rv.str_val.as_const()
    {
        let mut pos_a = Vec::new();
        let mut kw_a = Vec::new();
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if let Some(ref kname) = a.name {
                kw_a.push((kname.clone(), av.clone()));
            } else {
                pos_a.push(av.clone());
            }
        }
        if let Some(expanded) = apply_brace_template(tpl_str, &pos_a, &kw_a) {
            let mut out = AbstractVal::unknown();
            out.str_val = expanded;
            return out;
        }
    }

    // 4c. Python built-in `[]` list push/pop tracking.
    if ctx.language == "python"
        && let Some(HirExpr::Ident { name: lst_name, .. }) = recv_expr
        && let Some(lst_var) = env.vars.get_mut(lst_name)
        && matches!(lst_var.typestate, Typestate::Live { is_stack: true, .. })
    {
        if arg_vals.len() == 1 && arg_vals[0].num.as_exact().is_none() {
            lst_var.list_elems.push(arg_vals[0].clone());
        } else if arg_vals.len() == 1
            && let Some(idx) = arg_vals[0].num.as_exact()
            && !lst_var.list_elems.is_empty()
            && idx >= 0
            && (idx as usize) < lst_var.list_elems.len()
        {
            return lst_var.list_elems.remove(idx as usize);
        } else if arg_vals.is_empty()
            && !lst_var.list_elems.is_empty()
            && let Some(last) = lst_var.list_elems.pop()
        {
            return last;
        }
    }

    // 5. Constant string indexing with `char` return type hint.
    if let Some(rv) = recv_val.as_ref()
        && arg_vals.len() == 1
        && type_hint.is_some_and(|t| t.kind == HirTypeKind::Char)
        && let (Some(s), Some(idx)) = (rv.str_val.as_const(), arg_vals[0].num.as_exact())
        && idx >= 0
        && let Some(ch) = s.chars().nth(idx as usize)
    {
        let mut av = AbstractVal::const_str(ch.to_string());
        av.num = DualInterval::exact(ch as i128);
        return av;
    }

    // 6. Structural Keyed-Container Inference on local objects (ZERO hardcoded method names!).
    if let Some(HirExpr::Ident { name: obj_name, .. }) = recv_expr {
        if arg_vals.len() == 2
            && let Some(k) = arg_vals[0].str_val.as_const()
            && let Some(obj) = env.vars.get_mut(obj_name)
            && matches!(obj.typestate, Typestate::Live { .. })
        {
            obj.map_entries
                .insert(k.to_string(), Box::new(arg_vals[1].clone()));
            obj.container_write_method = Some(fn_name.to_string());
            return AbstractVal::unknown();
        }
        if arg_vals.len() == 3
            && let (Some(k1), Some(k2)) = (
                arg_vals[0].str_val.as_const(),
                arg_vals[1].str_val.as_const(),
            )
            && let Some(obj) = env.vars.get_mut(obj_name)
        {
            obj.map_entries
                .insert(format!("{k1}::{k2}"), Box::new(arg_vals[2].clone()));
            obj.container_write_method = Some(fn_name.to_string());
            return AbstractVal::unknown();
        }
        if arg_vals.len() == 1
            && let Some(k) = arg_vals[0].str_val.as_const()
            && let Some(obj) = env.vars.get(obj_name)
            && obj.container_write_method.as_deref() != Some(fn_name)
            && let Some(stored) = obj.map_entries.get(k)
        {
            return (**stored).clone();
        }
        if arg_vals.len() == 2
            && let (Some(k1), Some(k2)) = (
                arg_vals[0].str_val.as_const(),
                arg_vals[1].str_val.as_const(),
            )
            && let Some(obj) = env.vars.get(obj_name)
            && obj.container_write_method.as_deref() != Some(fn_name)
            && let Some(stored) = obj.map_entries.get(&format!("{k1}::{k2}"))
        {
            return (**stored).clone();
        }
    }

    // 7. Interprocedural Compositional Summary Lookup (with CHA/RTA dispatch & parameter substitution!).
    // Respect WorkspaceIr external-import boundaries so stdlib/3rd-party imports (e.g. `from urllib.parse import quote`)
    // are NEVER mistakenly resolved to an unrelated in-repo function with the same basename!
    let recv_is_external_mod = recv_expr
        .and_then(root_ident_of_expr)
        .is_some_and(|root| ctx.external_imports.contains(root));
    let is_external_call = recv_is_external_mod
        || (recv_expr.is_none()
            && ctx.external_imports.contains(fn_name)
            && !ctx.file_fns.contains_key(fn_name));
    let class_hint = recv_val.as_ref().and_then(|rv| rv.class_name.as_deref());
    if !is_external_call && let Some(summary) = ctx.summaries.lookup(class_hint, fn_name).cloned() {
        for &pidx in &summary.frees_params {
            if let Some(a) = args.get(pidx) {
                handle_free_var(&a.value, FreeKind::SummaryFree, span, env, ctx);
            }
        }
        // C++ non-const reference parameters (`int * &data`) may rebind the caller's argument!
        for &pidx in &summary.mutates_ref_params {
            if let Some(a) = args.get(pidx)
                && let HirExpr::Ident { name, .. } = &a.value
            {
                env.invalidate_guard_var(name);
                if let Some(v) = env.vars.get_mut(name) {
                    v.typestate = Typestate::Unknown;
                    v.num = DualInterval::TOP;
                }
                env.clear_derefs_for(name);
            }
        }
        for &(i, j) in &summary.swaps_deref_params {
            if let (
                Some(HirExpr::AddressOf { expr: ea, .. }),
                Some(HirExpr::AddressOf { expr: eb, .. }),
            ) = (args.get(i).map(|a| &a.value), args.get(j).map(|a| &a.value))
                && let (HirExpr::Ident { name: na, .. }, HirExpr::Ident { name: nb, .. }) =
                    (ea.as_ref(), eb.as_ref())
            {
                let va = env.vars.get(na).cloned();
                let vb = env.vars.get(nb).cloned();
                if let Some(v) = vb {
                    env.set_var_with_worlds(na.clone(), v);
                }
                if let Some(v) = va {
                    env.set_var_with_worlds(nb.clone(), v);
                }
            }
        }
        if summary.always_terminates {
            env.reachable = false;
        }
        if let Some(CondReturnKind::ParamNonNull {
            param_idx,
            non_null_val,
            null_val,
        }) = &summary.cond_return
            && let Some(av) = arg_vals.get(*param_idx)
        {
            return match av.typestate {
                Typestate::Live { .. } => (**non_null_val).clone(),
                Typestate::Null => (**null_val).clone(),
                _ => non_null_val.join(null_val),
            };
        }
        if let Some(pidx) = summary.returns_param_idx
            && let Some(av) = arg_vals.get(pidx)
        {
            let mut out = av.clone();
            if let Some(endo) = summary.output_endo {
                out.str_val = out.str_val.apply_endomorphism(endo);
            }
            return out;
        }
        if let Some(mut rv) = summary.return_val {
            // Substitute call-site arguments into formal parameter template holes!
            rv.str_val = rv.str_val.substitute_params(&arg_vals);
            if let Some(endo) = summary.output_endo
                && let Some(a0) = arg_vals.first()
            {
                rv.str_val = a0.str_val.apply_endomorphism(endo);
            }
            return rv;
        }
        if summary.swaps_deref_params.is_empty() {
            havoc_address_of_args(args, env);
        }
        return AbstractVal::unknown();
    }

    havoc_address_of_args(args, env);

    // 8. Layer C — M2a Format-String Literal Algebra (ZERO function names!).
    if arg_vals.len() >= 2
        && let Some(fmt_str) = arg_vals[0].str_val.as_const()
        && let Some(tpl) = apply_format_template(fmt_str, &arg_vals[1..])
    {
        let mut out = AbstractVal::unknown();
        out.str_val = tpl;
        return out;
    }

    // 9. Layer C — Gated M3 + M4 Guest Grammar & RFC 9110 Breakout checks on call arguments!
    if ctx.emit_findings {
        for av in &arg_vals {
            check_call_arg_templates(av, span, ctx);
        }
    }

    // By-ref PHP opaque mutator soundness.
    if matches!(ctx.language, "php" | "php_only")
        && args.len() >= 2
        && !has_anchored_regex_arg(args, env)
        && let HirExpr::Ident {
            name: first_var, ..
        } = &args[0].value
        && arg_vals[1].str_val.as_const().is_some()
        && let Some(v) = env.vars.get_mut(first_var)
    {
        v.str_val = v.str_val.mark_passed_opaque_call();
    }

    // 10. Opaque external call return value provenance (`PostExt` when transforming external arg or receiver).
    let mut out = AbstractVal::unknown();
    let recv_ext = recv_val
        .as_ref()
        .map(|rv| rv.str_val.provenance())
        .unwrap_or(Provenance::Const);
    let mut best_prov = recv_ext;
    let mut best_alpha = recv_val
        .as_ref()
        .map(|rv| rv.str_val.alphabet())
        .unwrap_or(DualAlphabet::TOP);
    let mut saw_ext_transform = recv_ext.is_external();
    for av in &arg_vals {
        let p = av.str_val.provenance();
        if p.is_external() {
            best_prov = best_prov.join(p);
            best_alpha = av.str_val.alphabet();
            saw_ext_transform = true;
        }
    }
    if best_prov.is_external() {
        out.str_val = StringTemplate::Unknown {
            alphabet: best_alpha,
            provenance: best_prov,
            excluded: BTreeSet::new(),
            passed_opaque_call: saw_ext_transform,
            param_idx: None,
        };
    }
    out
}

fn check_call_arg_templates(av: &AbstractVal, span: Span, ctx: &mut AnalyzeContext<'_>) {
    check_sql_template_breakout(&av.str_val, span, ctx.findings);
    check_html_template_breakout(&av.str_val, ctx.in_repr_or_str, span, ctx.findings);
    check_shell_template_breakout(ctx.language, &av.str_val, false, span, ctx.findings);
    check_ldap_filter_breakout(&av.str_val, span, ctx.findings);
    check_xpath_predicate_breakout(&av.str_val, span, ctx.findings);
    check_http_header_template(&av.str_val, span, ctx.findings);
}

fn parse_bracket_len_from_src(raw: &str, env: &Env, macros: &MacroTable) -> Option<i128> {
    let lb = raw.find('[')?;
    let rb = raw[lb + 1..].find(']')?;
    let inner = raw[lb + 1..lb + 1 + rb].trim();
    if let Ok(n) = inner.parse::<i128>() {
        return Some(n);
    }
    if let Some(v) = env.vars.get(inner)
        && let Some(n) = v.num.as_exact()
    {
        return Some(n);
    }
    if let Some(MacroVal::Int { val, .. }) = macros.lookup(inner) {
        return Some(val);
    }
    None
}

fn eval_c_alloc_call(
    fn_name: &str,
    arg_vals: &[AbstractVal],
    type_hint: Option<&HirType>,
    env: &mut Env,
    ctx: &AnalyzeContext<'_>,
) -> AbstractVal {
    let mut out = AbstractVal::unknown();
    out.is_pointer = true;
    out.is_heap_alloc = true;
    out.alloc_id = Some(env.fresh_alloc_id());
    out.alloc_origin = AllocOrigin::HeapMalloc;

    match fn_name.as_bytes().first() {
        Some(b'c') => {
            let count = arg_vals.first().map(|a| a.num).unwrap_or(DualInterval::TOP);
            let sz = arg_vals.get(1).map(|a| a.num).unwrap_or(DualInterval::TOP);
            let bytes = count.mul_iv(sz);
            let es = sz
                .as_exact()
                .and_then(|s| if s > 0 { Some(s as usize) } else { None });
            out.typestate = Typestate::MaybeNull {
                cap_bytes: Some(bytes),
                cap_elems: Some(count),
                elem_size: es,
                from_malloc: true,
            };
        }
        Some(b'r') => {
            let bytes = arg_vals.get(1).map(|a| a.num).unwrap_or(DualInterval::TOP);
            out.typestate = Typestate::MaybeNull {
                cap_bytes: Some(bytes),
                cap_elems: None,
                elem_size: None,
                from_malloc: true,
            };
        }
        _ => {
            let bytes = arg_vals.first().map(|a| a.num).unwrap_or(DualInterval::TOP);
            let es = type_hint.and_then(|t| pointee_byte_size(ctx, t, Some(&t.raw)));
            let elems = es.and_then(|s| {
                if s > 0 {
                    Some(DualInterval {
                        must: bytes
                            .must
                            .map(|m| Interval::range(m.lo / s as i128, m.hi / s as i128)),
                        may: Interval::range(bytes.may.lo / s as i128, bytes.may.hi / s as i128),
                    })
                } else {
                    None
                }
            });
            out.typestate = Typestate::MaybeNull {
                cap_bytes: Some(bytes),
                cap_elems: elems,
                elem_size: es,
                from_malloc: true,
            };
        }
    }
    out
}

fn mark_alloc_escaped(aid: u32, env: &mut Env) {
    for v in env.vars.values_mut() {
        if v.alloc_id == Some(aid) {
            v.heap_escaped = true;
        }
    }
    for w in &mut env.guard_worlds {
        for v in w.vars.values_mut() {
            if v.alloc_id == Some(aid) {
                v.heap_escaped = true;
            }
        }
    }
}

fn handle_free_var(
    expr: &HirExpr,
    free_kind: FreeKind,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !matches!(ctx.language, "c" | "cpp") {
        return;
    }
    if let Some(k) = expr_key(expr)
        && let Some(v) = env.vars.get_mut(&k)
    {
        if v.typestate == Typestate::Null {
            return;
        }
        // CWE-590: Freeing non-heap memory (stack array, `&local`, static/global, or string literal).
        if ctx.emit_findings
            && matches!(
                v.alloc_origin,
                AllocOrigin::Stack | AllocOrigin::GlobalOrLit
            )
            && !matches!(v.typestate, Typestate::Freed | Typestate::MaybeFreed)
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::FreeNonHeap,
                rule_tag: "free_non_heap".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A CWE-590: deallocating non-heap ({:?}) memory `{k}`",
                    v.alloc_origin
                ),
            });
        }
        // CWE-762: Mismatched allocation/deallocation routine (`malloc`/`new`/`new[]` vs `free`/`delete`/`delete[]`).
        if ctx.emit_findings && !matches!(v.typestate, Typestate::Freed | Typestate::MaybeFreed) {
            let mismatch = matches!(
                (free_kind, v.alloc_origin),
                (
                    FreeKind::CFree,
                    AllocOrigin::HeapNewScalar | AllocOrigin::HeapNewArray,
                ) | (
                    FreeKind::CppDeleteScalar,
                    AllocOrigin::HeapMalloc | AllocOrigin::HeapNewArray,
                ) | (
                    FreeKind::CppDeleteArray,
                    AllocOrigin::HeapMalloc | AllocOrigin::HeapNewScalar,
                )
            );
            if mismatch {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::MismatchedAllocFree,
                    rule_tag: "mismatched_alloc_free".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-762: `{k}` allocated with {:?} deallocated with {:?}",
                        v.alloc_origin, free_kind
                    ),
                });
            }
        }
        if ctx.emit_findings
            && v.is_heap_alloc
            && let Typestate::Live { offset_elems, .. } = &v.typestate
            && let Some(m) = offset_elems.must
            && (m.lo > 0 || m.hi < 0)
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::FreeNonBasePointer,
                rule_tag: "free_not_at_start".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A CWE-761: `free({k})` called at non-zero allocation offset [{}, {}]",
                    m.lo, m.hi
                ),
            });
        }
        if ctx.emit_findings && v.typestate == Typestate::Freed {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::DoubleFree,
                rule_tag: "double_free".to_string(),
                span,
                line_override: None,
                message: format!("Layer A must-bug: double free of `{k}`"),
            });
        }
        let aid = v.alloc_id;
        v.typestate = Typestate::Freed;
        v.heap_escaped = true;
        let updated = v.clone();
        env.set_var_with_worlds(k, updated);
        if let Some(id) = aid {
            mark_alloc_escaped(id, env);
        }
    }
}

fn check_pointer_deref(
    pv: &AbstractVal,
    ptr_expr: &HirExpr,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !matches!(ctx.language, "c" | "cpp") {
        return;
    }
    match &pv.typestate {
        Typestate::Null => {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::NullDeref,
                rule_tag: "null_deref".to_string(),
                span,
                line_override: None,
                message: "Layer A must-bug: dereference of guaranteed NULL pointer".to_string(),
            });
        }
        Typestate::Freed => {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::UseAfterFree,
                rule_tag: "use_after_free".to_string(),
                span,
                line_override: None,
                message: "Layer A must-bug: use-after-free dereference".to_string(),
            });
        }
        Typestate::MaybeNull {
            from_malloc: true, ..
        } if ctx.strict_oom => {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::NullDeref,
                rule_tag: "malloc_unchecked_null".to_string(),
                span,
                line_override: None,
                message: "Strict-OOM: heap allocation dereferenced without NULL check".to_string(),
            });
        }
        Typestate::Live {
            offset_elems,
            cap_elems,
            ..
        } => {
            if let Some(raw_cap) = pv.typestate.raw_cap_elems_upper()
                && let Some(off_must) = offset_elems.must
                && ((off_must.lo < 0 && cap_elems.is_some() && raw_cap > 1)
                    || off_must.hi >= raw_cap)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "oob_ptr_arith".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A must-bug: pointer arithmetic offset [{}, {}] out of bounds for capacity {raw_cap}",
                        off_must.lo, off_must.hi
                    ),
                });
            }
        }
        _ => {}
    }

    if !pv.checked_nonnull
        && !matches!(pv.typestate, Typestate::Live { is_stack: true, .. })
        && let Some(k) = expr_key(ptr_expr)
    {
        env.derefed_before_null_check.entry(k).or_insert(span);
    }
}

fn check_index_access(
    bv: &AbstractVal,
    base_expr: &HirExpr,
    idx_expr: &HirExpr,
    iv: &AbstractVal,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !matches!(ctx.language, "c" | "cpp" | "java" | "csharp") {
        return;
    }
    check_pointer_deref(bv, base_expr, span, env, ctx);

    // In Java/C#, only run fixed-capacity array checks when `bv` is an array (not a String literal!).
    if matches!(ctx.language, "java" | "csharp") && bv.str_val.as_const().is_some() {
        return;
    }

    let Some(cap) = bv.typestate.cap_elems_upper() else {
        return;
    };

    if let Some(m) = iv.num.must
        && (m.lo < 0 || m.hi >= cap)
    {
        let violation = match bv.typestate {
            Typestate::Live {
                is_stack: false, ..
            }
            | Typestate::MaybeNull { .. } => ViolationKind::BufferOverflow,
            _ => ViolationKind::OutOfBoundsRead,
        };
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation,
            rule_tag: "oob_index".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A must-bug: array index [{}, {}] out of bounds for capacity {cap}",
                m.lo, m.hi
            ),
        });
        return;
    }

    check_ax1_partial_index_guard(idx_expr, iv, cap, env, ctx.language, span, ctx.findings);
}

fn havoc_address_of_args(args: &[ironoak_hir::HirArg], env: &mut Env) {
    for a in args {
        if let HirExpr::AddressOf { expr: inner, .. } = &a.value
            && let HirExpr::Ident { name, .. } = inner.as_ref()
        {
            env.invalidate_guard_var(name);
            if let Some(v) = env.vars.get_mut(name) {
                v.typestate = Typestate::Unknown;
                v.num = DualInterval::TOP;
            }
            env.clear_derefs_for(name);
        }
    }
}

fn check_signed_overflow(
    ctx: &mut AnalyzeContext<'_>,
    lv: &AbstractVal,
    rv: &AbstractVal,
    res: DualInterval,
    target_bits: Option<u8>,
    span: Span,
) {
    let sem = ironoak_hir::language_semantics(ctx.language);
    if sem.default_int_bits.is_none()
        || matches!(
            sem.signed_int_overflow,
            IntOverflowBehavior::ArbitraryPrecision | IntOverflowBehavior::Float64
        )
    {
        return;
    }
    if lv.is_unsigned || rv.is_unsigned {
        return;
    }
    let is_u = |v: &AbstractVal| {
        v.hir_type
            .as_ref()
            .is_some_and(|t| t.is_signed_int() == Some(false) || raw_ty_is_unsigned(&t.raw))
    };
    if is_u(lv) || is_u(rv) {
        return;
    }
    let default_bits = sem.default_int_bits.unwrap_or(32);
    let bits = if lv.is_64bit || rv.is_64bit || target_bits == Some(64) {
        64u8
    } else if let Some(tb) = target_bits {
        tb
    } else if let (Some(a), Some(b)) = (lv.signed_bits, rv.signed_bits) {
        a.max(b)
    } else {
        lv.signed_bits.or(rv.signed_bits).unwrap_or(default_bits)
    };
    let (t_min, t_max): (i128, i128) = match bits {
        8 => (i8::MIN as i128, i8::MAX as i128),
        16 => (i16::MIN as i128, i16::MAX as i128),
        64 => (i64::MIN as i128, i64::MAX as i128),
        _ => (i32::MIN as i128, i32::MAX as i128),
    };
    if let Some(m) = res.must
        && (m.hi > t_max || m.lo < t_min)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::SignedIntOverflow,
            rule_tag: format!("int_overflow_i{bits}"),
            span,
            line_override: None,
            message: format!(
                "Layer A must-bug: signed {bits}-bit integer overflow [{}, {}] exceeds [{t_min}, {t_max}]",
                m.lo, m.hi
            ),
        });
    }
}

fn check_div_zero(ctx: &mut AnalyzeContext<'_>, denom: &AbstractVal, env: &Env, span: Span) {
    if denom.is_exact_zero_float || denom.num.must.is_some_and(|m| m.as_exact() == Some(0)) {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::DivisionByZero,
            rule_tag: "div_zero".to_string(),
            span,
            line_override: None,
            message: "Layer A must-bug: division by exact zero (0 or 0.0)".to_string(),
        });
        return;
    }
    check_ax6_div_zero(denom, env, ctx.language, span, ctx.findings);
}

fn is_all_caps_c_macro(name: &str) -> bool {
    let mut uppers = 0usize;
    for ch in name.chars() {
        if ch.is_ascii_lowercase() {
            return false;
        }
        if ch.is_ascii_uppercase() {
            uppers += 1;
        }
    }
    uppers >= 2
}

fn eval_sizeof(op: &SizeOfOperand, env: &Env, ctx: &AnalyzeContext<'_>) -> Option<usize> {
    match op {
        SizeOfOperand::Type(t) => {
            let parsed = parse_type(ctx.language, t);
            if let Some(sz) = parsed.element_byte_size() {
                return Some(sz);
            }
            let clean = clean_type_name(t);
            ctx.summaries.structs.struct_sizes.get(&clean).copied()
        }
        SizeOfOperand::Expr(e) => {
            if let HirExpr::Ident { name, .. } = e.as_ref() {
                if let Some(v) = env.vars.get(name) {
                    if let Typestate::Live {
                        cap_bytes: Some(cb),
                        ..
                    } = v.typestate
                        && let Some(b) = cb.as_exact()
                    {
                        return Some(b as usize);
                    }
                    if let Some(ref ty) = v.hir_type
                        && let Some(sz) = ty.element_byte_size()
                    {
                        return Some(sz);
                    }
                }
                if let Some(sz) = ctx.summaries.structs.struct_sizes.get(name) {
                    return Some(*sz);
                }
                let parsed = parse_type(ctx.language, name);
                if let Some(sz) = parsed.element_byte_size() {
                    return Some(sz);
                }
            }
            None
        }
    }
}

fn eval_pure_const_num(
    expr: &HirExpr,
    env: &Env,
    macros: &MacroTable,
    language: &str,
) -> Option<i128> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => Some(*n as i128),
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(if *b { 1 } else { 0 }),
        HirExpr::Ident { name, .. } => {
            if let Some(v) = env.vars.get(name)
                && let Some(n) = v.num.as_exact()
            {
                return Some(n);
            }
            if let Some(MacroVal::Int { val: n, .. }) = macros.lookup(name) {
                return Some(n);
            }
            if matches!(language, "c" | "cpp")
                && let Some((v, _)) = parse_c_limit_const(name)
            {
                return Some(v);
            }
            None
        }
        HirExpr::Field { base, field, .. } => {
            if let HirExpr::Ident { name: base_n, .. } = base.as_ref() {
                if let Some((lim_val, _)) = parse_polyglot_int_limit(language, base_n, field) {
                    return Some(lim_val);
                }
                if ((language == "java" && field.as_bytes() == JAVA_ARR_LEN)
                    || (language == "csharp" && field.as_bytes() == CS_ARR_LEN))
                    && let Some(cap) = env
                        .vars
                        .get(base_n)
                        .and_then(|v| v.typestate.cap_elems_upper())
                {
                    return Some(cap);
                }
            }
            None
        }
        HirExpr::Cast { expr: inner, .. } => eval_pure_const_num(inner, env, macros, language),
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => eval_pure_const_num(operand, env, macros, language).map(|v| -v),
        HirExpr::Unary {
            op: UnaryOp::Plus,
            operand,
            ..
        } => eval_pure_const_num(operand, env, macros, language),
        HirExpr::Binary {
            op, left, right, ..
        } => {
            let a = eval_pure_const_num(left, env, macros, language)?;
            let b = eval_pure_const_num(right, env, macros, language)?;
            match op {
                BinOp::Add => Some(a.saturating_add(b)),
                BinOp::Sub => Some(a.saturating_sub(b)),
                BinOp::Mul => Some(a.saturating_mul(b)),
                BinOp::Div if b != 0 => Some(a / b),
                BinOp::Mod if b != 0 => Some(a % b),
                _ => None,
            }
        }
        _ => None,
    }
}

fn parse_simple_ptr_arith(
    expr_txt: &str,
    env: &Env,
    macros: &MacroTable,
) -> Option<(String, DualInterval)> {
    let s = expr_txt.trim();
    if let Some(pos) = s.find('+') {
        let base = s[..pos].trim();
        let rhs = s[pos + 1..].trim();
        if let Some(k) = eval_str_const_num(rhs, env, macros) {
            return Some((base.to_string(), DualInterval::exact(k)));
        }
        if let Some(v) = env.vars.get(rhs) {
            return Some((base.to_string(), v.num));
        }
    } else if let Some(pos) = s.rfind('-')
        && pos > 0
    {
        let base = s[..pos].trim();
        let rhs = s[pos + 1..].trim();
        if let Some(k) = eval_str_const_num(rhs, env, macros) {
            return Some((base.to_string(), DualInterval::exact(-k)));
        }
        if let Some(v) = env.vars.get(rhs) {
            return Some((base.to_string(), v.num.neg_iv()));
        }
    } else if s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !s.is_empty() {
        return Some((s.to_string(), DualInterval::exact(0)));
    }
    None
}

fn eval_str_const_num(s: &str, env: &Env, macros: &MacroTable) -> Option<i128> {
    if let Ok(n) = s.parse::<i128>() {
        return Some(n);
    }
    if let Some(v) = env.vars.get(s)
        && let Some(n) = v.num.as_exact()
    {
        return Some(n);
    }
    if let Some(MacroVal::Int { val: n, .. }) = macros.lookup(s) {
        return Some(n);
    }
    None
}
